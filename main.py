import os
import json
import uuid
import logging
import threading
import functools
import re
import io
import math
import time
import hmac
import hashlib
import gzip
import random
import secrets
from collections import OrderedDict
from urllib.parse import parse_qsl, quote
from datetime import datetime, timedelta, timezone

from flask import Flask, request, send_from_directory, abort, jsonify, Response
from werkzeug.exceptions import HTTPException
import telebot
from telebot import types

from sqlalchemy import (create_engine, Column, Integer, BigInteger, String, Text,
                        Boolean, DateTime, CheckConstraint, UniqueConstraint, LargeBinary, Float, JSON, Index, func, text as text_sql,
                        update, or_, inspect as sa_inspect)
from sqlalchemy.dialects.postgresql import JSONB
from sqlalchemy.exc import IntegrityError
from sqlalchemy.orm import declarative_base, sessionmaker, scoped_session

logging.basicConfig(level=logging.INFO)
log = logging.getLogger("red_line_shop")

BOT_TOKEN = os.environ.get("BOT_TOKEN")
if not BOT_TOKEN:
    raise RuntimeError("Переменная окружения BOT_TOKEN не задана")

# Render автоматически прокидывает RENDER_EXTERNAL_URL для web-сервисов.
# Можно переопределить вручную через WEBHOOK_URL, если нужно.
BASE_URL = (os.environ.get("WEBHOOK_URL") or os.environ.get("RENDER_EXTERNAL_URL") or "").rstrip("/")

# Telegram-аккаунт менеджера (без @) — на него ведёт кнопка «Написать менеджеру».
SHOP_CONTACT = (os.environ.get("SHOP_CONTACT") or "RedLineMeneger").lstrip("@").strip()

# Ссылки на канал с ассортиментом/новостями и на канал с отзывами (можно переопределить переменными окружения).
CHANNEL_URL = (os.environ.get("CHANNEL_URL") or "https://t.me/+omE97qV0gqczNDQy").strip()
REVIEWS_URL = (os.environ.get("REVIEWS_URL") or "https://t.me/+XSPcb-8HZ1I1ZTFi").strip()

# Пароль для входа в админ-панель (/admin). Задаётся в переменных окружения.
ADMIN_PASSWORD = os.environ.get("ADMIN_PASSWORD")

# Telegram ID администратора(ов). Только этим пользователям бот присылает
# ссылку на админ-панель по команде /start. Можно указать несколько ID
# через запятую: "111111,222222".
ADMIN_CHAT_IDS = {
    int(x.strip())
    for x in os.environ.get("ADMIN_CHAT_ID", "").split(",")
    if x.strip().lstrip("-").isdigit()
}

APP_DIR = os.path.dirname(os.path.abspath(__file__))
PRODUCTS_FILE = os.path.join(APP_DIR, "products.json")
ORDERS_FILE = os.path.join(APP_DIR, "orders.json")
QUESTIONS_FILE = os.path.join(APP_DIR, "questions.json")
PROMOS_FILE = os.path.join(APP_DIR, "promos.json")
UPLOAD_DIR = os.path.join(APP_DIR, "uploads")   # только для разового переноса старых фото в базу

# Доставка и самовывоз
try:
    DELIVERY_FEE = int(os.environ.get("DELIVERY_FEE", "59"))
except ValueError:
    DELIVERY_FEE = 59
# Бесплатная доставка от этой суммы товаров (после промокода, до списания баллов). 0 — отключить.
try:
    FREE_DELIVERY_FROM = int(os.environ.get("FREE_DELIVERY_FROM", "990"))
except ValueError:
    FREE_DELIVERY_FROM = 990


# Способы оплаты доставки: настраиваются для каждого района
PAYMENT_LABELS = {"prepay": "Предоплата", "courier": "Оплата курьеру по договорённости"}
PAYMENT_MODES = ("prepay", "courier", "both")


def district_payment(d):
    """Условие оплаты района: prepay | courier | both (у старых районов без настройки — both)."""
    v = d.get("payment")
    return v if v in PAYMENT_MODES else "both"


def allowed_payments(d):
    mode = district_payment(d)
    return ["prepay", "courier"] if mode == "both" else [mode]


def delivery_fee_for(goods_total, base_fee=None):
    """Стоимость доставки: 0 ₽ от FREE_DELIVERY_FROM, иначе цена района (base_fee) или DELIVERY_FEE,
    если районы не настроены."""
    if FREE_DELIVERY_FROM > 0 and goods_total >= FREE_DELIVERY_FROM:
        return 0
    return DELIVERY_FEE if base_fee is None else base_fee


PICKUP_POINTS = [
    p.strip() for p in (os.environ.get("PICKUP_POINTS") or "Абакан (самовывоз),Абакан (встреча в центре)").split(",") if p.strip()
]

# Программа лояльности: 1 балл = 1 рубль
def _env_float(name, default):
    try:
        return float(os.environ.get(name, default))
    except ValueError:
        return float(default)

POINT_VALUE = _env_float("POINT_VALUE_RUB", 0.5)             # 1 балл = 0,5 ₽
CASHBACK_PERCENT = _env_float("CASHBACK_PERCENT", 5)        # % кешбэка от суммы, оплаченной рублями
MAX_POINTS_PERCENT = _env_float("MAX_POINTS_PERCENT", 30)   # макс. доля суммы заказа, которую можно оплатить баллами

ALLOWED_IMAGE_EXT = {".jpg", ".jpeg", ".png", ".webp", ".gif"}
ALLOWED_BADGES = {"hit", "trend", "sale", "instock"}
ALLOWED_PROMO_TYPES = {"percent", "fixed"}

bot = telebot.TeleBot(BOT_TOKEN, threaded=False)
app = Flask(__name__)


@app.after_request
def _gzip_text(resp):
    """Сжимает JSON/текст (каталог, заказы, списки в админке) — на мобильном интернете это в разы быстрее."""
    try:
        if (resp.status_code == 200 and not resp.direct_passthrough
                and resp.mimetype in ("application/json", "text/plain")
                and "Content-Encoding" not in resp.headers
                and "gzip" in request.headers.get("Accept-Encoding", "")):
            data = resp.get_data()
            if len(data) >= 1024:
                resp.set_data(gzip.compress(data, 5))
                resp.headers["Content-Encoding"] = "gzip"
                resp.headers["Vary"] = "Accept-Encoding"
    except Exception:
        pass
    return resp


_HTML_CACHE = {}


def serve_html(name):
    """Отдаёт index.html / admin.html: файл читается и сжимается один раз, дальше — 304 по ETag."""
    path = os.path.join(APP_DIR, name)
    mtime = os.path.getmtime(path)
    ent = _HTML_CACHE.get(name)
    if not ent or ent["mtime"] != mtime:
        with open(path, "rb") as fh:
            raw = fh.read()
        ent = {"mtime": mtime, "raw": raw, "gz": gzip.compress(raw, 6),
               "etag": hashlib.md5(raw).hexdigest()}
        _HTML_CACHE[name] = ent
    use_gz = "gzip" in request.headers.get("Accept-Encoding", "")
    resp = Response(ent["gz"] if use_gz else ent["raw"], mimetype="text/html")
    if use_gz:
        resp.headers["Content-Encoding"] = "gzip"
    resp.headers["Vary"] = "Accept-Encoding"
    resp.headers["Cache-Control"] = "no-cache"
    resp.set_etag(ent["etag"] + ("-gz" if use_gz else ""))
    return resp.make_conditional(request)
app.config["MAX_CONTENT_LENGTH"] = 8 * 1024 * 1024  # 8 МБ на файл


# =====================================================================
#  ОТЗЫВЫ: база данных, API и модерация в Telegram
# =====================================================================

DATABASE_URL = os.environ.get("DATABASE_URL") or "sqlite:///" + os.path.join(APP_DIR, "shop.db")
if DATABASE_URL.startswith("postgres://"):          # старый формат ссылки
    DATABASE_URL = DATABASE_URL.replace("postgres://", "postgresql://", 1)

engine = create_engine(
    DATABASE_URL, pool_pre_ping=True, pool_recycle=300,
    json_serializer=lambda o: json.dumps(o, ensure_ascii=False),
)
SessionLocal = scoped_session(sessionmaker(bind=engine, expire_on_commit=False))
Base = declarative_base()


class Review(Base):
    __tablename__ = "reviews"
    __table_args__ = (CheckConstraint("rating BETWEEN 1 AND 5", name="ck_reviews_rating"),)

    id          = Column(Integer, primary_key=True)
    telegram_id = Column(BigInteger, nullable=False, index=True)
    author_name = Column(String(64), nullable=False)
    rating      = Column(Integer, nullable=False)
    text        = Column(Text, nullable=False)
    is_approved = Column(Boolean, nullable=False, default=False, index=True)
    created_at  = Column(DateTime(timezone=True), nullable=False,
                         default=lambda: datetime.now(timezone.utc), index=True)

    def to_public(self):
        """Публичный вид: telegram_id наружу не отдаём."""
        created = self.created_at
        if created is not None and created.tzinfo is None:     # SQLite отдаёт без tz
            created = created.replace(tzinfo=timezone.utc)
        return {
            "id": self.id,
            "author_name": self.author_name,
            "rating": self.rating,
            "text": self.text,
            "created_at": created.isoformat() if created else None,
        }

    def to_admin(self):
        """Вид для админ-панели: с ID автора и статусом модерации."""
        d = self.to_public()
        d["telegram_id"] = self.telegram_id
        d["is_approved"] = bool(self.is_approved)
        return d


# ---------------------------------------------------------------------
#  ВСЕ ДАННЫЕ МАГАЗИНА — В БАЗЕ (Neon): товары, заказы, вопросы, промокоды, фото
# ---------------------------------------------------------------------
EXT_MIME = {".jpg": "image/jpeg", ".jpeg": "image/jpeg", ".png": "image/png",
            ".webp": "image/webp", ".gif": "image/gif"}
JSONType = JSON().with_variant(JSONB(), "postgresql")


class _DocMixin:
    """Документ с числовым id и JSON-телом — та же структура, что раньше лежала в *.json."""
    id   = Column(Integer, primary_key=True, autoincrement=False)
    data = Column(JSONType, nullable=False)


class Product(_DocMixin, Base):
    __tablename__ = "products"


class Order(_DocMixin, Base):
    __tablename__ = "orders"


class Question(_DocMixin, Base):
    __tablename__ = "questions"


class District(_DocMixin, Base):
    """Районы доставки и их цена. Хранятся в базе (таблица districts), создаётся автоматически."""
    __tablename__ = "districts"


class Promo(_DocMixin, Base):
    __tablename__ = "promos"


class Announcement(_DocMixin, Base):
    """Акции и объявления для покупателей. Таблица announcements создаётся автоматически."""
    __tablename__ = "announcements"


class StoredImage(Base):
    """Фото товаров хранятся прямо в базе (bytea) и отдаются по /uploads/<имя>."""
    __tablename__ = "images"
    filename     = Column(String(80), primary_key=True)
    content_type = Column(String(64), nullable=False)
    data         = Column(LargeBinary, nullable=False)
    created_at   = Column(DateTime(timezone=True), nullable=False,
                          default=lambda: datetime.now(timezone.utc))


class Meta(Base):
    __tablename__ = "meta"
    key   = Column(String(64), primary_key=True)
    value = Column(Text)


class LoyaltyUser(Base):
    """Баланс баллов покупателя. 1 балл = 1 рубль."""
    __tablename__ = "loyalty_users"
    id             = Column(Integer, primary_key=True)
    telegram_id    = Column(BigInteger, nullable=False, unique=True, index=True)
    points_balance = Column(Integer, nullable=False, default=0)
    total_spent    = Column(Float, nullable=False, default=0)
    # попытки колеса удачи (начисляются за оплаченные заказы, списываются атомарно при прокрутке)
    spin_count     = Column(Integer, nullable=False, default=0, server_default="0")
    created_at     = Column(DateTime(timezone=True), nullable=False,
                            default=lambda: datetime.now(timezone.utc))


class LoyaltyLog(Base):
    """Журнал движения баллов: заказы (авто) и ручные корректировки из админки."""
    __tablename__ = "loyalty_log"
    id            = Column(Integer, primary_key=True)
    telegram_id   = Column(BigInteger, nullable=False, index=True)
    delta         = Column(Integer, nullable=False)           # + начислено / − списано
    balance_after = Column(Integer, nullable=False)
    kind          = Column(String(16), nullable=False, default="order")   # order | admin
    note          = Column(String(255))
    created_at    = Column(DateTime(timezone=True), nullable=False,
                           default=lambda: datetime.now(timezone.utc))


class ProductRating(Base):
    """Оценка товара (1–5 звёзд). Одна оценка на пару «товар + Telegram ID» — это гарантирует
    уникальное ограничение в базе, поэтому накрутка повторными оценками невозможна.
    Таблица product_ratings создаётся автоматически при запуске."""
    __tablename__ = "product_ratings"
    __table_args__ = (
        UniqueConstraint("product_id", "telegram_id", name="uq_product_ratings_product_user"),
        CheckConstraint("rating BETWEEN 1 AND 5", name="ck_product_ratings_rating"),
    )
    id          = Column(Integer, primary_key=True)
    product_id  = Column(Integer, nullable=False, index=True)
    telegram_id = Column(BigInteger, nullable=False, index=True)
    author_name = Column(String(64), nullable=False, default="")
    username    = Column(String(64))
    rating      = Column(Integer, nullable=False)
    created_at  = Column(DateTime(timezone=True), nullable=False,
                         default=lambda: datetime.now(timezone.utc))
    updated_at  = Column(DateTime(timezone=True), nullable=False,
                         default=lambda: datetime.now(timezone.utc))


class User(Base):
    """Все, кто запускал бота (/start) или открывал мини-приложение. Основа для массовой рассылки.
    is_active=False — бот заблокирован пользователем (или написать ему нельзя); /start вернёт True.
    Таблица users создаётся автоматически при запуске."""
    __tablename__ = "users"
    id           = Column(Integer, primary_key=True)
    telegram_id  = Column(BigInteger, nullable=False, unique=True, index=True)
    username     = Column(String(64))
    first_name   = Column(String(64))
    is_active    = Column(Boolean, nullable=False, default=True, index=True)
    created_at   = Column(DateTime(timezone=True), nullable=False,
                          default=lambda: datetime.now(timezone.utc))
    last_seen_at = Column(DateTime(timezone=True),
                          default=lambda: datetime.now(timezone.utc))
    blocked_at   = Column(DateTime(timezone=True))


class CartSync(Base):
    """Последняя известная корзина покупателя (для напоминания о брошенной корзине и её восстановления).
    Одна строка на пользователя. Пустая корзина или оформленный заказ — строка удаляется.
    Таблица cart_syncs создаётся автоматически при запуске."""
    __tablename__ = "cart_syncs"
    id          = Column(Integer, primary_key=True)
    telegram_id = Column(BigInteger, nullable=False, unique=True, index=True)
    cart_data   = Column(JSONType, nullable=False, default=list)
    updated_at  = Column(DateTime(timezone=True), nullable=False, index=True,
                         default=lambda: datetime.now(timezone.utc))
    is_reminded = Column(Boolean, nullable=False, default=False, index=True)


class StockSubscription(Base):
    """Подписка «Сообщить о поступлении». variant — вкус (у товаров со вкусами остаток ведётся по ним);
    для товара без вкусов пустая строка. После отправки уведомления подписка удаляется.
    Таблица stock_subscriptions создаётся автоматически при запуске."""
    __tablename__ = "stock_subscriptions"
    __table_args__ = (UniqueConstraint("telegram_id", "product_id", "variant", name="uq_stock_sub"),)
    id          = Column(Integer, primary_key=True)
    telegram_id = Column(BigInteger, nullable=False, index=True)
    product_id  = Column(Integer, nullable=False, index=True)
    variant     = Column(String(60), nullable=False, default="")
    created_at  = Column(DateTime(timezone=True), nullable=False,
                         default=lambda: datetime.now(timezone.utc))


class BannedUser(Base):
    """Чёрный список: заблокированные клиенты (Telegram ID). Таблица banned_users создаётся автоматически.
    Блокировать можно и ID, которого ещё нет в users."""
    __tablename__ = "banned_users"
    id          = Column(Integer, primary_key=True)
    telegram_id = Column(BigInteger, nullable=False, unique=True, index=True)
    reason      = Column(String(255))
    banned_at   = Column(DateTime(timezone=True), nullable=False,
                         default=lambda: datetime.now(timezone.utc))


REQUEST_MAX_TEXT = 300                 # «Чего не хватает в наличии?»: максимум символов в пожелании
REQUEST_COOLDOWN = 10 * 60             # не чаще одного пожелания в 10 минут от одного пользователя (сек)
REQUEST_STATUSES = ("new", "seen", "done", "rejected")   # новое / просмотрено / добавили в ассортимент / отклонено


class ProductRequest(Base):
    """Пожелание покупателя по ассортименту («Чего не хватает в наличии?»).
    Таблица product_requests создаётся автоматически при запуске (см. также 001_product_requests.sql)."""
    __tablename__ = "product_requests"
    __table_args__ = (
        CheckConstraint("status IN ('new','seen','done','rejected')", name="ck_product_requests_status"),
        Index("ix_product_requests_user_created", "telegram_id", "created_at"),
    )
    id          = Column(Integer, primary_key=True)
    telegram_id = Column(BigInteger, nullable=False, index=True)     # автор (из подписанного initData)
    username    = Column(String(64))                                  # @username, если он есть
    author_name = Column(String(64), nullable=False)                 # имя в Telegram
    text        = Column(String(REQUEST_MAX_TEXT), nullable=False)
    status      = Column(String(16), nullable=False, default="new", index=True)
    created_at  = Column(DateTime(timezone=True), nullable=False,
                         default=lambda: datetime.now(timezone.utc), index=True)

    def to_admin(self):
        return {
            "id": self.id,
            "telegram_id": self.telegram_id,
            "username": self.username,
            "author_name": self.author_name,
            "text": self.text,
            "status": self.status,
            "created_at": _iso(self.created_at),
        }


SPIN_KINDS = ("percent", "free_delivery", "gift", "retry")   # скидка % / бесплатная доставка / подарок / «Попробуйте снова»


class SpinPrize(Base):
    """Приз колеса удачи. Шанс = weight / сумма weight всех активных призов (вес 0 — приз не выпадает).
    Таблица spin_prizes создаётся автоматически; управление — в админке, вкладка «Колесо»."""
    __tablename__ = "spin_prizes"
    __table_args__ = (
        CheckConstraint("kind IN ('percent','free_delivery','gift','retry')", name="ck_spin_prizes_kind"),
        CheckConstraint("weight >= 0", name="ck_spin_prizes_weight"),
    )
    id          = Column(Integer, primary_key=True)
    title       = Column(String(60), nullable=False)
    kind        = Column(String(16), nullable=False)
    value       = Column(Integer, nullable=False, default=0)          # процент скидки (для kind=percent)
    gift_text   = Column(String(120))                                  # что за подарок (для kind=gift)
    weight      = Column(Integer, nullable=False, default=10)
    active      = Column(Boolean, nullable=False, default=True, index=True)
    refund_spin = Column(Boolean, nullable=False, default=False)      # для kind=retry: вернуть попытку
    sort        = Column(Integer, nullable=False, default=0)
    created_at  = Column(DateTime(timezone=True), nullable=False,
                         default=lambda: datetime.now(timezone.utc))


class SpinCoupon(Base):
    """Купон, выданный как выигрыш на колесе. Хранит снимок приза (название, процент), чтобы правки
    и удаление приза не меняли уже выданные купоны. Таблица spin_coupons создаётся автоматически."""
    __tablename__ = "spin_coupons"
    id          = Column(Integer, primary_key=True)
    telegram_id = Column(BigInteger, nullable=False, index=True)
    prize_id    = Column(Integer)
    kind        = Column(String(16), nullable=False)
    value       = Column(Integer, nullable=False, default=0)
    title       = Column(String(120), nullable=False)
    gift_text   = Column(String(120))
    code        = Column(String(16), nullable=False, unique=True)
    status      = Column(String(12), nullable=False, default="active", index=True)   # active | used
    created_at  = Column(DateTime(timezone=True), nullable=False,
                         default=lambda: datetime.now(timezone.utc))
    expires_at  = Column(DateTime(timezone=True))
    used_at     = Column(DateTime(timezone=True))
    order_id    = Column(Integer)


class SpinHistory(Base):
    """Журнал прокруток (в том числе «Попробуйте снова», у которых нет купона)."""
    __tablename__ = "spin_history"
    id          = Column(Integer, primary_key=True)
    telegram_id = Column(BigInteger, nullable=False, index=True)
    prize_id    = Column(Integer, index=True)
    title       = Column(String(120), nullable=False)
    kind        = Column(String(16), nullable=False)
    coupon_id   = Column(Integer)
    created_at  = Column(DateTime(timezone=True), nullable=False, index=True,
                         default=lambda: datetime.now(timezone.utc))


class SpinGrant(Base):
    """Начисленная за заказ попытка. Уникальный order_id в базе гарантирует: за один заказ попытка
    начисляется один раз, сколько бы раз ни менялся его статус. revoked — попытка снята при отмене заказа."""
    __tablename__ = "spin_grants"
    id          = Column(Integer, primary_key=True)
    order_id    = Column(Integer, nullable=False, unique=True)
    telegram_id = Column(BigInteger, nullable=False, index=True)
    revoked     = Column(Boolean, nullable=False, default=False)
    created_at  = Column(DateTime(timezone=True), nullable=False,
                         default=lambda: datetime.now(timezone.utc))


# Отдельная фабрика сессий для данных магазина (не мешает сессиям отзывов).
DocSession = sessionmaker(bind=engine, expire_on_commit=False)

try:
    Base.metadata.create_all(engine)       # создаст все таблицы, если их ещё нет
except Exception:
    log.exception("Не удалось подключиться к базе — проверьте DATABASE_URL")


def _ensure_spin_column():
    """create_all не добавляет колонки в уже существующие таблицы, поэтому spin_count в loyalty_users
    добавляем сами (один раз, безопасно при повторном запуске). Вручную: 003_spin_wheel.sql."""
    try:
        cols = {c["name"] for c in sa_inspect(engine).get_columns("loyalty_users")}
        if "spin_count" in cols:
            return
        with engine.begin() as conn:
            if engine.dialect.name == "postgresql":
                conn.execute(text_sql("ALTER TABLE loyalty_users ADD COLUMN IF NOT EXISTS spin_count INTEGER NOT NULL DEFAULT 0"))
            else:
                conn.execute(text_sql("ALTER TABLE loyalty_users ADD COLUMN spin_count INTEGER NOT NULL DEFAULT 0"))
        log.info("В loyalty_users добавлена колонка spin_count")
    except Exception:
        log.exception("Не удалось добавить колонку spin_count в loyalty_users")


_ensure_spin_column()


def _get_or_create_loyalty(db, tg_id, lock=False):
    q = db.query(LoyaltyUser).filter(LoyaltyUser.telegram_id == tg_id)
    if lock:
        q = q.with_for_update()          # блокировка строки в PostgreSQL (в SQLite игнорируется)
    user = q.first()
    if user is None:
        user = LoyaltyUser(telegram_id=tg_id, points_balance=0, total_spent=0)
        db.add(user)
        try:
            db.flush()
        except IntegrityError:           # параллельный запрос успел создать запись
            db.rollback()
            user = q.first()
    return user


def loyalty_get(tg_id):
    """Баланс покупателя; если записи нет — создаёт с нулевым балансом."""
    with DocSession() as db:
        try:
            user = _get_or_create_loyalty(db, tg_id)
            db.commit()
            return {"telegram_id": user.telegram_id, "points_balance": user.points_balance}
        except Exception:
            db.rollback()
            raise


def _log_loyalty(db, tg_id, delta, balance_after, kind, note):
    if delta:
        db.add(LoyaltyLog(telegram_id=tg_id, delta=int(delta), balance_after=int(balance_after),
                          kind=kind, note=(note or "")[:255]))


def loyalty_apply(tg_id, spend, earn, paid, note=""):
    """Списывает spend баллов, начисляет earn баллов, добавляет paid к total_spent — одной транзакцией.
    Бросает ValueError, если на балансе не хватает баллов. Возвращает новый баланс."""
    with DocSession() as db:
        try:
            user = _get_or_create_loyalty(db, tg_id, lock=True)
            if spend > user.points_balance:
                raise ValueError("not enough points")
            after_spend = user.points_balance - spend
            user.points_balance = after_spend + earn
            user.total_spent = float(user.total_spent or 0) + paid
            _log_loyalty(db, tg_id, -spend, after_spend, "order", note)
            _log_loyalty(db, tg_id, earn, user.points_balance, "order", note)
            db.commit()
            return user.points_balance
        except Exception:
            db.rollback()
            raise


def loyalty_revert(tg_id, spend, earn, paid, note=""):
    """Обратная операция при отмене заказа: возвращает списанные баллы, забирает начисленный кешбэк."""
    with DocSession() as db:
        try:
            user = _get_or_create_loyalty(db, tg_id, lock=True)
            old = user.points_balance
            user.points_balance = max(0, old + spend - earn)
            user.total_spent = max(0.0, float(user.total_spent or 0) - paid)
            _log_loyalty(db, tg_id, user.points_balance - old, user.points_balance, "order", note)
            db.commit()
            return user.points_balance
        except Exception:
            db.rollback()
            raise


MAX_ADMIN_POINTS = 1_000_000


def loyalty_admin_adjust(tg_id, action, amount, note):
    """Ручная корректировка баланса из админки. action: add | subtract | set | reset.
    Баланс не уходит ниже нуля. Возвращает (старый_баланс, новый_баланс)."""
    with DocSession() as db:
        try:
            user = _get_or_create_loyalty(db, tg_id, lock=True)
            old = user.points_balance
            if action == "add":
                new = old + amount
            elif action == "subtract":
                new = max(0, old - amount)
            elif action == "set":
                new = amount
            else:  # reset
                new = 0
            user.points_balance = new
            _log_loyalty(db, tg_id, new - old, new, "admin", note)
            db.commit()
            return old, new
        except Exception:
            db.rollback()
            raise


def _load_docs(model):
    with DocSession() as db:
        rows = db.query(model).order_by(model.id).all()
        return [dict(r.data) for r in rows]


def _save_docs(model, items):
    """Синхронизирует таблицу со списком items: новые добавляет, изменённые обновляет,
    пропавшие удаляет. Неизменённые строки не трогаются."""
    new = {int(it["id"]): it for it in items}
    with DocSession() as db:
        try:
            existing = {r.id: r for r in db.query(model).all()}
            for rid, row in existing.items():
                if rid not in new:
                    db.delete(row)
            for rid, it in new.items():
                row = existing.get(rid)
                if row is None:
                    db.add(model(id=rid, data=it))
                elif row.data != it:
                    row.data = it
            db.commit()
        except Exception:
            db.rollback()
            raise


try:
    from PIL import Image, ImageOps
except Exception:          # Pillow не установлен — фото сохраним как есть
    Image = None


def prepare_image(raw, ext):
    """Сжимает фото (до 1600 px, WebP), чтобы база не пухла. Возвращает (bytes, content_type, ext)."""
    fallback_type = EXT_MIME.get(ext, "application/octet-stream")
    if Image is None:
        return raw, fallback_type, ext
    try:
        img = Image.open(io.BytesIO(raw))
        if getattr(img, "n_frames", 1) > 1:          # анимированный gif/webp — не трогаем
            return raw, fallback_type, ext
        img = ImageOps.exif_transpose(img)
        img.thumbnail((1600, 1600))
        if img.mode not in ("RGB", "RGBA"):
            img = img.convert("RGBA" if "transparency" in img.info or img.mode in ("P", "LA") else "RGB")
        buf = io.BytesIO()
        img.save(buf, "WEBP", quality=85, method=4)
        return buf.getvalue(), "image/webp", ".webp"
    except Exception:
        abort(400, description="Не удалось прочитать изображение")


def purge_unused_images(candidate_urls):
    """Удаляет из базы фото, на которые больше не ссылается ни один товар."""
    names = {u.rsplit("/", 1)[-1] for u in candidate_urls if isinstance(u, str) and u.startswith("/uploads/")}
    if not names:
        return
    still_used = set()
    for p in _load_docs(Product):
        for u in (p.get("images") or []) + [p.get("image")]:
            if isinstance(u, str):
                still_used.add(u.rsplit("/", 1)[-1])
    for a in _load_docs(Announcement):                  # фото акций и объявлений тоже не трогаем
        u = a.get("image")
        if isinstance(u, str):
            still_used.add(u.rsplit("/", 1)[-1])
    unused = names - still_used
    if not unused:
        return
    with DocSession() as db:
        try:
            db.query(StoredImage).filter(StoredImage.filename.in_(unused)).delete(synchronize_session=False)
            db.commit()
        except Exception:
            db.rollback()
            log.exception("Не удалось удалить неиспользуемые фото")


def seed_from_files_once():
    """Разовый перенос: если в базе ещё пусто, берём products/orders/questions/promos из *.json
    и фото из папки uploads/. Повторно не запускается (флаг в таблице meta)."""
    try:
        with DocSession() as db:
            if db.get(Meta, "seeded_v1"):
                return
        for model, path in ((Product, PRODUCTS_FILE), (Order, ORDERS_FILE),
                            (Question, QUESTIONS_FILE), (Promo, PROMOS_FILE)):
            if os.path.exists(path) and not _load_docs(model):
                with open(path, "r", encoding="utf-8") as f:
                    items = json.load(f)
                if items:
                    _save_docs(model, items)
                    log.info("Перенесено в базу: %s (%d)", model.__tablename__, len(items))
        if os.path.isdir(UPLOAD_DIR):
            with DocSession() as db:
                for fn in os.listdir(UPLOAD_DIR):
                    ext = os.path.splitext(fn)[1].lower()
                    if ext in ALLOWED_IMAGE_EXT and not db.get(StoredImage, fn):
                        with open(os.path.join(UPLOAD_DIR, fn), "rb") as f:
                            db.add(StoredImage(filename=fn, data=f.read(),
                                               content_type=EXT_MIME.get(ext, "application/octet-stream")))
                db.commit()
        with DocSession() as db:
            db.add(Meta(key="seeded_v1", value=datetime.now(timezone.utc).isoformat()))
            db.commit()
    except Exception:
        log.exception("Не удалось выполнить первичный перенос данных в базу")


@app.teardown_appcontext
def _close_db_session(exc=None):
    SessionLocal.remove()


REVIEW_MAX_TEXT = 2000
REVIEW_MAX_NAME = 64
REVIEW_MAX_PENDING = 3      # максимум неодобренных отзывов от одного пользователя


def review_keyboard(review_id):
    kb = types.InlineKeyboardMarkup()
    kb.row(
        types.InlineKeyboardButton("✅ Одобрить", callback_data=f"rv:ok:{review_id}"),
        types.InlineKeyboardButton("❌ Отклонить", callback_data=f"rv:no:{review_id}"),
    )
    return kb


def notify_admins_new_review(review_id, author_name, username, telegram_id, rating, text):
    who = f"{author_name} (@{username})" if username else f"{author_name} (ID {telegram_id})"
    shown = text if len(text) <= 3000 else text[:3000] + "…"
    admin_text = (
        "💬 Новый отзыв на модерацию!\n"
        f"Автор: {who}\n"
        f"Оценка: {'⭐' * rating} ({rating}/5)\n"
        f"Текст: \"{shown}\""
    )
    kb = review_keyboard(review_id)
    for admin_id in ADMIN_CHAT_IDS:
        try:
            bot.send_message(admin_id, admin_text, reply_markup=kb)
        except Exception as e:
            log.warning("Не удалось уведомить администратора %s: %s", admin_id, e)


# --- API отзывов ------------------------------------------------------

@app.route("/api/reviews", methods=["GET"])
def get_reviews():
    db = SessionLocal()
    try:
        items = (
            db.query(Review)
            .filter(Review.is_approved.is_(True))
            .order_by(Review.created_at.desc(), Review.id.desc())
            .all()
        )
        count = len(items)
        average = round(sum(r.rating for r in items) / count, 1) if count else 0
        return jsonify({
            "reviews": [r.to_public() for r in items],
            "average": average,       # напр. 4.8 (из 5)
            "count": count,
        })
    except Exception:
        log.exception("Не удалось загрузить отзывы")
        return jsonify({"error": "Не удалось загрузить отзывы"}), 500


@app.route("/api/reviews", methods=["POST"])
def create_review():
    data = request.get_json(force=True, silent=True) or {}

    try:
        telegram_id = int(data.get("telegram_id"))
        if telegram_id <= 0:
            raise ValueError
    except (TypeError, ValueError):
        abort(400, description="Не удалось определить Telegram-аккаунт")

    author_name = " ".join(str(data.get("author_name") or "").split())[:REVIEW_MAX_NAME]
    text = str(data.get("text") or "").strip()
    username = re.sub(r"[^A-Za-z0-9_]", "", str(data.get("username") or "").lstrip("@"))[:64]
    if not author_name:
        abort(400, description="Не указано имя автора")
    if not text:
        abort(400, description="Напишите текст отзыва")
    if len(text) > REVIEW_MAX_TEXT:
        abort(400, description=f"Отзыв слишком длинный (максимум {REVIEW_MAX_TEXT} символов)")

    raw_rating = data.get("rating")
    try:
        if isinstance(raw_rating, bool):
            raise ValueError
        rating = int(raw_rating)
    except (TypeError, ValueError):
        abort(400, description="Поставьте оценку от 1 до 5")
    if not 1 <= rating <= 5:
        abort(400, description="Оценка должна быть от 1 до 5")

    db = SessionLocal()
    try:
        pending = (
            db.query(func.count(Review.id))
            .filter(Review.telegram_id == telegram_id, Review.is_approved.is_(False))
            .scalar()
        )
        if pending >= REVIEW_MAX_PENDING:
            return jsonify({"error": "Ваши прошлые отзывы ещё на модерации — подождите немного"}), 429

        review = Review(
            telegram_id=telegram_id,
            author_name=author_name,
            rating=rating,
            text=text,
            is_approved=False,          # виден только после одобрения админом
        )
        db.add(review)
        db.commit()
        review_id = review.id
    except Exception:
        db.rollback()
        log.exception("Не удалось сохранить отзыв")
        return jsonify({"error": "Не удалось сохранить отзыв"}), 500

    notify_admins_new_review(review_id, author_name, username, telegram_id, rating, text)
    return jsonify({"ok": True, "review_id": review_id, "status": "pending"}), 201


# --- Админ-панель: все отзывы и удаление --------------------------------

@app.route("/api/admin/reviews", methods=["GET"])
def admin_get_reviews():
    require_admin()
    db = SessionLocal()
    try:
        items = db.query(Review).order_by(Review.created_at.desc(), Review.id.desc()).all()
        return jsonify([r.to_admin() for r in items])
    except Exception:
        log.exception("Не удалось загрузить отзывы для админ-панели")
        return jsonify({"error": "Не удалось загрузить отзывы"}), 500


@app.route("/api/admin/reviews/<int:rid>", methods=["DELETE"])
def admin_delete_review(rid):
    require_admin()
    db = SessionLocal()
    try:
        review = db.get(Review, rid)
        if review is None:
            abort(404, description="Отзыв не найден")
        db.delete(review)
        db.commit()
    except Exception as e:
        db.rollback()
        if getattr(e, "code", None) == 404:
            raise
        log.exception("Не удалось удалить отзыв %s", rid)
        return jsonify({"error": "Не удалось удалить отзыв"}), 500
    return "", 204


# --- Модерация кнопками в Telegram -------------------------------------

REVIEW_APPROVED_TEXT = "✅ Отзыв одобрен и опубликован в магазине"
REVIEW_REJECTED_TEXT = "❌ Отзыв отклонен"
REVIEW_DONE_TEXT = "ℹ️ Этот отзыв уже обработан"


def _finish_moderation_message(call, new_text):
    """Заменяем текст сообщения админа (кнопки при этом исчезают)."""
    try:
        bot.edit_message_text(new_text, call.message.chat.id, call.message.message_id)
    except Exception as e:
        log.warning("Не удалось обновить сообщение модерации: %s", e)


@bot.callback_query_handler(func=lambda c: bool(c.data) and c.data.startswith("rv:"))
def on_review_moderation(call: types.CallbackQuery):
    # кнопки доступны только администраторам
    if not call.from_user or call.from_user.id not in ADMIN_CHAT_IDS:
        bot.answer_callback_query(call.id, "Нет доступа", show_alert=True)
        return

    try:
        _, action, raw_id = call.data.split(":")
        review_id = int(raw_id)
        if action not in ("ok", "no"):
            raise ValueError
    except ValueError:
        bot.answer_callback_query(call.id, "Некорректные данные кнопки", show_alert=True)
        return

    db = SessionLocal()
    try:
        review = db.get(Review, review_id)

        # удалён или уже одобрен другим админом
        if review is None or review.is_approved:
            bot.answer_callback_query(call.id, "Этот отзыв уже обработан")
            _finish_moderation_message(call, REVIEW_DONE_TEXT)
            return

        if action == "ok":
            review.is_approved = True
            db.commit()
            result_text = REVIEW_APPROVED_TEXT
        else:
            db.delete(review)
            db.commit()
            result_text = REVIEW_REJECTED_TEXT
    except Exception:
        db.rollback()
        log.exception("Ошибка модерации отзыва %s", review_id)
        bot.answer_callback_query(call.id, "Ошибка базы данных, попробуйте ещё раз", show_alert=True)
        return
    finally:
        SessionLocal.remove()

    bot.answer_callback_query(call.id, "Готово")
    _finish_moderation_message(call, result_text)


# --- Вспомогательные функции для товаров и авторизации админа -----------

# Данные лежат в json-файлах, а gunicorn работает в нескольких потоках —
# блокировка не даёт двум запросам одновременно списать/перезаписать остатки.
DATA_LOCK = threading.RLock()


def locked(fn):
    @functools.wraps(fn)
    def wrapper(*args, **kwargs):
        with DATA_LOCK:
            return fn(*args, **kwargs)
    return wrapper


def require_admin():
    if not ADMIN_PASSWORD:
        abort(403, description="ADMIN_PASSWORD не задан на сервере")
    supplied = request.headers.get("X-Admin-Password", "")
    if supplied != ADMIN_PASSWORD:
        abort(401, description="Неверный пароль")


def load_products():
    return _load_docs(Product)


_PRODUCTS_CACHE = {"ts": 0.0, "body": None}


# --- «Сообщить о поступлении»: поиск товаров, которые появились на складе, и рассылка подписчикам ---

def _stock_map(p):
    """Остатки товара: {вкус: остаток} либо {"": остаток} без вкусов. None = учёт не ведётся (без ограничений)."""
    vs = p.get("variants")
    if vs:
        return {v.get("name"): v.get("stock") for v in vs}
    return {"": p.get("stock")}


def _restock_events(before, items):
    """before: {id товара: _stock_map}. Возвращает [(id, вкус, название)] для позиций, у которых остаток
    был ровно 0, а стал > 0 (или учёт отключили — товар доступен без ограничений)."""
    events = []
    for p in items:
        old_map = before.get(p.get("id"))
        if not old_map:
            continue
        for key, new in _stock_map(p).items():
            old = old_map.get(key)
            if old is not None and int(old) == 0 and (new is None or int(new) > 0):
                events.append((p.get("id"), key, p.get("name") or "Товар"))
    return events


def _restock_worker(events):
    """Фоновая отправка уведомлений. Выполненные подписки (доставлено / бот заблокирован) удаляются;
    при временном сбое подписка остаётся."""
    if not BASE_URL:
        return
    for pid, variant, name in events:
        try:
            with DocSession() as db:
                subs = [(s.id, s.telegram_id) for s in db.query(StockSubscription).filter(
                    StockSubscription.product_id == pid, StockSubscription.variant == variant).all()]
            if not subs:
                continue
            url = f"{BASE_URL}/?product={pid}" + (f"&size={quote(variant)}" if variant else "")
            markup = types.InlineKeyboardMarkup()
            markup.add(types.InlineKeyboardButton(text="🛍 Открыть товар", web_app=types.WebAppInfo(url=url)))
            title = name + (f" ({variant})" if variant else "")
            text = f"🔔 Отличные новости! Товар {title} снова в наличии на складе! Успейте оформить заказ."
            done = []
            bans = banned_ids()
            for sub_id, tg_id in subs:
                if tg_id in bans:                                # заблокированному не пишем, подписку убираем
                    done.append(sub_id)
                    continue
                for attempt in range(2):
                    try:
                        bot.send_message(tg_id, text, reply_markup=markup)
                        done.append(sub_id)
                    except telebot.apihelper.ApiTelegramException as e:
                        code = getattr(e, "error_code", None)
                        desc = str(getattr(e, "description", "") or e).lower()
                        if code == 429 and attempt == 0:
                            time.sleep(min(_retry_after(e) + 1, 60))
                            continue
                        if code == 403 or (code == 400 and ("chat not found" in desc or "deactivated" in desc)):
                            done.append(sub_id)                  # написать нельзя — подписка бессмысленна
                            set_user_active(tg_id, False)
                        else:
                            log.warning("Уведомление о поступлении не доставлено %s — %s", tg_id, desc)
                    except Exception:
                        log.exception("Сбой отправки уведомления о поступлении %s", tg_id)
                    break
                time.sleep(0.05)
            if done:
                with DocSession() as db:
                    db.query(StockSubscription).filter(StockSubscription.id.in_(done)).delete(synchronize_session=False)
                    db.commit()
            log.info("Поступление «%s»: уведомлено %d из %d", title, len(done), len(subs))
        except Exception:
            log.exception("Не удалось обработать подписки на товар %s", pid)


def delete_subscriptions_for_product(pid):
    try:
        with DocSession() as db:
            db.query(StockSubscription).filter(StockSubscription.product_id == pid).delete()
            db.commit()
    except Exception:
        log.exception("Не удалось удалить подписки на товар %s", pid)


def save_products(items):
    try:
        before = {p.get("id"): _stock_map(p) for p in load_products()}   # остатки до изменения
    except Exception:
        before = None
    _save_docs(Product, items)
    _PRODUCTS_CACHE["body"] = None          # каталог изменился — сбрасываем кэш витрины
    if before:
        try:
            events = _restock_events(before, items)
            if events:                      # отправляем в фоне — чтобы не держать блокировку данных
                threading.Thread(target=_restock_worker, args=(events,), daemon=True).start()
        except Exception:
            log.exception("Не удалось проверить поступление товаров")


def load_orders():
    return _load_docs(Order)


def save_orders(items):
    _save_docs(Order, items)


def load_questions():
    return _load_docs(Question)


def save_questions(items):
    _save_docs(Question, items)


def load_districts():
    return _load_docs(District)


def save_districts(items):
    _save_docs(District, items)


def load_promos():
    return _load_docs(Promo)


def save_promos(items):
    _save_docs(Promo, items)


def load_announcements():
    return _load_docs(Announcement)


def save_announcements(items):
    _save_docs(Announcement, items)


seed_from_files_once()


def replace_catalog_once(flag="catalog_v2"):
    """Разовая замена каталога: все прежние товары удаляются, вместо них — товары из products.json.
    Заказы, баллы и промокоды не затрагиваются. Выполняется один раз (флаг в таблице meta)."""
    try:
        with DocSession() as db:
            if db.get(Meta, flag):
                return
        with open(PRODUCTS_FILE, "r", encoding="utf-8") as f:
            items = json.load(f)
        if not items:
            return
        old_urls = [u for p in _load_docs(Product) for u in (p.get("images") or []) + [p.get("image")]]
        _save_docs(Product, items)                      # лишние (старые) удаляются, новые добавляются
        purge_unused_images(old_urls)                   # фото старых товаров тоже чистим
        with DocSession() as db:
            db.add(Meta(key=flag, value=datetime.now(timezone.utc).isoformat()))
            db.commit()
        log.info("Каталог заменён: %d товаров", len(items))
    except Exception:
        log.exception("Не удалось заменить каталог")


replace_catalog_once()


def fmt_price(n):
    n = float(n)
    if n.is_integer():
        return f"{int(n):,}".replace(",", " ") + " ₽"
    return f"{n:,.2f}".replace(",", " ").replace(".", ",") + " ₽"


def sanitize_images(raw):
    if isinstance(raw, list):
        return [str(u).strip() for u in raw if isinstance(u, (str,)) and str(u).strip()]
    if isinstance(raw, str) and raw.strip():
        return [raw.strip()]
    return []


def sanitize_badge(raw):
    b = str(raw or "").strip().lower()
    return b if b in ALLOWED_BADGES else None


def sanitize_stock(raw):
    """Остаток на складе: целое >= 0 либо None (None = учёт не ведётся, товар без ограничений)."""
    if raw is None or (isinstance(raw, str) and not raw.strip()):
        return None
    try:
        v = int(float(raw))
    except (TypeError, ValueError):
        return None
    return max(0, min(v, 1_000_000))


def qty_by_product(items):
    """Суммарное количество по id товара (один товар может быть в корзине с разными вкусами)."""
    totals = {}
    for i in items:
        try:
            pid = int(i.get("id"))
            qty = int(i.get("qty") or 1)
        except (TypeError, ValueError, AttributeError):
            continue
        totals[pid] = totals.get(pid, 0) + qty
    return totals


def sanitize_variants(raw):
    """Варианты вкусов товара: [{"name": "Манго", "stock": 10 | None}].
    stock=None — для этого вкуса учёт не ведётся (без ограничений). Пустые и повторяющиеся названия отбрасываются."""
    out, seen = [], set()
    if not isinstance(raw, list):
        return out
    for v in raw[:60]:
        if isinstance(v, dict):
            name, stock = v.get("name"), v.get("stock")
        else:
            name, stock = v, None
        name = " ".join(str(name or "").split())[:60]
        if not name or name.casefold() in seen:
            continue
        seen.add(name.casefold())
        out.append({"name": name, "stock": sanitize_stock(stock)})
    return out


def sync_variant_fields(p):
    """Если у товара есть вкусы: sizes = их названия, общий stock = сумма остатков
    (None, если хотя бы у одного вкуса учёт не ведётся). Так витрина и старый код продолжают работать."""
    vs = p.get("variants") or []
    if not vs:
        return
    p["sizes"] = [v["name"] for v in vs]
    stocks = [v.get("stock") for v in vs]
    p["stock"] = None if any(x is None for x in stocks) else sum(int(x) for x in stocks)


def find_variant(p, size):
    """Вкус товара по названию (без учёта регистра и лишних пробелов). Единственный вкус подходит и при пустом size."""
    vs = p.get("variants") or []
    key = " ".join(str(size or "").split()).casefold()
    if not key and len(vs) == 1:
        return vs[0]
    for v in vs:
        if v["name"].casefold() == key:
            return v
    return None


def _lines_by_product(items):
    """{id товара: {вкус/вариант: количество}} по позициям заказа."""
    res = {}
    for i in items:
        try:
            pid = int(i.get("id"))
            qty = int(i.get("qty") or 1)
        except (TypeError, ValueError, AttributeError):
            continue
        size = str(i.get("size") or "").strip()
        res.setdefault(pid, {})
        res[pid][size] = res[pid].get(size, 0) + qty
    return res


def _variant_demand(p, sizes):
    """Сколько нужно по каждому вкусу: ({название вкуса: количество}, ошибка либо None)."""
    demand = {}
    for size, qty in sizes.items():
        v = find_variant(p, size)
        if v is None:
            if not size:
                return demand, f"«{p.get('name')}» — выберите вкус"
            return demand, f"«{p.get('name')}» — вкуса «{size}» больше нет, обновите каталог"
        demand[v["name"]] = demand.get(v["name"], 0) + qty
    return demand, None


def check_stock(items, products_list=None, by_id=None):
    """Только проверяет, хватает ли остатков (ничего не списывает). Возвращает текст ошибки либо None.
    Для товаров со вкусами остаток проверяется отдельно по каждому вкусу."""
    if by_id is None:
        by_id = {p.get("id"): p for p in (products_list or load_products())}
    for pid, sizes in _lines_by_product(items).items():
        p = by_id.get(pid)
        if not p:
            continue
        if p.get("variants"):
            demand, err = _variant_demand(p, sizes)
            if err:
                return err
            for vname, qty in demand.items():
                v = find_variant(p, vname)
                if v.get("stock") is None:
                    continue
                have = int(v["stock"])
                if have <= 0:
                    return f"«{p.get('name')}» ({vname}) — нет в наличии"
                if qty > have:
                    return f"«{p.get('name')}» ({vname}) — доступно только {have} шт."
            continue
        if p.get("stock") is None:
            continue
        qty = sum(sizes.values())
        have = int(p["stock"])
        if have <= 0:
            return f"«{p.get('name')}» — нет в наличии"
        if qty > have:
            return f"«{p.get('name')}» — доступно только {have} шт."
    return None


def reserve_stock(items):
    """Проверяет остатки и списывает их (у товаров со вкусами — с нужного вкуса).
    Возвращает текст ошибки либо None. Вызывать под DATA_LOCK."""
    products_list = load_products()
    by_id = {p.get("id"): p for p in products_list}
    err = check_stock(items, by_id=by_id)
    if err:
        return err
    changed = False
    for pid, sizes in _lines_by_product(items).items():
        p = by_id.get(pid)
        if not p:
            continue
        if p.get("variants"):
            demand, _ = _variant_demand(p, sizes)
            for vname, qty in demand.items():
                v = find_variant(p, vname)
                if v is not None and v.get("stock") is not None:
                    v["stock"] = max(0, int(v["stock"]) - qty)
                    changed = True
            sync_variant_fields(p)
        elif p.get("stock") is not None:
            p["stock"] = max(0, int(p["stock"]) - sum(sizes.values()))
            changed = True
    if changed:
        save_products(products_list)
    return None


def shift_stock(items, sign):
    """Возвращает (sign=+1) или снова списывает (sign=-1, не ниже нуля) остатки по позициям заказа — по вкусам, если они есть."""
    products_list = load_products()
    by_id = {p.get("id"): p for p in products_list}
    changed = False
    for pid, sizes in _lines_by_product(items).items():
        p = by_id.get(pid)
        if not p:
            continue
        if p.get("variants"):
            demand, _ = _variant_demand(p, sizes)      # вкус, которого уже нет, просто пропускаем
            for vname, qty in demand.items():
                v = find_variant(p, vname)
                if v is not None and v.get("stock") is not None:
                    v["stock"] = max(0, int(v["stock"]) + sign * qty)
                    changed = True
            sync_variant_fields(p)
        elif p.get("stock") is not None:
            p["stock"] = max(0, int(p["stock"]) + sign * sum(sizes.values()))
            changed = True
    if changed:
        save_products(products_list)


def order_item_line(i):
    """Строка позиции заказа: для товаров со вкусами — «вкус: …», иначе — вариант в скобках."""
    name, qty = i.get("name", "—"), i.get("qty", 1)
    if i.get("flavor"):
        return f"· {name} — вкус: {i['flavor']} × {qty}"
    return f"· {name} ({i.get('size') or '—'}) × {qty}"


def sanitize_old_price(raw):
    if raw in (None, ""):
        return None
    try:
        v = int(float(raw))
    except (TypeError, ValueError):
        return None
    return v if v > 0 else None


def sanitize_cost_price(raw):
    """Закупочная цена: число >= 0 (до 2 знаков) либо None, если не задана/некорректна."""
    if raw is None or (isinstance(raw, str) and not raw.strip()) or isinstance(raw, bool):
        return None
    try:
        v = round(float(str(raw).replace(",", ".").replace(" ", "")), 2)
    except (TypeError, ValueError):
        return None
    if v != v or v < 0 or v > 100_000_000:      # NaN / отрицательные / абсурдные значения
        return None
    return int(v) if v.is_integer() else v


def sanitize_fee(raw):
    """Цена доставки района: число >= 0 (до 2 знаков) либо None, если некорректна."""
    v = sanitize_cost_price(raw)
    return v if v is not None and v <= 100_000 else None


def _num(v):
    return int(v) if float(v).is_integer() else round(float(v), 2)


def public_product(p):
    """Товар для витрины: закупочная цена и прибыль покупателям не показываются."""
    return {k: v for k, v in p.items() if k not in ("cost_price", "unit_profit")}


def admin_product(p):
    """Товар для админ-панели: + прибыль с единицы (цена продажи − закупочная)."""
    d = dict(p)
    cost = sanitize_cost_price(p.get("cost_price"))
    d["cost_price"] = cost
    d["unit_profit"] = _num(float(p.get("price") or 0) - cost) if cost is not None else None
    return d


def public_order(o):
    """Заказ для покупателя: без закупочных цен и прибыли."""
    d = {k: v for k, v in o.items() if k not in ("profit_total", "profit_complete")}
    d["status_history"] = [{"status": h["status"], "label": h["label"], "at": h["at"]} for h in order_history(o)]
    d["items"] = [{k: v for k, v in i.items() if k not in ("cost_price", "unit_profit", "profit")}
                  if isinstance(i, dict) else i for i in (o.get("items") or [])]
    return d


def admin_order(o, cost_by_id=None):
    """Заказ для админ-панели: прибыль по каждой позиции и общая прибыль заказа.
    Прибыль позиции = (цена продажи − закупочная) × количество. Закупочная берётся из снимка в заказе,
    а для старых заказов (без снимка) — из текущей карточки товара. Данные в базу не пишутся."""
    if cost_by_id is None:
        cost_by_id = {p.get("id"): sanitize_cost_price(p.get("cost_price")) for p in load_products()}
    d = dict(o)
    items, total, complete = [], 0.0, True
    for i in (o.get("items") or []):
        if not isinstance(i, dict):
            items.append(i)
            continue
        it = dict(i)
        cost = sanitize_cost_price(it.get("cost_price"))
        if cost is None:
            try:
                cost = cost_by_id.get(int(it.get("id")))
            except (TypeError, ValueError):
                cost = None
        try:
            price = float(it.get("price") or 0)
            qty = int(it.get("qty") or 1)
        except (TypeError, ValueError):
            price, qty = 0.0, 1
        it["cost_price"] = cost
        if cost is None:
            it["unit_profit"] = None
            it["profit"] = None
            complete = False
        else:
            it["unit_profit"] = _num(price - cost)
            it["profit"] = _num((price - cost) * qty)
            total += (price - cost) * qty
        items.append(it)
    d["items"] = items
    d["status_history"] = order_history(o)
    d["profit_total"] = _num(round(total, 2))
    d["profit_complete"] = complete        # False — у части товаров закупочная цена не задана
    return d


# --- Промокоды -----------------------------------------------------------

def sanitize_positive_int(raw):
    """Возвращает положительное целое либо None, если значение не задано/некорректно."""
    if raw in (None, ""):
        return None
    try:
        v = int(float(raw))
    except (TypeError, ValueError):
        return None
    return v if v > 0 else None


def find_promo_by_code(code):
    code_norm = (code or "").strip().upper()
    if not code_norm:
        return None
    promos = load_promos()
    return next((p for p in promos if p.get("code") == code_norm), None)


def validate_promo_for_use(promo, subtotal, customer_chat_id=None):
    """Проверяет, что промокод можно применить к заказу на сумму subtotal.
    Возвращает текст ошибки либо None, если всё в порядке."""
    if not promo:
        return "Промокод не найден"
    if not promo.get("active", True):
        return "Промокод больше не активен"
    max_uses = promo.get("max_uses")
    if max_uses is not None and int(promo.get("used_count") or 0) >= int(max_uses):
        return "Лимит использований промокода исчерпан"
    min_total = promo.get("min_total")
    if min_total is not None and subtotal < int(min_total):
        return f"Промокод действует от суммы заказа {fmt_price(min_total)}"
    if customer_chat_id and has_customer_used_promo(promo.get("code"), customer_chat_id):
        return "Вы уже использовали этот промокод"
    return None


def has_customer_used_promo(promo_code, customer_chat_id):
    """Проверяет, применял ли этот покупатель данный промокод ранее
    (отменённые заказы не считаются использованием)."""
    if not promo_code or not customer_chat_id:
        return False
    orders = load_orders()
    return any(
        o.get("promo_code") == promo_code
        and o.get("customer_chat_id") == customer_chat_id
        and o.get("status") not in CANCEL_STATUSES
        for o in orders
    )


def compute_promo_discount(promo, subtotal):
    if promo.get("type") == "percent":
        discount = subtotal * float(promo.get("value") or 0) / 100.0
    else:
        discount = float(promo.get("value") or 0)
    discount = max(0.0, min(discount, subtotal))
    return int(round(discount))


# --- Статусы заказа и их связь со складом/баллами ------------------------
# new / contacted  — «в обработке»: остатки НЕ списаны, кешбэк не начислен (баллы к оплате зарезервированы)
# accepted / done  — «принят»: остатки списаны, кешбэк начислен
# rejected / cancelled — «отклонён» / «отменён»: остатки не списаны, баллы возвращены
# courier — «передан курьеру»: как и «принят», товар уже списан со склада
PENDING_STATUSES = {"new", "contacted"}
ACCEPTED_STATUSES = {"accepted", "courier", "done"}
CANCEL_STATUSES = {"rejected", "cancelled"}
ALL_STATUSES = PENDING_STATUSES | ACCEPTED_STATUSES | CANCEL_STATUSES


def _cb_credited(o):
    """Начислен ли кешбэк. У старых заказов флага нет: там кешбэк начислялся сразу вместе со списанием баллов."""
    return bool(o.get("cashback_credited", o.get("loyalty_applied")))


def apply_order_status(o, target):
    """Переводит заказ в статус target и приводит склад и баллы в соответствие.
    Возвращает текст ошибки (заказ при этом не меняется) либо None. Вызывать под DATA_LOCK;
    после успеха вызывающий сохраняет список заказов."""
    tg = o.get("customer_chat_id")
    items = o.get("items") or []
    spend = int(o.get("points_spent") or 0)
    cb = int(o.get("cashback") or 0)
    total = o.get("total") or 0

    have_cb = _cb_credited(o)
    o["cashback_credited"] = have_cb                       # зафиксировать для старых заказов
    have_spend = bool(o.get("loyalty_applied"))
    have_stock = bool(o.get("stock_deducted"))

    want_spend = target not in CANCEL_STATUSES
    want_hold = target in ACCEPTED_STATUSES

    # 1) сначала то, что может не получиться
    spend_acquired = False
    if want_spend and not have_spend and tg:
        try:
            loyalty_apply(tg, spend, 0, 0, f"Оплата баллами, заказ RL-{o.get('id')}")
        except ValueError:
            return "У клиента не хватает баллов, чтобы возобновить заказ"
        spend_acquired = True
        o["loyalty_applied"] = True
    # купон колеса удачи: при возобновлении отменённого заказа снова занимаем его
    coupon_id = (o.get("coupon") or {}).get("id")
    coupon_acquired = False
    if want_spend and coupon_id and tg and not o.get("coupon_applied"):
        if not coupon_reserve(coupon_id, tg, o.get("id"), check_expiry=False):
            if spend_acquired:
                loyalty_revert(tg, spend, 0, 0, f"Возврат баллов, заказ RL-{o.get('id')}")
                o["loyalty_applied"] = False
            return "Купон этого заказа уже использован в другом заказе — возобновить заказ нельзя"
        coupon_acquired = True
        o["coupon_applied"] = True
    if want_hold and not have_stock:
        err = reserve_stock(items)
        if err:
            if spend_acquired:
                loyalty_revert(tg, spend, 0, 0, f"Возврат баллов, заказ RL-{o.get('id')}")
                o["loyalty_applied"] = False
            if coupon_acquired:
                coupon_release(coupon_id)
                o["coupon_applied"] = False
            return err
        o["stock_deducted"] = True

    # 2) затем освобождение
    if not want_hold and have_stock:
        shift_stock(items, +1)
        o["stock_deducted"] = False
    if tg:
        if want_hold and not have_cb:
            loyalty_apply(tg, 0, cb, total, f"Кешбэк за заказ RL-{o.get('id')}")
            o["cashback_credited"] = True
        elif not want_hold and have_cb:
            loyalty_revert(tg, 0, cb, total, f"Отмена кешбэка, заказ RL-{o.get('id')}")
            o["cashback_credited"] = False
        if not want_spend and o.get("loyalty_applied"):
            loyalty_revert(tg, spend, 0, 0, f"Возврат баллов, заказ RL-{o.get('id')}")
            o["loyalty_applied"] = False
    # отклонён / отменён — купон колеса возвращается покупателю
    if not want_spend and coupon_id and o.get("coupon_applied"):
        coupon_release(coupon_id)
        o["coupon_applied"] = False
    o["status"] = target
    # колесо удачи: попытка за оплаченный (принятый) заказ — один раз на заказ; при отмене снимается
    if tg:
        try:
            if want_hold:
                if spin_grant_for_order(o):
                    o["spin_credited"] = True
                    notify_spin_granted(tg, o.get("id"))
            elif not want_hold and spin_revoke_for_order(o):
                o["spin_credited"] = False
        except Exception:
            log.exception("Колесо удачи: не удалось обработать попытку за заказ RL-%s", o.get("id"))
    return None


ORDER_STATUS_TEXT = {
    "new": "новый", "contacted": "в обработке", "accepted": "принят", "courier": "передан курьеру",
    "done": "выполнен", "rejected": "отклонён", "cancelled": "отменён",
}
STATUS_LABELS = {
    "new": "Новый", "contacted": "В обработке", "accepted": "Принят", "courier": "Передан курьеру",
    "done": "Выполнен", "rejected": "Отклонён", "cancelled": "Отменён",
}
# статусы, которые администратор выставляет кнопками Telegram и в админке
ADMIN_FLOW_STATUSES = ("new", "accepted", "courier", "done", "cancelled")


def _now_iso():
    return datetime.now(timezone.utc).isoformat()


def order_history(o):
    """История статусов заказа: [{status, label, at, by}]. У старых заказов без истории
    известна только дата создания (статус «Новый»)."""
    hist = o.get("status_history")
    if not hist:
        hist = [{"status": "new", "at": o.get("created_at"), "by": "customer"}] if o.get("created_at") else []
    return [{"status": h.get("status"), "label": STATUS_LABELS.get(h.get("status"), h.get("status")),
             "at": h.get("at"), "by": h.get("by")} for h in hist]


def set_order_status(o, target, by):
    """Меняет статус (склад и баллы — через apply_order_status) и пишет запись в историю.
    Возвращает (текст_ошибки | None, изменился_ли_статус). Вызывать под DATA_LOCK; сохранение — на вызывающем."""
    old = o.get("status")
    if target == old:
        return None, False
    err = apply_order_status(o, target)
    if err:
        return err, False
    hist = o.setdefault("status_history", [])
    if not hist and old == "new" and o.get("created_at"):
        hist.append({"status": "new", "at": o["created_at"], "by": "customer"})
    now = _now_iso()
    hist.append({"status": target, "at": now, "by": by})
    o["status_changed_at"] = now
    return None, True


def notify_customer_status(o):
    """Сообщение покупателю в Telegram о новом статусе заказа."""
    chat_id = o.get("customer_chat_id")
    if not chat_id:
        return
    st, oid = o.get("status"), o.get("id")
    label = STATUS_LABELS.get(st, st)
    sp, cb = int(o.get("points_spent") or 0), int(o.get("cashback") or 0)
    if st == "accepted":
        text = (f"✅ Ваш заказ RL-{oid} принят!\n\nМы свяжемся с вами в этом чате."
                + (f"\nНачислен кешбэк: {cb} б." if cb else ""))
    elif st == "courier":
        text = f"🚚 Ваш заказ RL-{oid} передан курьеру."
    elif st == "done":
        text = f"🎉 Ваш заказ RL-{oid} выполнен. Спасибо за покупку!"
    elif st == "rejected":
        text = (f"❌ К сожалению, заказ RL-{oid} отклонён."
                + (f"\nСписанные баллы ({sp} б.) возвращены." if sp else "")
                + "\nЕсли остались вопросы — напишите менеджеру.")
    elif st == "cancelled":
        text = (f"❌ Заказ RL-{oid} отменён."
                + (f"\nСписанные баллы ({sp} б.) возвращены." if sp else "")
                + "\nЕсли остались вопросы — напишите менеджеру.")
    else:
        text = f"ℹ️ Статус вашего заказа RL-{oid} изменён."
    try:
        bot.send_message(chat_id, f"{text}\n\nСтатус заказа: {label}")
    except Exception as e:
        log.warning("Не удалось уведомить покупателя о статусе заказа: %s", e)


def _ban_button(order_id, banned):
    """Кнопка чёрного списка под заказом: «Заблокировать» / «Разблокировать» в зависимости от состояния."""
    if banned:
        return types.InlineKeyboardButton("🔓 Разблокировать пользователя", callback_data=f"unban:{order_id}")
    return types.InlineKeyboardButton("🚫 Заблокировать пользователя", callback_data=f"ban:{order_id}")


def ban_only_keyboard(order):
    """Клавиатура только с кнопкой бана (для отклонённых/завершённых заказов); None, если у заказа нет Telegram ID."""
    cid = order.get("customer_chat_id")
    if not cid:
        return None
    kb = types.InlineKeyboardMarkup()
    kb.row(_ban_button(order.get("id"), is_banned(cid)))
    return kb


def status_keyboard(order):
    """Кнопки смены статуса для администратора в Telegram (без текущего статуса)."""
    kb = types.InlineKeyboardMarkup()
    cur = order.get("status")
    btns = [types.InlineKeyboardButton(t, callback_data=f"ost:{code}:{order.get('id')}")
            for code, t in (("accepted", "✅ Принят"), ("courier", "🚚 Передан курьеру"),
                            ("done", "🏁 Выполнен"), ("cancelled", "❌ Отменён")) if code != cur]
    for i in range(0, len(btns), 2):
        kb.row(*btns[i:i + 2])
    if order.get("customer_chat_id"):
        kb.row(_ban_button(order.get("id"), is_banned(order.get("customer_chat_id"))))
    return kb


def order_keyboard(order_id):
    kb = types.InlineKeyboardMarkup()
    kb.row(
        types.InlineKeyboardButton("✅ Принять", callback_data=f"ord:ok:{order_id}"),
        types.InlineKeyboardButton("❌ Отклонить", callback_data=f"ord:no:{order_id}"),
    )
    kb.row(_ban_button(order_id, False))
    return kb


@bot.callback_query_handler(func=lambda c: bool(c.data) and c.data.split(":")[0] in ("ban", "unban"))
def on_ban_button(call: types.CallbackQuery):
    """Кнопка «🚫 Заблокировать пользователя» под заказом: клиент сразу попадает в чёрный список."""
    if not call.from_user or call.from_user.id not in ADMIN_CHAT_IDS:
        bot.answer_callback_query(call.id, "Нет доступа", show_alert=True)
        return
    try:
        action, raw_id = call.data.split(":")
        oid = int(raw_id)
    except ValueError:
        bot.answer_callback_query(call.id, "Некорректные данные кнопки", show_alert=True)
        return
    order = next((o for o in load_orders() if o.get("id") == oid), None)
    cid = order.get("customer_chat_id") if order else None
    if order is None:
        bot.answer_callback_query(call.id, "Заказ не найден", show_alert=True)
        return
    if not cid:
        bot.answer_callback_query(call.id, "У этого заказа нет Telegram ID покупателя", show_alert=True)
        return
    banning = action == "ban"
    if banning and cid in ADMIN_CHAT_IDS:
        bot.answer_callback_query(call.id, "Нельзя заблокировать администратора", show_alert=True)
        return
    ok = ban_user(cid, f"Заказ RL-{oid}") if banning else unban_user(cid)
    if not ok:
        bot.answer_callback_query(call.id, "Ошибка базы данных, попробуйте ещё раз", show_alert=True)
        return
    bot.answer_callback_query(call.id, "🚫 Пользователь заблокирован" if banning else "🔓 Пользователь разблокирован")
    try:                                   # меняем только кнопку бана, остальные кнопки заказа сохраняем
        old = call.message.reply_markup
        kb = types.InlineKeyboardMarkup()
        for row in (old.keyboard if old else []):
            kb.row(*[_ban_button(oid, banning) if (b.callback_data or "").split(":")[0] in ("ban", "unban") else b
                     for b in row])
        bot.edit_message_reply_markup(call.message.chat.id, call.message.message_id, reply_markup=kb)
    except Exception as e:
        log.warning("Не удалось обновить кнопки заказа после бана: %s", e)


@bot.callback_query_handler(func=lambda c: bool(c.data) and c.data.startswith("ord:"))
def on_order_moderation(call: types.CallbackQuery):
    if not call.from_user or call.from_user.id not in ADMIN_CHAT_IDS:
        bot.answer_callback_query(call.id, "Нет доступа", show_alert=True)
        return
    try:
        _, action, raw_id = call.data.split(":")
        oid = int(raw_id)
        if action not in ("ok", "no"):
            raise ValueError
    except ValueError:
        bot.answer_callback_query(call.id, "Некорректные данные кнопки", show_alert=True)
        return

    def finish(note, kb=None):
        try:
            base = (call.message.text or "").split("\n\n📌")[0]
            bot.edit_message_text(f"{base}\n\n{note}", call.message.chat.id, call.message.message_id,
                                  reply_markup=kb)
        except Exception as e:
            log.warning("Не удалось обновить сообщение заказа: %s", e)

    with DATA_LOCK:
        orders = load_orders()
        order = next((o for o in orders if o.get("id") == oid), None)
        if order is None:
            bot.answer_callback_query(call.id, "Заказ не найден", show_alert=True)
            finish("ℹ️ Заказ не найден")
            return
        if order.get("status") not in PENDING_STATUSES:
            bot.answer_callback_query(call.id, "Этот заказ уже обработан")
            finish(f"ℹ️ Уже обработан: {ORDER_STATUS_TEXT.get(order.get('status'), order.get('status'))}")
            return
        try:
            err, _changed = set_order_status(order, "accepted" if action == "ok" else "rejected", "telegram")
            if not err:
                save_orders(orders)
        except Exception:
            log.exception("Ошибка обработки заказа %s", oid)
            bot.answer_callback_query(call.id, "Ошибка базы данных, попробуйте ещё раз", show_alert=True)
            return
        if err:
            bot.answer_callback_query(call.id, err, show_alert=True)   # напр. не хватает остатка — кнопки остаются
            return
        accepted = action == "ok"

    bot.answer_callback_query(call.id, "Готово")
    if accepted:
        finish("📌 Статус: Принят", status_keyboard(order))     # дальше — кнопки «Передан курьеру / Выполнен / Отменён»
    else:
        finish("❌ Заказ отклонён", ban_only_keyboard(order))
    notify_customer_status(order)


@bot.callback_query_handler(func=lambda c: bool(c.data) and c.data.startswith("ost:"))
def on_order_status_button(call: types.CallbackQuery):
    """Смена статуса заказа кнопками в Telegram: принят / передан курьеру / выполнен / отменён."""
    if not call.from_user or call.from_user.id not in ADMIN_CHAT_IDS:
        bot.answer_callback_query(call.id, "Нет доступа", show_alert=True)
        return
    try:
        _, target, raw_id = call.data.split(":")
        oid = int(raw_id)
        if target not in ADMIN_FLOW_STATUSES:
            raise ValueError
    except ValueError:
        bot.answer_callback_query(call.id, "Некорректные данные кнопки", show_alert=True)
        return

    with DATA_LOCK:
        orders = load_orders()
        order = next((o for o in orders if o.get("id") == oid), None)
        if order is None:
            bot.answer_callback_query(call.id, "Заказ не найден", show_alert=True)
            return
        try:
            err, changed = set_order_status(order, target, "telegram")
            if not err and changed:
                save_orders(orders)
        except Exception:
            log.exception("Ошибка смены статуса заказа %s", oid)
            bot.answer_callback_query(call.id, "Ошибка базы данных, попробуйте ещё раз", show_alert=True)
            return
        if err:
            bot.answer_callback_query(call.id, err, show_alert=True)
            return

    if not changed:
        bot.answer_callback_query(call.id, "Этот статус уже установлен")
        return
    bot.answer_callback_query(call.id, "Готово")
    try:
        base = (call.message.text or "").split("\n\n📌")[0].split("\n\n✅ Заказ принят")[0]
        note = f"{base}\n\n📌 Статус: {STATUS_LABELS.get(target, target)}"
        kb = ban_only_keyboard(order) if target in ("done", "cancelled") else status_keyboard(order)
        bot.edit_message_text(note, call.message.chat.id, call.message.message_id, reply_markup=kb)
    except Exception as e:
        log.warning("Не удалось обновить сообщение заказа: %s", e)
    notify_customer_status(order)


# =====================================================================
#  РЕЙТИНГ ТОВАРОВ (1–5 звёзд)
#  • одна оценка на покупателя и товар: ключ — Telegram ID (уникальный индекс в базе);
#  • Telegram ID берётся только из подписанных данных мини-приложения (initData),
#    подпись проверяется на сервере по BOT_TOKEN — подделать чужой ID нельзя;
#  • свою оценку можно изменить (она заменяется, а не добавляется), количество оценок не растёт.
# =====================================================================

try:
    INITDATA_MAX_AGE = int(os.environ.get("INITDATA_MAX_AGE", str(7 * 24 * 3600)))   # сек; 0 — не проверять давность
except ValueError:
    INITDATA_MAX_AGE = 7 * 24 * 3600


def verify_telegram_init_data(init_data):
    """Проверяет подпись initData мини-приложения Telegram (HMAC-SHA256, ключ — от BOT_TOKEN).
    Возвращает словарь пользователя Telegram (id, first_name, username…) либо None."""
    if not init_data or not isinstance(init_data, str) or len(init_data) > 8192:
        return None
    pairs = dict(parse_qsl(init_data, keep_blank_values=True))
    received_hash = pairs.pop("hash", None)
    if not received_hash:
        return None
    check_string = "\n".join(f"{k}={v}" for k, v in sorted(pairs.items()))
    secret = hmac.new(b"WebAppData", BOT_TOKEN.encode("utf-8"), hashlib.sha256).digest()
    expected = hmac.new(secret, check_string.encode("utf-8"), hashlib.sha256).hexdigest()
    if not hmac.compare_digest(expected, received_hash):
        return None
    try:
        auth_date = int(pairs.get("auth_date") or 0)
    except ValueError:
        return None
    if INITDATA_MAX_AGE > 0 and time.time() - auth_date > INITDATA_MAX_AGE:
        return None
    try:
        user = json.loads(pairs.get("user") or "")
        user["id"] = int(user.get("id"))
    except (TypeError, ValueError, AttributeError):
        return None
    return user if user["id"] > 0 else None


def require_tg_user():
    user = verify_telegram_init_data(request.headers.get("X-Telegram-Init-Data", ""))
    if user is None:
        abort(401, description="Не удалось подтвердить Telegram-аккаунт. "
                               "Закройте магазин и откройте его заново из Telegram.")
    return user


def _tg_display_name(user):
    name = " ".join(str(x) for x in (user.get("first_name"), user.get("last_name")) if x)
    name = " ".join(name.split())[:64]
    return name or "Покупатель"


def _iso(dt):
    if dt is not None and dt.tzinfo is None:          # SQLite отдаёт время без пояса
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.isoformat() if dt else None


def rating_stats(product_id=None):
    """{id товара: (средняя оценка с одним знаком, число оценок)}."""
    with DocSession() as db:
        q = db.query(ProductRating.product_id, func.avg(ProductRating.rating), func.count(ProductRating.id))
        if product_id is not None:
            q = q.filter(ProductRating.product_id == product_id)
        rows = q.group_by(ProductRating.product_id).all()
    return {int(pid): (round(float(avg), 1), int(cnt)) for pid, avg, cnt in rows}


def rating_for(product_id):
    return rating_stats(product_id).get(int(product_id), (0, 0))


def delete_ratings_for_product(product_id):
    """Удаляет все оценки товара, возвращает их количество."""
    with DocSession() as db:
        try:
            n = db.query(ProductRating).filter(ProductRating.product_id == product_id) \
                  .delete(synchronize_session=False)
            db.commit()
            return n
        except Exception:
            db.rollback()
            raise


@app.route("/api/ratings/mine", methods=["GET"])
def my_ratings():
    """Все оценки текущего покупателя: {"ratings": {"<id товара>": 1..5}}."""
    user = require_tg_user()
    try:
        with DocSession() as db:
            rows = db.query(ProductRating.product_id, ProductRating.rating) \
                     .filter(ProductRating.telegram_id == user["id"]).all()
    except Exception:
        log.exception("Не удалось загрузить оценки покупателя")
        return jsonify({"error": "Не удалось загрузить оценки"}), 500
    resp = jsonify({"ratings": {str(pid): int(r) for pid, r in rows}})
    resp.headers["Cache-Control"] = "no-store"
    return resp


@app.route("/api/products/<int:pid>/rating", methods=["POST"])
def rate_product(pid):
    """Поставить или изменить свою оценку товара. Тело: {"rating": 1..5}."""
    user = require_tg_user()
    data = request.get_json(force=True, silent=True) or {}
    raw = data.get("rating")
    try:
        if isinstance(raw, bool):
            raise ValueError
        rating = int(raw)
        if float(raw) != rating:                     # 4.5 и т.п. не принимаем
            raise ValueError
    except (TypeError, ValueError):
        abort(400, description="Поставьте оценку от 1 до 5")
    if not 1 <= rating <= 5:
        abort(400, description="Оценка должна быть от 1 до 5")

    with DocSession() as db:
        if db.get(Product, pid) is None:
            abort(404, description="Товар не найден")

    name = _tg_display_name(user)
    username = re.sub(r"[^A-Za-z0-9_]", "", str(user.get("username") or ""))[:64] or None
    now = datetime.now(timezone.utc)
    q_filter = (ProductRating.product_id == pid, ProductRating.telegram_id == user["id"])
    updated = False
    try:
        with DocSession() as db:
            row = db.query(ProductRating).filter(*q_filter).first()
            if row is None:
                db.add(ProductRating(product_id=pid, telegram_id=user["id"], author_name=name,
                                     username=username, rating=rating, created_at=now, updated_at=now))
                try:
                    db.commit()
                except IntegrityError:               # параллельный запрос успел создать оценку — обновим её
                    db.rollback()
                    row = db.query(ProductRating).filter(*q_filter).first()
                    if row is None:
                        raise
                    updated = True
            else:
                updated = True
            if updated:
                row.rating, row.author_name, row.username, row.updated_at = rating, name, username, now
                db.commit()
        avg, count = rating_for(pid)
    except Exception:
        log.exception("Не удалось сохранить оценку товара %s", pid)
        return jsonify({"error": "Не удалось сохранить оценку, попробуйте ещё раз"}), 500
    return jsonify({"ok": True, "product_id": pid, "my_rating": rating, "updated": updated,
                    "rating_avg": avg, "rating_count": count})


RATINGS_ADMIN_LIMIT = 500


@app.route("/api/admin/ratings", methods=["GET"])
def admin_get_ratings():
    """Оценки товаров для админки: список (новые сверху, можно ?product_id=) и сводка по товарам."""
    require_admin()
    raw_pid = (request.args.get("product_id") or "").strip()
    try:
        pid = int(raw_pid) if raw_pid else None
    except ValueError:
        abort(400, description="Некорректный product_id")
    names = {p.get("id"): p.get("name") for p in load_products()}

    def pname(i):
        return names.get(i) or f"Товар #{i} (удалён)"

    try:
        with DocSession() as db:
            q = db.query(ProductRating)
            if pid is not None:
                q = q.filter(ProductRating.product_id == pid)
            total = q.count()
            rows = q.order_by(ProductRating.updated_at.desc(), ProductRating.id.desc()) \
                    .limit(RATINGS_ADMIN_LIMIT).all()
            items = [{
                "id": r.id, "product_id": r.product_id, "product_name": pname(r.product_id),
                "telegram_id": r.telegram_id, "author_name": r.author_name or "", "username": r.username or "",
                "rating": r.rating, "created_at": _iso(r.created_at), "updated_at": _iso(r.updated_at),
            } for r in rows]
        stats = rating_stats()
    except Exception:
        log.exception("Не удалось загрузить оценки для админ-панели")
        return jsonify({"error": "Не удалось загрузить оценки"}), 500
    summary = [{"product_id": k, "product_name": pname(k), "avg": a, "count": c} for k, (a, c) in stats.items()]
    summary.sort(key=lambda s: (-s["count"], s["product_name"]))
    return jsonify({"ratings": items, "total": total, "limit": RATINGS_ADMIN_LIMIT, "summary": summary})


@app.route("/api/admin/ratings/<int:rid>", methods=["DELETE"])
def admin_delete_rating(rid):
    """Удаляет одну оценку (покупатель после этого сможет оценить товар заново)."""
    require_admin()
    with DocSession() as db:
        row = db.get(ProductRating, rid)
        if row is None:
            abort(404, description="Оценка не найдена")
        pid = row.product_id
        try:
            db.delete(row)
            db.commit()
        except Exception:
            db.rollback()
            log.exception("Не удалось удалить оценку %s", rid)
            return jsonify({"error": "Не удалось удалить оценку"}), 500
    avg, count = rating_for(pid)
    return jsonify({"ok": True, "product_id": pid, "rating_avg": avg, "rating_count": count})


@app.route("/api/admin/products/<int:pid>/ratings", methods=["DELETE"])
def admin_reset_product_ratings(pid):
    """Сбрасывает все оценки товара (например, при накрутке)."""
    require_admin()
    try:
        deleted = delete_ratings_for_product(pid)
    except Exception:
        log.exception("Не удалось сбросить оценки товара %s", pid)
        return jsonify({"error": "Не удалось сбросить оценки"}), 500
    return jsonify({"ok": True, "product_id": pid, "deleted": deleted, "rating_avg": 0, "rating_count": 0})


# =====================================================================
#  ПОЛЬЗОВАТЕЛИ БОТА (таблица users) И МАССОВАЯ РАССЫЛКА
# =====================================================================

_USER_TOUCH = {}            # telegram_id -> время последней записи в базу (чтобы не писать на каждый запрос)
_USER_TOUCH_TTL = 600


def touch_user(tg_id, username=None, first_name=None, reactivate=False):
    """Создаёт/обновляет запись о пользователе. reactivate=True (только /start и разблокировка бота)
    возвращает is_active=True. Никогда не бросает исключений — не должна ломать основной запрос."""
    try:
        tg_id = int(tg_id)
    except (TypeError, ValueError):
        return
    if tg_id <= 0:
        return
    now = time.time()
    if not reactivate and now - _USER_TOUCH.get(tg_id, 0) < _USER_TOUCH_TTL:
        return
    username = (str(username or "").lstrip("@").strip()[:64]) or None
    first_name = (str(first_name or "").strip()[:64]) or None
    try:
        with DocSession() as db:
            u = db.query(User).filter(User.telegram_id == tg_id).first()
            if u is None:
                db.add(User(telegram_id=tg_id, username=username, first_name=first_name, is_active=True))
                try:
                    db.commit()
                    _USER_TOUCH[tg_id] = now
                    return
                except IntegrityError:               # параллельный запрос успел создать запись
                    db.rollback()
                    u = db.query(User).filter(User.telegram_id == tg_id).first()
                    if u is None:
                        return
            if username:
                u.username = username
            if first_name:
                u.first_name = first_name
            if reactivate and not u.is_active:
                u.is_active = True
                u.blocked_at = None
            u.last_seen_at = datetime.now(timezone.utc)
            db.commit()
        _USER_TOUCH[tg_id] = now
    except Exception:
        log.exception("Не удалось сохранить пользователя %s", tg_id)


def set_user_active(tg_id, active):
    """Помечает пользователя активным/неактивным (бот заблокирован — is_active=False)."""
    try:
        with DocSession() as db:
            u = db.query(User).filter(User.telegram_id == tg_id).first()
            now = datetime.now(timezone.utc)
            if u is None:
                db.add(User(telegram_id=tg_id, is_active=active, blocked_at=None if active else now))
            else:
                if bool(u.is_active) == bool(active):
                    return
                u.is_active = bool(active)
                u.blocked_at = None if active else now
            db.commit()
    except Exception:
        log.exception("Не удалось обновить is_active пользователя %s", tg_id)


@app.before_request
def _track_webapp_user():
    """Любой запрос мини-приложения с подписанным initData (оно присылает его при каждом открытии
    через /api/ratings/mine и при оценках/заказах) записывает пользователя в таблицу users."""
    p = request.path
    if not p.startswith("/api/") or p.startswith("/api/admin/"):
        return
    init = request.headers.get("X-Telegram-Init-Data")
    if not init:
        return
    try:
        u = verify_telegram_init_data(init)
        if u:
            touch_user(u["id"], u.get("username"), u.get("first_name"))
    except Exception:
        log.exception("Не удалось записать пользователя мини-приложения")


def backfill_users_once():
    """Разовый перенос уже известных покупателей (баллы, заказы, отзывы, оценки) в таблицу users,
    чтобы первая рассылка дошла и до тех, кто был в магазине до появления этого модуля."""
    flag = "users_backfill_v1"
    try:
        with DocSession() as db:
            if db.get(Meta, flag):
                return
            found = {}                                   # telegram_id -> (username, имя)

            def add(tg, username=None, name=None):
                try:
                    tg = int(tg)
                except (TypeError, ValueError):
                    return
                if tg > 0:
                    old = found.get(tg, (None, None))
                    found[tg] = (username or old[0], name or old[1])

            for (tg,) in db.query(LoyaltyUser.telegram_id).all():
                add(tg)
            for tg, name in db.query(Review.telegram_id, Review.author_name).all():
                add(tg, None, name)
            for tg, name, un in db.query(ProductRating.telegram_id, ProductRating.author_name,
                                         ProductRating.username).all():
                add(tg, un, name)
            for o in load_orders():
                add(o.get("customer_chat_id"), o.get("customer_username"), o.get("name"))

            existing = {r[0] for r in db.query(User.telegram_id).all()}
            fresh = [User(telegram_id=tg, username=(un or "").lstrip("@")[:64] or None,
                          first_name=(nm or "")[:64] or None, is_active=True)
                     for tg, (un, nm) in found.items() if tg not in existing]
            db.add_all(fresh)
            db.add(Meta(key=flag, value=datetime.now(timezone.utc).isoformat()))
            db.commit()
            log.info("Пользователи перенесены в таблицу users: %d", len(fresh))
    except Exception:
        log.exception("Не удалось выполнить первичный перенос пользователей")


backfill_users_once()


# --- Массовая рассылка -------------------------------------------------

BROADCAST_TEXT_MAX = 4096        # лимит Telegram на текст сообщения
BROADCAST_CAPTION_MAX = 1024     # лимит Telegram на подпись к фото
BROADCAST_DELAY = 0.05           # ~20 сообщений/сек — ниже лимита Telegram (30/сек)
_BROADCAST_LOCK = threading.Lock()
_BROADCAST = {"job": None}       # состояние последней рассылки (gunicorn работает одним процессом)


def _broadcast_public(job):
    if not job:
        return None
    return {
        "id": job["id"], "status": job["status"], "total": job["total"],
        "sent": job["sent"], "failed": job["failed"], "blocked": job["blocked"],
        "error": job.get("error"), "started_at": job["started_at"], "finished_at": job.get("finished_at"),
        "summary": f"Успешно отправлено: {job['sent']}, ошибок: {job['failed']}",
    }


def _retry_after(e, default=5):
    try:
        return int((getattr(e, "result_json", None) or {}).get("parameters", {}).get("retry_after") or default)
    except (TypeError, ValueError, AttributeError):
        return default


def _broadcast_worker(job, ids, text, photo):
    """Фоновая отправка. Блокировка бота (403) и недоступный чат → is_active=False."""
    markup = types.InlineKeyboardMarkup()
    markup.add(types.InlineKeyboardButton(text="🛍 Открыть каталог", web_app=types.WebAppInfo(url=BASE_URL + "/")))
    try:
        for tg_id in ids:
            retries = 0
            while True:
                try:
                    if photo:
                        bot.send_photo(tg_id, photo, caption=text, reply_markup=markup)
                    else:
                        bot.send_message(tg_id, text, reply_markup=markup)
                    job["sent"] += 1
                except telebot.apihelper.ApiTelegramException as e:
                    code = getattr(e, "error_code", None)
                    desc = str(getattr(e, "description", "") or e)
                    if code == 429 and retries < 3:              # слишком часто — ждём, сколько просит Telegram
                        retries += 1
                        time.sleep(min(_retry_after(e) + 1, 60))
                        continue
                    job["failed"] += 1
                    low = desc.lower()
                    if code == 403 or (code == 400 and ("chat not found" in low or "deactivated" in low)):
                        job["blocked"] += 1
                        set_user_active(tg_id, False)
                    elif code == 400 and job["sent"] == 0:       # ошибка в самом сообщении/фото, а не у пользователя
                        job["error"] = f"Telegram отклонил сообщение: {desc}"
                        log.warning("Рассылка остановлена: %s", desc)
                        return
                    else:
                        log.warning("Рассылка: не доставлено %s — %s", tg_id, desc)
                except Exception:
                    job["failed"] += 1
                    log.exception("Рассылка: сбой отправки %s", tg_id)
                break
            time.sleep(BROADCAST_DELAY)
    finally:
        job["status"] = "aborted" if job.get("error") else "done"
        job["finished_at"] = datetime.now(timezone.utc).isoformat()
        summary = _broadcast_public(job)["summary"]
        log.info("Рассылка %s завершена: %s (заблокировали бота: %d)", job["id"], summary, job["blocked"])
        for admin_id in ADMIN_CHAT_IDS:                          # итог — админам в Telegram
            try:
                bot.send_message(admin_id, "📢 Рассылка завершена.\n" + summary
                                 + (f"\nЗаблокировали бота: {job['blocked']}" if job["blocked"] else "")
                                 + (f"\n⚠️ {job['error']}" if job.get("error") else ""))
            except Exception:
                pass


@app.route("/api/admin/broadcast", methods=["GET"])
def admin_broadcast_status():
    """Размер аудитории и состояние последней рассылки (для опроса из админки)."""
    require_admin()
    with DocSession() as db:
        total = db.query(func.count(User.id)).scalar() or 0
        active = db.query(func.count(User.id)).filter(User.is_active.is_(True)).scalar() or 0
    resp = jsonify({"total_users": total, "active_users": active,
                    "job": _broadcast_public(_BROADCAST["job"])})
    resp.headers["Cache-Control"] = "no-store"
    return resp


@app.route("/api/admin/broadcast", methods=["POST"])
def admin_broadcast():
    """Запускает фоновую рассылку всем is_active=True. Сразу отвечает 202; итоговая статистика
    («Успешно отправлено: X, ошибок: Y») доступна через GET /api/admin/broadcast."""
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    text = str(data.get("text") or "").strip()
    photo = str(data.get("photo_url") or "").strip()
    if not text:
        abort(400, description="Введите текст сообщения")
    if not BASE_URL:
        abort(400, description="Не задан WEBHOOK_URL — нечего подставить в кнопку «Открыть каталог»")
    if photo.startswith("/"):                                    # фото, загруженное через админку (/uploads/…)
        photo = BASE_URL + photo
    if photo and (len(photo) > 2048 or not re.match(r"^https?://\S+$", photo, re.I)):
        abort(400, description="Ссылка на фото должна начинаться с http:// или https://")
    limit = BROADCAST_CAPTION_MAX if photo else BROADCAST_TEXT_MAX
    if len(text) > limit:
        abort(400, description=f"Слишком длинный текст: {len(text)} из {limit} символов"
                               + (" (с фото — не больше 1024)" if photo else ""))

    with _BROADCAST_LOCK:
        cur = _BROADCAST["job"]
        if cur and cur["status"] == "running":
            return jsonify({"error": "Рассылка уже идёт — дождитесь её окончания",
                            "job": _broadcast_public(cur)}), 409
        with DocSession() as db:
            ids = [r[0] for r in db.query(User.telegram_id).filter(User.is_active.is_(True))
                                   .order_by(User.id).all()]
        bans = banned_ids()                                      # заблокированным рассылка не уходит
        ids = [i for i in ids if i not in bans]
        if not ids:
            abort(400, description="Нет активных получателей")
        job = {"id": uuid.uuid4().hex[:8], "status": "running", "total": len(ids),
               "sent": 0, "failed": 0, "blocked": 0, "error": None,
               "started_at": datetime.now(timezone.utc).isoformat(), "finished_at": None}
        _BROADCAST["job"] = job
        threading.Thread(target=_broadcast_worker, args=(job, ids, text, photo), daemon=True).start()
    return jsonify({"job": _broadcast_public(job)}), 202


# =====================================================================
#  БРОШЕННЫЕ КОРЗИНЫ: синхронизация корзины и напоминание в Telegram
# =====================================================================

CART_REMIND_AFTER_MIN = _env_float("CART_REMIND_AFTER_MIN", 30)      # через сколько минут тишины напоминаем
CART_CHECK_INTERVAL_MIN = _env_float("CART_CHECK_INTERVAL_MIN", 10)  # как часто проверяем
CART_KEEP_DAYS = 30                                                  # старые корзины удаляем
CART_MAX_ITEMS = 50
CART_REMINDER_TEXT = ("👋 Вы оставили товары в корзине!\n"
                      "Мы сохранили ваш выбор. Хотите завершить заказ прямо сейчас?")


def sanitize_cart_items(raw):
    """Чистит корзину, пришедшую с клиента. None — если это вообще не список."""
    if not isinstance(raw, list):
        return None
    out = []
    for it in raw[:CART_MAX_ITEMS]:
        if not isinstance(it, dict):
            continue
        try:
            pid, qty = int(it.get("id")), int(it.get("qty"))
            price = float(it.get("price") or 0)
        except (TypeError, ValueError):
            continue
        if pid <= 0 or qty <= 0 or not math.isfinite(price):
            continue
        price = int(price) if price == int(price) else round(price, 2)
        out.append({"id": pid, "name": str(it.get("name") or "")[:120],
                    "size": str(it.get("size") or "")[:64], "qty": min(qty, 99), "price": price})
    return out


def clear_cart_sync(tg_id):
    """Удаляет сохранённую корзину пользователя. Не бросает исключений."""
    try:
        with DocSession() as db:
            db.query(CartSync).filter(CartSync.telegram_id == int(tg_id)).delete()
            db.commit()
    except Exception:
        log.exception("Не удалось очистить сохранённую корзину %s", tg_id)


@app.route("/api/cart/sync", methods=["POST"])
def cart_sync():
    """Фоновая синхронизация корзины из мини-приложения. Пользователь определяется по подписи
    Telegram (initData), а не по telegram_id из тела — так чужую корзину не подменить.
    Пустой список = корзину очистили (или оформили заказ) → запись удаляется."""
    user = require_tg_user()
    data = request.get_json(force=True, silent=True) or {}
    items = sanitize_cart_items(data.get("items"))
    if items is None:
        abort(400, description="items должен быть списком")
    tg_id = user["id"]
    if not items:
        clear_cart_sync(tg_id)
        return jsonify({"ok": True, "cleared": True})
    try:
        with DocSession() as db:
            row = db.query(CartSync).filter(CartSync.telegram_id == tg_id).first()
            now = datetime.now(timezone.utc)
            if row is None:
                db.add(CartSync(telegram_id=tg_id, cart_data=items, updated_at=now, is_reminded=False))
                try:
                    db.commit()
                    return jsonify({"ok": True})
                except IntegrityError:                  # параллельный запрос успел создать запись
                    db.rollback()
                    row = db.query(CartSync).filter(CartSync.telegram_id == tg_id).first()
                    if row is None:
                        raise
            if row.cart_data != items:                  # состав изменился → новый отсчёт и новое напоминание
                row.cart_data = items
                row.updated_at = now
                row.is_reminded = False
                db.commit()
    except Exception:
        log.exception("Не удалось сохранить корзину %s", tg_id)
        return jsonify({"error": "Не удалось сохранить корзину"}), 500
    return jsonify({"ok": True})


@app.route("/api/cart/sync", methods=["GET"])
def cart_restore():
    """Сохранённая корзина текущего пользователя — мини-приложение восстанавливает её по кнопке из напоминания."""
    user = require_tg_user()
    try:
        with DocSession() as db:
            row = db.query(CartSync).filter(CartSync.telegram_id == user["id"]).first()
            items = list(row.cart_data or []) if row else []
    except Exception:
        log.exception("Не удалось загрузить сохранённую корзину")
        return jsonify({"error": "Не удалось загрузить корзину"}), 500
    resp = jsonify({"items": items})
    resp.headers["Cache-Control"] = "no-store"
    return resp


def _cart_unclaim(row_id):
    try:
        with DocSession() as db:
            db.query(CartSync).filter(CartSync.id == row_id).update({"is_reminded": False})
            db.commit()
    except Exception:
        log.exception("Не удалось вернуть корзину в очередь напоминаний")


def run_cart_reminders():
    """Один проход: корзины, не менявшиеся ≥ CART_REMIND_AFTER_MIN минут, без заказа после них и с
    is_reminded=False получают push. После отправки is_reminded=True — повторно не напоминаем
    (пока пользователь не изменит состав корзины)."""
    if not BASE_URL:
        return 0
    now = datetime.now(timezone.utc)
    cutoff = now - timedelta(minutes=CART_REMIND_AFTER_MIN)
    with DocSession() as db:
        db.query(CartSync).filter(CartSync.updated_at < now - timedelta(days=CART_KEEP_DAYS)).delete()
        db.commit()
        rows = db.query(CartSync.id, CartSync.telegram_id, CartSync.updated_at).filter(
            CartSync.is_reminded.is_(False), CartSync.updated_at <= cutoff).all()
        ids = [r[1] for r in rows]
        inactive = {r[0] for r in db.query(User.telegram_id).filter(
            User.telegram_id.in_(ids), User.is_active.is_(False)).all()} if ids else set()
    if not rows:
        return 0
    inactive |= set(banned_ids())                # заблокированным напоминания не шлём

    last_order = {}                              # telegram_id -> время последнего заказа
    for o in load_orders():
        try:
            tg = int(o.get("customer_chat_id"))
            dt = datetime.fromisoformat(str(o.get("created_at")))
        except (TypeError, ValueError):
            continue
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        if tg not in last_order or dt > last_order[tg]:
            last_order[tg] = dt

    markup = types.InlineKeyboardMarkup()
    markup.add(types.InlineKeyboardButton(text="🛒 Перейти в корзину",
                                          web_app=types.WebAppInfo(url=BASE_URL + "/?open=cart")))
    sent = 0
    for row_id, tg_id, upd in rows:
        if upd.tzinfo is None:                   # SQLite отдаёт время без пояса
            upd = upd.replace(tzinfo=timezone.utc)
        if last_order.get(tg_id) and last_order[tg_id] >= upd:
            clear_cart_sync(tg_id)               # заказ уже оформлен — корзина не брошена
            continue
        with DocSession() as db:                 # атомарно «забираем» запись: два процесса не отправят дубль
            claimed = db.query(CartSync).filter(
                CartSync.id == row_id, CartSync.is_reminded.is_(False),
                CartSync.updated_at <= cutoff).update({"is_reminded": True})
            db.commit()
        if claimed != 1 or tg_id in inactive:    # изменили корзину в этот момент / бот заблокирован
            continue
        try:
            bot.send_message(tg_id, CART_REMINDER_TEXT, reply_markup=markup)
            sent += 1
        except telebot.apihelper.ApiTelegramException as e:
            code = getattr(e, "error_code", None)
            desc = str(getattr(e, "description", "") or e).lower()
            if code == 403 or (code == 400 and ("chat not found" in desc or "deactivated" in desc)):
                set_user_active(tg_id, False)
            elif code == 429 or (code or 0) >= 500:
                _cart_unclaim(row_id)            # временный сбой — повторим на следующем проходе
                if code == 429:
                    break
            else:
                log.warning("Напоминание о корзине не доставлено %s — %s", tg_id, desc)
        except Exception:
            _cart_unclaim(row_id)
            log.exception("Сбой отправки напоминания о корзине %s", tg_id)
        time.sleep(0.05)
    if sent:
        log.info("Напоминаний о брошенных корзинах отправлено: %d", sent)
    return sent


def _cart_reminder_loop():
    time.sleep(60)                               # дать приложению стартовать
    while True:
        try:
            run_cart_reminders()
        except Exception:
            log.exception("Сбой проверки брошенных корзин")
        time.sleep(max(60, CART_CHECK_INTERVAL_MIN * 60))


def start_cart_reminder_thread():
    """Фоновый поток вместо APScheduler: без новых зависимостей (на Render pip-install не меняем).
    Отключить можно переменной окружения CART_REMINDERS=0."""
    if os.environ.get("CART_REMINDERS", "1") == "0":
        log.info("Напоминания о брошенных корзинах отключены (CART_REMINDERS=0)")
        return
    threading.Thread(target=_cart_reminder_loop, name="cart-reminders", daemon=True).start()


# --- «Сообщить о поступлении»: подписка из карточки товара ----------------

NOTIFY_MAX_PER_USER = 50


@app.route("/api/products/notify-subscribe", methods=["POST"])
def notify_subscribe():
    """Подписка на поступление товара (или конкретного вкуса). Пользователь определяется по подписи
    Telegram (initData), telegram_id из тела не используется. Повторная подписка — не ошибка."""
    user = require_tg_user()
    data = request.get_json(force=True, silent=True) or {}
    try:
        pid = int(data.get("product_id"))
    except (TypeError, ValueError):
        abort(400, description="Не указан товар")
    p = next((x for x in load_products() if x.get("id") == pid), None)
    if p is None:
        abort(404, description="Товар не найден")
    if p.get("variants"):
        v = find_variant(p, " ".join(str(data.get("size") or "").split()))
        if v is None:
            abort(400, description="Выберите вкус")
        variant, stock = v["name"], v.get("stock")
    else:
        variant, stock = "", p.get("stock")
    if stock is None or int(stock) > 0:
        abort(400, description="Товар уже в наличии — подписка не нужна")
    tg_id = user["id"]
    try:
        with DocSession() as db:
            exists = db.query(StockSubscription).filter(
                StockSubscription.telegram_id == tg_id, StockSubscription.product_id == pid,
                StockSubscription.variant == variant).first()
            if exists:
                return jsonify({"ok": True, "already": True})
            if db.query(func.count(StockSubscription.id)).filter(
                    StockSubscription.telegram_id == tg_id).scalar() >= NOTIFY_MAX_PER_USER:
                abort(400, description="Слишком много подписок — дождитесь поступления прежних")
            db.add(StockSubscription(telegram_id=tg_id, product_id=pid, variant=variant))
            try:
                db.commit()
            except IntegrityError:              # параллельный запрос уже создал такую же подписку
                db.rollback()
                return jsonify({"ok": True, "already": True})
    except HTTPException:
        raise
    except Exception:
        log.exception("Не удалось сохранить подписку на поступление")
        return jsonify({"error": "Не удалось оформить подписку"}), 500
    return jsonify({"ok": True, "already": False})


# =====================================================================
#  ЧЁРНЫЙ СПИСОК (таблица banned_users)
# =====================================================================

BAN_MESSAGE = "Доступ заблокирован администратором"
BAN_SCREEN_TEXT = "⛔️ Ваш аккаунт заблокирован. По всем вопросам обратитесь к менеджеру"
_BAN_CACHE = {"ids": frozenset(), "ts": 0.0}
_BAN_TTL = 15            # сек: так часто каждый процесс перечитывает список из базы (бан в этом процессе действует сразу)


def banned_ids():
    """Множество заблокированных Telegram ID (кэш на несколько секунд — проверка на каждом запросе дешёвая).
    При сбое базы возвращается последний известный список: магазин не должен падать из-за чёрного списка."""
    now = time.time()
    if now - _BAN_CACHE["ts"] > _BAN_TTL:
        try:
            with DocSession() as db:
                _BAN_CACHE["ids"] = frozenset(r[0] for r in db.query(BannedUser.telegram_id).all())
        except Exception:
            log.exception("Не удалось загрузить чёрный список")
        _BAN_CACHE["ts"] = now
    return _BAN_CACHE["ids"]


def is_banned(tg_id):
    try:
        return int(tg_id) in banned_ids()
    except (TypeError, ValueError):
        return False


def ban_user(tg_id, reason=""):
    """Добавляет ID в чёрный список (повторный бан обновляет причину). True — успех."""
    try:
        tg_id = int(tg_id)
        reason = (reason or "").strip()[:255] or None
        with DocSession() as db:
            row = db.query(BannedUser).filter(BannedUser.telegram_id == tg_id).first()
            if row is None:
                db.add(BannedUser(telegram_id=tg_id, reason=reason))
            elif reason:
                row.reason = reason
            try:
                db.commit()
            except IntegrityError:                    # параллельный бан того же ID — результат тот же
                db.rollback()
        _BAN_CACHE["ts"] = 0.0
        banned_ids()
        return True
    except Exception:
        log.exception("Не удалось заблокировать %s", tg_id)
        return False


def unban_user(tg_id):
    try:
        with DocSession() as db:
            db.query(BannedUser).filter(BannedUser.telegram_id == int(tg_id)).delete()
            db.commit()
        _BAN_CACHE["ts"] = 0.0
        banned_ids()
        return True
    except Exception:
        log.exception("Не удалось разблокировать %s", tg_id)
        return False


def _claimed_user_ids():
    """Telegram ID клиента из запроса: подписанный initData (надёжно) + ID из тела/параметров запроса
    (их можно подделать, но подделка работает только против самого себя — забаненный ID всё равно блокируется)."""
    ids = set()
    init = request.headers.get("X-Telegram-Init-Data")
    if init:
        u = verify_telegram_init_data(init)
        if u and u.get("id"):
            ids.add(int(u["id"]))
    for key in ("telegram_id", "tg_id"):
        try:
            ids.add(int(request.args.get(key)))
        except (TypeError, ValueError):
            pass
    if request.method in ("POST", "PUT", "PATCH"):
        data = request.get_json(force=True, silent=True)
        if isinstance(data, dict):
            cands = [data.get("telegram_id"), data.get("tg_id")]
            if isinstance(data.get("tg_user"), dict):
                cands.append(data["tg_user"].get("id"))
            for c in cands:
                try:
                    ids.add(int(c))
                except (TypeError, ValueError):
                    pass
    return ids


@app.before_request
def _block_banned():
    """Каталог, корзина, заказы и остальное API магазина закрыты для заблокированных клиентов: 403.
    Не затрагиваются админка (/api/admin/*) и /api/config (контакт менеджера нужен на экране блокировки)."""
    p = request.path
    if not (p.startswith("/api/") or p == "/products.json"):
        return
    if p.startswith("/api/admin/") or p == "/api/config":
        return
    bans = banned_ids()
    if not bans:
        return
    try:
        hit = _claimed_user_ids() & bans
    except Exception:
        log.exception("Не удалось проверить чёрный список")
        return
    if hit:
        resp = jsonify({"error": BAN_MESSAGE, "banned": True})
        resp.status_code = 403
        resp.headers["X-Banned"] = "1"                   # по нему мини-приложение показывает экран блокировки
        return resp


def _ban_row(row, info):
    username, name = info.get(row.telegram_id, (None, None))
    return {"telegram_id": row.telegram_id, "reason": row.reason or "",
            "banned_at": row.banned_at.isoformat() if row.banned_at else None,
            "username": username, "name": name}


def _ban_names(ids):
    """Имя/username заблокированных — из users, а если там нет, из их заказов."""
    info = {}
    if not ids:
        return info
    with DocSession() as db:
        for u in db.query(User).filter(User.telegram_id.in_(list(ids))).all():
            info[u.telegram_id] = (u.username, u.first_name)
    try:
        for o in load_orders():
            try:
                tg = int(o.get("customer_chat_id"))
            except (TypeError, ValueError):
                continue
            if tg in ids and not any(info.get(tg, (None, None))):
                info[tg] = (o.get("customer_username"), o.get("name"))
    except Exception:
        log.exception("Не удалось подтянуть имена заблокированных из заказов")
    return info


@app.route("/api/admin/bans", methods=["GET"])
def admin_list_bans():
    require_admin()
    with DocSession() as db:
        rows = db.query(BannedUser).order_by(BannedUser.banned_at.desc()).all()
    info = _ban_names({r.telegram_id for r in rows})
    return jsonify({"bans": [_ban_row(r, info) for r in rows]})


@app.route("/api/admin/bans", methods=["POST"])
def admin_add_ban():
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    try:
        tg_id = int(str(data.get("telegram_id") or "").strip())
    except ValueError:
        abort(400, description="Telegram ID — это число")
    if tg_id <= 0 or tg_id > 2 ** 62:
        abort(400, description="Некорректный Telegram ID")
    if tg_id in ADMIN_CHAT_IDS:
        abort(400, description="Нельзя заблокировать администратора")
    if not ban_user(tg_id, str(data.get("reason") or "Добавлен вручную")):
        return jsonify({"error": "Не удалось заблокировать"}), 500
    with DocSession() as db:
        row = db.query(BannedUser).filter(BannedUser.telegram_id == tg_id).first()
    return jsonify({"ban": _ban_row(row, _ban_names({tg_id}))})


@app.route("/api/admin/bans/<int:tg_id>", methods=["DELETE"])
def admin_remove_ban(tg_id):
    require_admin()
    if not unban_user(tg_id):
        return jsonify({"error": "Не удалось разблокировать"}), 500
    return jsonify({"ok": True})


# --- Telegram handlers -------------------------------------------------

@bot.my_chat_member_handler()
def on_my_chat_member(upd: types.ChatMemberUpdated):
    """Пользователь заблокировал бота (kicked) или разблокировал (member) — обновляем is_active."""
    try:
        if upd.chat.type != "private":
            return
        status = upd.new_chat_member.status
        if status in ("kicked", "left"):
            set_user_active(upd.chat.id, False)
        elif status == "member":
            touch_user(upd.chat.id, upd.from_user.username, upd.from_user.first_name, reactivate=True)
    except Exception:
        log.exception("Не удалось обработать my_chat_member")


@bot.message_handler(commands=["start"])
def cmd_start(message: types.Message):
    if message.from_user:                      # запоминаем пользователя для рассылки (и возвращаем is_active=True)
        touch_user(message.from_user.id, message.from_user.username,
                   message.from_user.first_name, reactivate=True)
        if is_banned(message.from_user.id):        # заблокированному — только сообщение, без кнопки магазина
            bot.send_message(message.chat.id, BAN_SCREEN_TEXT)
            return
    if not BASE_URL:
        bot.send_message(
            message.chat.id,
            "RED LINE SHOP: мини-апп ещё не сконфигурирован (не задан WEBHOOK_URL)."
        )
        return

    keyboard = types.InlineKeyboardMarkup()
    keyboard.add(
        types.InlineKeyboardButton(
            text="🚀 Открыть RED LINE SHOP",
            web_app=types.WebAppInfo(url=BASE_URL + "/")
        )
    )

    if SHOP_CONTACT:
        keyboard.add(
            types.InlineKeyboardButton(
                text="💬 Написать менеджеру",
                url=f"https://t.me/{SHOP_CONTACT}"
            )
        )

    keyboard.row(
        types.InlineKeyboardButton(text="📢 Канал", url=CHANNEL_URL),
        types.InlineKeyboardButton(text="⭐ Отзывы", url=REVIEWS_URL),
    )

    is_admin = bool(message.from_user) and message.from_user.id in ADMIN_CHAT_IDS
    if is_admin:
        keyboard.add(
            types.InlineKeyboardButton(
                text="Панель администратора",
                web_app=types.WebAppInfo(url=BASE_URL + "/admin")
            )
        )

    bot.send_message(
        message.chat.id,
        "🖤 *RED LINE SHOP*\n\n"
        "*Абакан. Всё оригинал.*\n"
        "Выбирайте товары в каталоге.\n\n"
        "🚚 Встреча в центре и самовывоз — бесплатно\n"
        "📍 Встреча за центром — 50–200 ₽ (зависит от расстояния)\n"
        "⚡ Экспресс-доставка — 100–200 ₽\n\n"
        "По вопросам вкуса и консультациям — кнопка «Написать менеджеру».\n\n"
        "Нажмите кнопку ниже, чтобы открыть каталог и оформить заказ.",
        reply_markup=keyboard,
        parse_mode="Markdown",
    )



@bot.message_handler(func=lambda m: True, content_types=["text"])
def fallback(message: types.Message):
    cmd_start(message)


# --- Flask routes --------------------------------------------------------

@app.route("/", methods=["GET"])
def index():
    return serve_html("index.html")


# --- Настройки магазина: минимальная сумма заказа (хранится в таблице meta) -------------

MIN_ORDER_KEY = "min_order_amount"
MIN_ORDER_DEFAULT = int(_env_float("MIN_ORDER_AMOUNT", 1000))     # пока админ не задал своё значение
MIN_ORDER_MAX = 1_000_000


def get_min_order_amount():
    """Минимальная сумма заказа в ₽ (0 — ограничение выключено). Читается из базы при каждом вызове,
    поэтому изменение в админке действует сразу, в том числе при нескольких процессах."""
    try:
        with DocSession() as db:
            row = db.get(Meta, MIN_ORDER_KEY)
            if row is not None and str(row.value or "").strip() != "":
                return max(0, min(int(float(row.value)), MIN_ORDER_MAX))
    except Exception:
        log.exception("Не удалось прочитать минимальную сумму заказа")
    return MIN_ORDER_DEFAULT


@app.route("/api/admin/settings", methods=["GET"])
def admin_get_settings():
    require_admin()
    return jsonify({"min_order_amount": get_min_order_amount()})


@app.route("/api/admin/settings", methods=["PUT"])
def admin_update_settings():
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    if "min_order_amount" in data:
        raw = data.get("min_order_amount")
        try:
            value = int(float(str(raw).replace(" ", "").replace(",", ".")))
        except (TypeError, ValueError):
            abort(400, description="Введите минимальную сумму числом (0 — без ограничения)")
        if value < 0 or value > MIN_ORDER_MAX:
            abort(400, description=f"Сумма должна быть от 0 до {MIN_ORDER_MAX:,}".replace(",", " ") + " ₽")
        try:
            with DocSession() as db:
                row = db.get(Meta, MIN_ORDER_KEY)
                if row is None:
                    db.add(Meta(key=MIN_ORDER_KEY, value=str(value)))
                else:
                    row.value = str(value)
                db.commit()
        except Exception:
            log.exception("Не удалось сохранить минимальную сумму заказа")
            return jsonify({"error": "Не удалось сохранить настройку"}), 500
    return jsonify({"min_order_amount": get_min_order_amount()})


@app.route("/api/config", methods=["GET"])
def public_config():
    return jsonify({"contact": SHOP_CONTACT, "channel_url": CHANNEL_URL, "reviews_url": REVIEWS_URL, "delivery_fee": DELIVERY_FEE,
                    "min_order_amount": get_min_order_amount(),
                    "free_delivery_from": FREE_DELIVERY_FROM, "pickup_points": PICKUP_POINTS,
                    "cashback_percent": CASHBACK_PERCENT, "max_points_percent": MAX_POINTS_PERCENT,
                    "point_value": POINT_VALUE})


@app.route("/api/districts", methods=["GET"])
def public_districts():
    """Активные районы доставки с ценами (для выбора при оформлении заказа)."""
    items = [x for x in load_districts() if x.get("active", True)]
    resp = jsonify([{"id": x["id"], "name": x.get("name"), "fee": x.get("fee") or 0,
                     "payments": allowed_payments(x)} for x in items])
    resp.headers["Cache-Control"] = "no-store"
    return resp


@app.route("/api/loyalty/balance", methods=["GET"])
def loyalty_balance():
    """Баланс баллов покупателя. Нет записи — создаём с балансом 0."""
    try:
        tg_id = int(request.args.get("telegram_id", ""))
        if tg_id <= 0:
            raise ValueError
    except (TypeError, ValueError):
        abort(400, description="Некорректный telegram_id")
    try:
        return jsonify(loyalty_get(tg_id))
    except Exception:
        log.exception("Не удалось получить баланс баллов")
        return jsonify({"error": "Не удалось получить баланс"}), 500


def parse_points(raw):
    """points_to_spend → целое число >= 0 (баллы списываются только целыми)."""
    if raw in (None, ""):
        return 0
    if isinstance(raw, bool):
        abort(400, description="Некорректное количество баллов")
    try:
        v = float(raw)
        if v < 0 or v != int(v):
            raise ValueError
    except (TypeError, ValueError, OverflowError):
        abort(400, description="Укажите количество баллов целым числом")
    return int(v)


def max_points_for(goods_total):
    """Максимум баллов к списанию: скидка в рублях (points * POINT_VALUE) не больше MAX_POINTS_PERCENT от суммы заказа."""
    return max(0, int(goods_total * MAX_POINTS_PERCENT / 100 / POINT_VALUE + 1e-9))


def cashback_points(paid_rub):
    """Кешбэк в баллах: round((сумма_рублями * 5%) / 0,5), округление «half up»."""
    return int(math.floor(paid_rub * CASHBACK_PERCENT / 100 / POINT_VALUE + 0.5 + 1e-9))


def order_loyalty_args(o):
    return (o.get("customer_chat_id"), int(o.get("points_spent") or 0),
            int(o.get("cashback") or 0), o.get("total") or 0)


@app.route("/products.json", methods=["GET"])
def products():
    # каталог берётся из базы; ответ держим в памяти 15 секунд (сбрасывается при любом изменении товаров),
    # чтобы не дёргать Neon на каждое открытие
    now = time.time()
    body = _PRODUCTS_CACHE["body"]
    if body is None or now - _PRODUCTS_CACHE["ts"] > 15:
        try:
            stats = rating_stats()
        except Exception:                          # сбой рейтингов не должен ломать каталог
            log.exception("Не удалось получить рейтинги товаров")
            stats = {}
        items = []
        for p in load_products():
            d = public_product(p)
            d["rating_avg"], d["rating_count"] = stats.get(p.get("id"), (0, 0))
            items.append(d)
        body = json.dumps(items, ensure_ascii=False).encode("utf-8")
        _PRODUCTS_CACHE["body"] = body
        _PRODUCTS_CACHE["ts"] = now
    resp = Response(body, mimetype="application/json")
    resp.headers["Cache-Control"] = "public, max-age=30"
    return resp


def parse_delivery(raw):
    """Проверяет блок доставки из заказа и возвращает (delivery, error)."""
    raw = raw if isinstance(raw, dict) else {}
    mode = raw.get("mode")
    if mode not in ("pickup", "delivery"):
        return None, "Выберите самовывоз или доставку"

    d = {"mode": mode, "point": None, "address": None, "asap": True, "date": None, "time": None, "fee": 0,
         "district_id": None, "district": None, "district_fee": None, "payment_method": None}
    if mode == "pickup":
        point = (raw.get("point") or "").strip()
        if point not in PICKUP_POINTS:
            return None, "Выберите пункт самовывоза"
        d["point"] = point
    else:
        address = (raw.get("address") or "").strip()
        if len(address) < 5:
            return None, "Укажите адрес доставки"
        d["address"] = address[:300]
        d["fee"] = DELIVERY_FEE
        # район и его цена берутся из базы (присланным клиентом ценам не верим)
        districts = [x for x in load_districts() if x.get("active", True)]
        if districts:
            try:
                did = int(raw.get("district_id"))
            except (TypeError, ValueError):
                return None, "Выберите район доставки"
            dist = next((x for x in districts if x.get("id") == did), None)
            if dist is None:
                return None, "Выбранный район недоступен — выберите другой"
            d["district_id"] = dist["id"]
            d["district"] = dist.get("name")
            d["district_fee"] = sanitize_fee(dist.get("fee")) or 0
            d["fee"] = d["district_fee"]
            # способ оплаты: только из разрешённых для района
            allowed = allowed_payments(dist)
            pm = str(raw.get("payment_method") or "").strip()
            if not pm and len(allowed) == 1:
                pm = allowed[0]
            if not pm:
                return None, "Выберите способ оплаты"
            if pm not in allowed:
                return None, "Этот способ оплаты недоступен для выбранного района"
            d["payment_method"] = pm

    if not raw.get("asap", True):
        date_s = (raw.get("date") or "").strip()
        time_s = (raw.get("time") or "").strip()
        try:
            datetime.strptime(date_s, "%Y-%m-%d")
            datetime.strptime(time_s, "%H:%M")
        except ValueError:
            return None, "Укажите дату и время"
        d["asap"] = False
        d["date"] = date_s
        d["time"] = time_s
    return d, None


def delivery_text(d):
    if not isinstance(d, dict) or not d:
        return ""
    if d.get("mode") == "delivery":
        fee_txt = fmt_price(d["fee"]) if d.get("fee") else "бесплатно"
        line = (f"🚚 Доставка ({fee_txt}): "
                + (f"{d['district']}, " if d.get("district") else "") + f"{d.get('address') or '—'}")
        if d.get("payment_method"):
            line += f"\n💳 Оплата: {PAYMENT_LABELS.get(d['payment_method'], d['payment_method'])}"
    else:
        line = f"📍 Самовывоз: {d.get('point') or '—'}"
    if d.get("asap", True):
        when = "⚡ Как можно скорее"
    else:
        try:
            day = datetime.strptime(d.get("date", ""), "%Y-%m-%d").strftime("%d.%m")
        except ValueError:
            day = d.get("date") or ""
        when = f"🕒 {day} в {d.get('time') or ''}"
    return line + "\n" + when


@app.route("/api/order", methods=["POST"])
@app.route("/api/orders", methods=["POST"])
@locked
def create_order():
    data = request.get_json(force=True, silent=True) or {}

    name = (data.get("name") or "").strip()
    phone = (data.get("phone") or "").strip()
    comment = (data.get("comment") or "").strip()
    items = data.get("items") or []

    if not name or not phone:
        abort(400, description="Укажите имя и телефон")
    if not isinstance(items, list) or not items:
        abort(400, description="Корзина пуста")
    for it in items:
        try:
            if not isinstance(it, dict) or int(it.get("qty") or 1) < 1:
                raise ValueError
        except (TypeError, ValueError):
            abort(400, description="Некорректное количество товара")

    delivery, delivery_err = parse_delivery(data.get("delivery"))
    if delivery_err:
        abort(400, description=delivery_err)

    # цены берём из базы, а не из запроса: итог заказа считается только на сервере
    _products_by_id = {p.get("id"): p for p in load_products()}
    for it in items:
        try:
            _p = _products_by_id.get(int(it.get("id")))
        except (TypeError, ValueError):
            _p = None
        if _p is None:
            abort(400, description=f"Товар «{it.get('name') or '—'}» больше не продаётся — обновите каталог")
        it["price"] = int(_p.get("price") or 0)
        if _p.get("variants"):                              # товар со вкусами: вкус обязателен и должен существовать
            _v = find_variant(_p, it.get("size"))
            if _v is None:
                _sz = " ".join(str(it.get("size") or "").split())
                abort(400, description=(f"«{_p.get('name')}»: вкуса «{_sz}» больше нет — обновите каталог" if _sz
                                        else f"«{_p.get('name')}»: выберите вкус"))
            it["size"] = _v["name"]
            it["flavor"] = _v["name"]

    subtotal = sum(int(i.get("price") or 0) * int(i.get("qty") or 1) for i in items)

    # минимальная сумма заказа: проверяем по ценам из базы (до промокода и баллов), клиент это не обойдёт
    min_amount = get_min_order_amount()
    if min_amount > 0 and subtotal < min_amount:
        abort(400, description=f"Минимальная сумма заказа — {fmt_price(min_amount)}. "
                               f"Добавьте товаров ещё на {fmt_price(min_amount - subtotal)}.")

    tg_user = data.get("tg_user") or {}
    try:
        customer_chat_id = int(tg_user.get("id")) if tg_user.get("id") else None
    except (TypeError, ValueError):
        customer_chat_id = None
    customer_username = (tg_user.get("username") or "").strip() or None

    promo_code_raw = (data.get("promo_code") or "").strip()
    promo = None
    discount = 0
    if promo_code_raw:
        promo = find_promo_by_code(promo_code_raw)
        promo_err = validate_promo_for_use(promo, subtotal, customer_chat_id)
        if promo_err:
            abort(400, description=promo_err)
        discount = compute_promo_discount(promo, subtotal)

    # --- купон колеса удачи (хранится на сервере, принадлежит подписанному Telegram-аккаунту) ---
    coupon = None
    gift = None
    coupon_id_raw = data.get("coupon_id")
    if coupon_id_raw not in (None, ""):
        if promo_code_raw:
            abort(400, description="Купон нельзя совместить с промокодом — выберите что-то одно")
        signed = verify_telegram_init_data(request.headers.get("X-Telegram-Init-Data", ""))
        if signed is None:
            abort(401, description="Не удалось подтвердить Telegram-аккаунт. Откройте магазин из Telegram заново.")
        if customer_chat_id and customer_chat_id != signed["id"]:
            abort(403, description="Купон принадлежит другому аккаунту")
        customer_chat_id = signed["id"]
        try:
            coupon_id = int(coupon_id_raw)
        except (TypeError, ValueError):
            abort(400, description="Некорректный купон")
        coupon, coupon_err = coupon_lookup(coupon_id, customer_chat_id)
        if coupon_err:
            abort(400, description=coupon_err)
        if coupon["kind"] == "free_delivery" and delivery["mode"] != "delivery":
            abort(400, description="Купон на бесплатную доставку действует только при доставке")
        if coupon["kind"] == "percent":
            discount = compute_promo_discount({"type": "percent", "value": coupon["value"]}, subtotal)
        elif coupon["kind"] == "gift":
            gift = coupon.get("gift_text") or coupon["title"]

    # --- баллы: проверяем до любых списаний ---
    goods_total = subtotal - discount                       # сумма корзины с учётом промокода
    if delivery["mode"] == "delivery":
        delivery["fee"] = delivery_fee_for(goods_total, delivery.get("district_fee"))   # цена района; бесплатно от FREE_DELIVERY_FROM
        if coupon and coupon["kind"] == "free_delivery":
            delivery["fee"] = 0                             # купон колеса: бесплатная доставка
    points_to_spend = parse_points(data.get("points_to_spend"))
    if points_to_spend:
        if not customer_chat_id:
            abort(400, description="Оплата баллами доступна только при заказе из Telegram")
        try:
            balance = loyalty_get(customer_chat_id)["points_balance"]
        except Exception:
            log.exception("Не удалось прочитать баланс баллов")
            return jsonify({"error": "Не удалось проверить баланс баллов"}), 500
        if points_to_spend > balance:
            abort(400, description=f"Недостаточно баллов: на балансе {balance}")
        max_points = max_points_for(goods_total)
        if points_to_spend > max_points:
            abort(400, description=f"Баллами можно оплатить не больше {MAX_POINTS_PERCENT:g}% суммы заказа "
                                   f"(до {max_points} баллов)")

    points_discount = round(points_to_spend * POINT_VALUE, 2)      # скидка в рублях = баллы * 0,5
    total = round(goods_total - points_discount + delivery["fee"], 2)   # к оплате рублями
    cashback = cashback_points(total) if customer_chat_id else 0       # баллы за оплаченные рубли

    # остатки только проверяем: списание — после того, как админ нажмёт «Принять»
    stock_err = check_stock(items)
    if stock_err:
        abort(400, description=stock_err)

    orders = load_orders()
    new_id = (max([o.get("id", 0) for o in orders], default=0) + 1)

    # купон занимаем атомарно (UPDATE ... WHERE status='active'): один купон — один заказ
    coupon_reserved = False
    if coupon:
        if not coupon_reserve(coupon["id"], customer_chat_id, new_id):
            abort(400, description="Купон уже использован или срок его действия истёк")
        coupon_reserved = True

    new_balance = None
    if customer_chat_id:
        try:
            # баллы к оплате резервируем сразу, кешбэк начислится при принятии заказа
            new_balance = loyalty_apply(customer_chat_id, points_to_spend, 0, 0, "Оплата баллами нового заказа")
        except ValueError:
            if coupon_reserved:
                coupon_release(coupon["id"])
            abort(400, description="Недостаточно баллов на балансе")
        except Exception:
            if coupon_reserved:
                coupon_release(coupon["id"])
            log.exception("Не удалось обновить баланс баллов")
            return jsonify({"error": "Не удалось списать баллы, попробуйте ещё раз"}), 500

    # снимок закупочной цены на момент заказа (для расчёта прибыли; клиентские значения игнорируем)
    _cost_by_id = {p.get("id"): sanitize_cost_price(p.get("cost_price")) for p in load_products()}
    for it in items:
        try:
            it["cost_price"] = _cost_by_id.get(int(it.get("id")))
        except (TypeError, ValueError):
            it["cost_price"] = None

    order = {
        "id": new_id,
        "created_at": datetime.now(timezone.utc).isoformat(),
        "name": name,
        "phone": phone,
        "comment": comment,
        "items": items,
        "subtotal": subtotal,
        "discount": discount,
        "promo_code": promo.get("code") if promo else None,
        "delivery": delivery,
        "payment_method": delivery.get("payment_method"),
        "total": total,
        "customer_chat_id": customer_chat_id,
        "customer_username": customer_username,
        "status": "new",
        "status_history": [{"status": "new", "at": datetime.now(timezone.utc).isoformat(), "by": "customer"}],
        "stock_deducted": False,
        "cashback_credited": False,
        "goods_total": goods_total,
        "points_spent": points_to_spend,
        "points_discount": points_discount,
        "cashback": cashback,
        "loyalty_applied": bool(customer_chat_id),
        "coupon": ({"id": coupon["id"], "code": coupon["code"], "kind": coupon["kind"],
                    "value": coupon["value"], "title": coupon["title"], "gift_text": coupon.get("gift_text")}
                   if coupon else None),
        "coupon_applied": bool(coupon),
        "gift": gift,
        "spin_credited": False,
        "messages": [],
    }
    orders.append(order)
    save_orders(orders)
    if customer_chat_id:
        clear_cart_sync(customer_chat_id)      # заказ оформлен — корзина больше не «брошена»

    if promo:
        promos = load_promos()
        for p in promos:
            if p.get("id") == promo.get("id"):
                p["used_count"] = int(p.get("used_count") or 0) + 1
        save_promos(promos)

    items_lines = "\n".join(order_item_line(i) for i in items)
    # для менеджера — с категорией и серией, т.к. названия вкусов повторяются в разных линейках
    _by_id = {p.get("id"): p for p in load_products()}
    def _where(i):
        try:
            p = _by_id.get(int(i.get("id")))
        except (TypeError, ValueError):
            p = None
        return " → ".join(x for x in (p.get("category"), p.get("subcategory")) if x) if p else ""
    admin_items_lines = "\n".join(
        order_item_line(i)
        + (f"\n   📁 {_where(i)}" if _where(i) else "")
        for i in items
    )

    delivery_block = delivery_text(delivery)
    if delivery["mode"] == "delivery":
        fee_line = f"Доставка: {fmt_price(delivery['fee']) if delivery['fee'] else 'бесплатно'}\n"
    else:
        fee_line = ""
    loyalty_line = (f"Оплачено баллами: {points_to_spend} б. ({fmt_price(points_discount)}) | "
                    f"Кешбэк после подтверждения: {cashback} б. ({fmt_price(cashback * POINT_VALUE)})\n")

    discount_line = ""
    if discount > 0 and promo:
        discount_line = (
            f"Сумма товаров: {fmt_price(subtotal)}\n"
            f"Промокод: {promo.get('code')} (−{fmt_price(discount)})\n"
        )
    elif discount > 0 and coupon:
        discount_line = (
            f"Сумма товаров: {fmt_price(subtotal)}\n"
            f"Купон колеса: {coupon['title']} (−{fmt_price(discount)})\n"
        )
    elif coupon:
        discount_line = f"Купон колеса: {coupon['title']}\n"
    if gift:
        discount_line += f"🎁 Подарок: {gift}\n"

    if customer_chat_id:
        try:
            bot.send_message(
                customer_chat_id,
                "✅ Заказ оформлен!\n\n"
                f"Номер заказа: RL-{new_id}\n"
                f"{items_lines}\n\n"
                f"{delivery_block}\n\n"
                f"{discount_line}"
                f"{fee_line}"
                f"{loyalty_line}"
                f"Итого: {fmt_price(total)}\n\n"
                "Заказ в обработке. Как только менеджер его примет, мы сообщим вам в этом чате."
            )
        except Exception as e:
            log.warning("Не удалось отправить подтверждение покупателю: %s", e)

    admin_text = (
        f"🛒 Новый заказ RL-{new_id}\n\n"
        f"Клиент: {name}\n"
        f"Телефон: {phone}\n"
        + (f"Telegram: @{customer_username}\n" if customer_username else "")
        + f"\n{admin_items_lines}\n\n"
        f"{delivery_block}\n\n"
        f"{discount_line}"
        f"{fee_line}"
        f"{loyalty_line}"
        f"Итого: {fmt_price(total)}\n"
        + (f"\nКомментарий: {comment}\n" if comment else "")
        + "\nТовар спишется со склада после нажатия «Принять»."
    )
    kb = order_keyboard(new_id)
    for admin_id in ADMIN_CHAT_IDS:
        try:
            bot.send_message(admin_id, admin_text, reply_markup=kb)
        except Exception as e:
            log.warning("Не удалось уведомить администратора %s: %s", admin_id, e)

    return jsonify({"ok": True, "order_id": new_id, "total": total, "points_spent": points_to_spend,
                    "points_discount": points_discount, "cashback": cashback, "points_balance": new_balance,
                    "delivery_fee": delivery["fee"], "district": delivery.get("district"),
                    "payment_method": delivery.get("payment_method")}), 201


@app.route("/api/promo/check", methods=["POST"])
def check_promo():
    """Проверка промокода из корзины (до оформления заказа)."""
    data = request.get_json(force=True, silent=True) or {}
    code = (data.get("code") or "").strip()
    try:
        subtotal = int(float(data.get("subtotal") or 0))
    except (TypeError, ValueError):
        subtotal = 0
    tg_user = data.get("tg_user") or {}
    try:
        customer_chat_id = int(tg_user.get("id")) if tg_user.get("id") else None
    except (TypeError, ValueError):
        customer_chat_id = None
    if not code:
        abort(400, description="Введите промокод")

    promo = find_promo_by_code(code)
    err = validate_promo_for_use(promo, subtotal, customer_chat_id)
    if err:
        abort(400, description=err)

    discount = compute_promo_discount(promo, subtotal)
    return jsonify({
        "ok": True,
        "code": promo.get("code"),
        "type": promo.get("type"),
        "value": promo.get("value"),
        "discount": discount,
        "new_total": subtotal - discount,
    })


@app.route("/api/orders", methods=["GET"])
def customer_orders():
    """История заказов покупателя (по его Telegram ID)."""
    try:
        tg_id = int(request.args.get("tg_id", ""))
    except (TypeError, ValueError):
        abort(400, description="Некорректный tg_id")
    orders = load_orders()
    mine = [o for o in orders if o.get("customer_chat_id") == tg_id]
    mine.sort(key=lambda o: o.get("id", 0), reverse=True)
    return jsonify([public_order(o) for o in mine])


@app.route("/api/orders/<int:oid>/cancel", methods=["POST"])
@locked
def customer_cancel_order(oid):
    """Покупатель отменяет свой заказ, если он ещё не взят в обработку."""
    data = request.get_json(force=True, silent=True) or {}
    try:
        tg_id = int(data.get("tg_id"))
    except (TypeError, ValueError):
        abort(400, description="Некорректный tg_id")

    orders = load_orders()
    order = next((o for o in orders if o.get("id") == oid), None)
    if not order:
        abort(404, description="Заказ не найден")
    if order.get("customer_chat_id") != tg_id:
        abort(403, description="Это не ваш заказ")
    if order.get("status") != "new":
        abort(400, description="Заказ уже обработан — отмена недоступна")

    err, _changed = set_order_status(order, "cancelled", "customer")   # вернёт баллы, товар на склад (если был списан)
    if err:
        abort(400, description=err)
    save_orders(orders)
    notify_customer_status(order)

    for admin_id in ADMIN_CHAT_IDS:
        try:
            bot.send_message(admin_id, f"❌ Клиент отменил заказ RL-{oid}")
        except Exception as e:
            log.warning("Не удалось уведомить администратора %s: %s", admin_id, e)

    return jsonify(public_order(order))


@app.route("/api/question", methods=["POST"])
@locked
def create_question():
    data = request.get_json(force=True, silent=True) or {}

    question = (data.get("question") or "").strip()
    product_name = (data.get("product_name") or "").strip()
    try:
        product_id = int(data.get("product_id"))
    except (TypeError, ValueError):
        product_id = None

    if not question:
        abort(400, description="Введите вопрос")

    tg_user = data.get("tg_user") or {}
    try:
        customer_chat_id = int(tg_user.get("id")) if tg_user.get("id") else None
    except (TypeError, ValueError):
        customer_chat_id = None
    customer_username = (tg_user.get("username") or "").strip() or None

    questions = load_questions()
    new_id = (max([q.get("id", 0) for q in questions], default=0) + 1)
    entry = {
        "id": new_id,
        "created_at": datetime.now(timezone.utc).isoformat(),
        "product_id": product_id,
        "product_name": product_name,
        "question": question,
        "customer_chat_id": customer_chat_id,
        "customer_username": customer_username,
        "status": "new",
        "messages": [],
    }
    questions.append(entry)
    save_questions(questions)

    if customer_chat_id:
        try:
            bot.send_message(
                customer_chat_id,
                "✅ Ваш вопрос отправлен администратору.\n\n"
                f"Товар: {product_name}\n"
                f"Вопрос: {question}\n\n"
                "Мы ответим вам в этом чате."
            )
        except Exception as e:
            log.warning("Не удалось отправить подтверждение по вопросу: %s", e)

    admin_text = (
        f"❓ Новый вопрос по товару «{product_name}»\n\n"
        + (f"От: @{customer_username}\n\n" if customer_username else "\n")
        + f"{question}\n\n"
        "Откройте панель администратора (вкладка «Вопросы»), чтобы ответить клиенту."
    )
    for admin_id in ADMIN_CHAT_IDS:
        try:
            bot.send_message(admin_id, admin_text)
        except Exception as e:
            log.warning("Не удалось уведомить администратора %s: %s", admin_id, e)

    return jsonify({"ok": True, "question_id": new_id}), 201


# --- «Чего не хватает в наличии?»: пожелания по ассортименту ---------------------------------------

@app.route("/api/product-requests", methods=["POST"])
def create_product_request():
    user = require_tg_user()                      # автор — только из подписанного initData
    data = request.get_json(force=True, silent=True) or {}
    raw = data.get("text")
    text = raw.replace("\r\n", "\n").strip() if isinstance(raw, str) else ""
    text = re.sub(r"\n{3,}", "\n\n", text)
    if not text:
        abort(400, description="Напишите, чего не хватает в наличии")
    if len(text) > REQUEST_MAX_TEXT:
        abort(400, description=f"Слишком длинное сообщение (максимум {REQUEST_MAX_TEXT} символов)")

    tg_id = user["id"]
    name = _tg_display_name(user)
    username = re.sub(r"[^A-Za-z0-9_]", "", str(user.get("username") or ""))[:64] or None

    db = SessionLocal()
    try:
        with DATA_LOCK:
            if engine.dialect.name == "postgresql":      # несколько воркеров: лимит проверяем под блокировкой на пользователя
                db.execute(text_sql("SELECT pg_advisory_xact_lock(:k)"), {"k": tg_id})
            now = datetime.now(timezone.utc)
            last = (db.query(func.max(ProductRequest.created_at))
                    .filter(ProductRequest.telegram_id == tg_id).scalar())
            if last is not None:
                if last.tzinfo is None:                   # SQLite отдаёт время без пояса
                    last = last.replace(tzinfo=timezone.utc)
                wait = REQUEST_COOLDOWN - (now - last).total_seconds()
                if wait > 0:
                    retry = int(math.ceil(wait))
                    resp = jsonify({
                        "error": f"Пожелания можно отправлять раз в {REQUEST_COOLDOWN // 60} минут. "
                                 f"Попробуйте через {retry // 60}:{retry % 60:02d}",
                        "retry_after": retry,
                    })
                    resp.status_code = 429
                    resp.headers["Retry-After"] = str(retry)
                    db.rollback()
                    return resp
            row = ProductRequest(telegram_id=tg_id, username=username, author_name=name,
                                 text=text, status="new", created_at=now)
            db.add(row)
            db.commit()
            req_id, created = row.id, row.created_at
    except HTTPException:
        raise
    except Exception:
        db.rollback()
        log.exception("Не удалось сохранить пожелание")
        return jsonify({"error": "Не удалось отправить. Попробуйте позже"}), 500

    who = f"{name} (@{username})" if username else name
    admin_text = (
        "🛒 Пожелание по ассортименту\n"
        f"От: {who}, ID {tg_id}\n"
        f"Дата: {created.astimezone(timezone(timedelta(hours=7))).strftime('%d.%m.%Y %H:%M')} (Абакан)\n\n"
        f"{text}\n\n"
        "Все пожелания — в панели администратора, вкладка «Пожелания»."
    )
    for admin_id in ADMIN_CHAT_IDS:
        try:
            bot.send_message(admin_id, admin_text)
        except Exception as e:
            log.warning("Не удалось уведомить администратора %s: %s", admin_id, e)
    return jsonify({"ok": True, "id": req_id}), 201


@app.route("/api/admin/product-requests", methods=["GET"])
def admin_get_product_requests():
    require_admin()
    db = SessionLocal()
    try:
        items = (db.query(ProductRequest)
                 .order_by(ProductRequest.created_at.desc(), ProductRequest.id.desc())
                 .limit(1000).all())
        return jsonify([r.to_admin() for r in items])
    except Exception:
        log.exception("Не удалось загрузить пожелания")
        return jsonify({"error": "Не удалось загрузить пожелания"}), 500


@app.route("/api/admin/product-requests/<int:rid>", methods=["PUT"])
def admin_update_product_request(rid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    status = data.get("status")
    if status not in REQUEST_STATUSES:
        abort(400, description="Неизвестный статус")
    db = SessionLocal()
    try:
        row = db.get(ProductRequest, rid)
        if row is None:
            abort(404, description="Пожелание не найдено")
        row.status = status
        db.commit()
        return jsonify(row.to_admin())
    except HTTPException:
        raise
    except Exception:
        db.rollback()
        log.exception("Не удалось обновить пожелание")
        return jsonify({"error": "Не удалось обновить статус"}), 500


@app.route("/api/admin/product-requests/<int:rid>", methods=["DELETE"])
def admin_delete_product_request(rid):
    require_admin()
    db = SessionLocal()
    try:
        row = db.get(ProductRequest, rid)
        if row is None:
            abort(404, description="Пожелание не найдено")
        db.delete(row)
        db.commit()
        return jsonify({"ok": True})
    except HTTPException:
        raise
    except Exception:
        db.rollback()
        log.exception("Не удалось удалить пожелание")
        return jsonify({"error": "Не удалось удалить"}), 500


_THUMB_CACHE = OrderedDict()
_THUMB_MAX = 400                      # превью держим в памяти (по ~15–40 КБ), старые вытесняются
_THUMB_WIDTHS = (240, 480, 800)


def make_thumb(data, width):
    """Уменьшенная копия фото (WebP). None — если уменьшать нельзя (gif/анимация/нет Pillow)."""
    if Image is None:
        return None
    try:
        img = Image.open(io.BytesIO(data))
        if getattr(img, "n_frames", 1) > 1 or img.width <= width:
            return None
        img.thumbnail((width, width * 4))
        if img.mode not in ("RGB", "RGBA"):
            img = img.convert("RGBA" if "transparency" in img.info or img.mode in ("P", "LA") else "RGB")
        buf = io.BytesIO()
        img.save(buf, "WEBP", quality=80, method=4)
        return buf.getvalue()
    except Exception:
        return None


@app.route("/uploads/<path:filename>", methods=["GET"])
def uploaded_file(filename):
    # фото лежат в базе; имена — uuid, содержимое не меняется, кэшируем надолго
    # ?w=240|480|800 — уменьшенная копия для карточек каталога (в разы легче оригинала)
    w = request.args.get("w", type=int)
    if w not in _THUMB_WIDTHS:
        w = None
    key = (filename, w)
    if w and key in _THUMB_CACHE:
        _THUMB_CACHE.move_to_end(key)
        body, mime = _THUMB_CACHE[key]
    else:
        with DocSession() as db:
            img = db.get(StoredImage, filename)
            if img is None:
                abort(404)
            body, mime = img.data, img.content_type
        if w:
            thumb = make_thumb(body, w)
            if thumb is not None:
                body, mime = thumb, "image/webp"
            _THUMB_CACHE[key] = (body, mime)
            while len(_THUMB_CACHE) > _THUMB_MAX:
                _THUMB_CACHE.popitem(last=False)
    resp = Response(body, mimetype=mime)
    resp.headers["Cache-Control"] = "public, max-age=2592000, immutable"
    resp.set_etag(f"{filename}-{w}" if w else filename)
    return resp.make_conditional(request)


@app.route("/admin", methods=["GET"])
def admin_page():
    return serve_html("admin.html")


@app.route("/brand/<path:filename>", methods=["GET"])
def brand_file(filename):
    resp = send_from_directory(os.path.join(APP_DIR, "brand"), filename)
    resp.headers["Cache-Control"] = "public, max-age=86400"
    return resp


@app.route("/healthz", methods=["GET"])
def healthz():
    return {"status": "ok"}


# --- Admin API -------------------------------------------------------

@app.route("/api/admin/login", methods=["POST"])
def admin_login():
    require_admin()
    return jsonify({"ok": True})


@app.route("/api/admin/products", methods=["GET"])
def admin_get_products():
    require_admin()
    return jsonify([admin_product(p) for p in load_products()])


@app.route("/api/admin/products", methods=["POST"])
@locked
def admin_create_product():
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    items = load_products()
    new_id = (max([p.get("id", 0) for p in items], default=0) + 1)
    sizes_raw = data.get("sizes", "")
    sizes = [s.strip() for s in sizes_raw.split(",") if s.strip()] if isinstance(sizes_raw, str) else (sizes_raw or [])
    try:
        price = int(float(data.get("price") or 0))
    except (TypeError, ValueError):
        price = 0
    images = sanitize_images(data.get("images") if "images" in data else data.get("image"))
    product = {
        "id": new_id,
        "name": (data.get("name") or "").strip(),
        "category": (data.get("category") or "").strip(),
        "subcategory": (data.get("subcategory") or "").strip(),
        "price": price,
        "old_price": sanitize_old_price(data.get("old_price")),
        "badge": sanitize_badge(data.get("badge")),
        "sizes": sizes or ["Стандарт"],
        "swatch": int(data.get("swatch") or 0) % 6,
        "desc": (data.get("desc") or "").strip(),
        "images": images,
        "image": images[0] if images else None,
        "stock": sanitize_stock(data.get("stock")),
        "cost_price": sanitize_cost_price(data.get("cost_price")),
    }
    _variants = sanitize_variants(data.get("variants"))
    if _variants:                                           # учёт остатков по вкусам
        product["variants"] = _variants
        sync_variant_fields(product)
    items.append(product)
    save_products(items)
    return jsonify(admin_product(product)), 201


@app.route("/api/admin/products/<int:pid>", methods=["PUT"])
@locked
def admin_update_product(pid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    items = load_products()
    for p in items:
        if p.get("id") == pid:
            if "name" in data:
                p["name"] = (data.get("name") or "").strip()
            if "category" in data:
                p["category"] = (data.get("category") or "").strip()
            if "subcategory" in data:
                p["subcategory"] = (data.get("subcategory") or "").strip()
            if "price" in data:
                try:
                    p["price"] = int(float(data.get("price") or 0))
                except (TypeError, ValueError):
                    pass
            if "old_price" in data:
                p["old_price"] = sanitize_old_price(data.get("old_price"))
            if "cost_price" in data:
                p["cost_price"] = sanitize_cost_price(data.get("cost_price"))
            if "badge" in data:
                p["badge"] = sanitize_badge(data.get("badge"))
            if "variants" in data:
                _variants = sanitize_variants(data.get("variants"))
                if _variants:
                    p["variants"] = _variants
                    sync_variant_fields(p)
                else:
                    p.pop("variants", None)                 # вернуться к общему остатку без вкусов
            if "sizes" in data and not p.get("variants"):
                sizes_raw = data.get("sizes", "")
                p["sizes"] = [s.strip() for s in sizes_raw.split(",") if s.strip()] if isinstance(sizes_raw, str) else (sizes_raw or p["sizes"])
            if "stock" in data and not p.get("variants"):
                p["stock"] = sanitize_stock(data.get("stock"))
            elif "stock" in data and "variants" not in data:
                abort(400, description="Остаток этого товара задаётся по вкусам")
            if "desc" in data:
                p["desc"] = (data.get("desc") or "").strip()
            if "swatch" in data:
                p["swatch"] = int(data.get("swatch") or 0) % 6
            old_imgs = list(p.get("images") or [])
            if "images" in data:
                images = sanitize_images(data.get("images"))
                p["images"] = images
                p["image"] = images[0] if images else None
            elif "image" in data:
                images = sanitize_images(data.get("image"))
                p["images"] = images
                p["image"] = images[0] if images else None
            save_products(items)
            purge_unused_images(set(old_imgs) - set(p.get("images") or []))
            return jsonify(admin_product(p))
    abort(404, description="Товар не найден")


@app.route("/api/admin/products/<int:pid>/variant-stock", methods=["PUT"])
@locked
def admin_set_variant_stock(pid):
    """Меняет остаток одного вкуса: {"name": "Манго", "stock": 10} или {"name": "Манго", "delta": -1}."""
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    name = " ".join(str(data.get("name") or "").split())
    if not name:
        abort(400, description="Не указан вкус")
    items = load_products()
    for p in items:
        if p.get("id") != pid:
            continue
        v = find_variant(p, name) if p.get("variants") else None
        if v is None:
            abort(404, description="Вкус не найден")
        if "delta" in data:
            try:
                delta = int(data.get("delta"))
            except (TypeError, ValueError):
                abort(400, description="Некорректное изменение остатка")
            cur = int(v["stock"]) if v.get("stock") is not None else 0
            v["stock"] = max(0, min(1_000_000, cur + delta))
        else:
            v["stock"] = sanitize_stock(data.get("stock"))
        sync_variant_fields(p)
        save_products(items)
        return jsonify(admin_product(p))
    abort(404, description="Товар не найден")


@app.route("/api/admin/products/<int:pid>", methods=["DELETE"])
@locked
def admin_delete_product(pid):
    require_admin()
    items = load_products()
    new_items = [p for p in items if p.get("id") != pid]
    if len(new_items) == len(items):
        abort(404, description="Товар не найден")
    removed = next((p for p in items if p.get("id") == pid), {})
    save_products(new_items)
    purge_unused_images(removed.get("images") or [])
    try:
        delete_ratings_for_product(pid)         # оценки удалённого товара больше не нужны
    except Exception:
        log.exception("Не удалось удалить оценки товара %s", pid)
    delete_subscriptions_for_product(pid)       # и подписки на поступление
    return jsonify({"ok": True})


@app.route("/api/admin/upload", methods=["POST"])
def admin_upload():
    require_admin()
    file = request.files.get("file")
    if not file or not file.filename:
        abort(400, description="Файл не передан")
    ext = os.path.splitext(file.filename)[1].lower()
    if ext not in ALLOWED_IMAGE_EXT:
        abort(400, description="Недопустимый формат файла")
    data, content_type, ext = prepare_image(file.read(), ext)
    filename = f"{uuid.uuid4().hex}{ext}"
    with DocSession() as db:
        try:
            db.add(StoredImage(filename=filename, content_type=content_type, data=data))
            db.commit()
        except Exception:
            db.rollback()
            log.exception("Не удалось сохранить фото в базе")
            return jsonify({"error": "Не удалось сохранить фото"}), 500
    return jsonify({"url": f"/uploads/{filename}"}), 201


@app.route("/api/admin/promos", methods=["GET"])
def admin_get_promos():
    require_admin()
    promos = load_promos()
    promos.sort(key=lambda p: p.get("id", 0), reverse=True)
    return jsonify(promos)


@app.route("/api/admin/promos", methods=["POST"])
@locked
def admin_create_promo():
    require_admin()
    data = request.get_json(force=True, silent=True) or {}

    code = (data.get("code") or "").strip().upper()
    if not code:
        abort(400, description="Укажите код промокода")

    promo_type = (data.get("type") or "").strip().lower()
    if promo_type not in ALLOWED_PROMO_TYPES:
        abort(400, description="Некорректный тип скидки")

    try:
        value = float(data.get("value"))
    except (TypeError, ValueError):
        abort(400, description="Укажите значение скидки")
    if value <= 0:
        abort(400, description="Значение скидки должно быть больше нуля")
    if promo_type == "percent" and value > 100:
        abort(400, description="Скидка в процентах не может быть больше 100")

    promos = load_promos()
    if any(p.get("code") == code for p in promos):
        abort(400, description="Такой промокод уже существует")

    new_id = (max([p.get("id", 0) for p in promos], default=0) + 1)
    promo = {
        "id": new_id,
        "code": code,
        "type": promo_type,
        "value": value,
        "active": bool(data.get("active", True)),
        "max_uses": sanitize_positive_int(data.get("max_uses")),
        "used_count": 0,
        "min_total": sanitize_positive_int(data.get("min_total")),
        "created_at": datetime.now(timezone.utc).isoformat(),
    }
    promos.append(promo)
    save_promos(promos)
    return jsonify(promo), 201


@app.route("/api/admin/promos/<int:pid>", methods=["PUT"])
@locked
def admin_update_promo(pid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    promos = load_promos()
    for p in promos:
        if p.get("id") == pid:
            if "code" in data:
                code = (data.get("code") or "").strip().upper()
                if not code:
                    abort(400, description="Укажите код промокода")
                if any(o.get("code") == code and o.get("id") != pid for o in promos):
                    abort(400, description="Такой промокод уже существует")
                p["code"] = code
            if "type" in data:
                promo_type = (data.get("type") or "").strip().lower()
                if promo_type not in ALLOWED_PROMO_TYPES:
                    abort(400, description="Некорректный тип скидки")
                p["type"] = promo_type
            if "value" in data:
                try:
                    value = float(data.get("value"))
                except (TypeError, ValueError):
                    abort(400, description="Укажите значение скидки")
                if value <= 0:
                    abort(400, description="Значение скидки должно быть больше нуля")
                if p.get("type") == "percent" and value > 100:
                    abort(400, description="Скидка в процентах не может быть больше 100")
                p["value"] = value
            if "active" in data:
                p["active"] = bool(data.get("active"))
            if "max_uses" in data:
                p["max_uses"] = sanitize_positive_int(data.get("max_uses"))
            if "min_total" in data:
                p["min_total"] = sanitize_positive_int(data.get("min_total"))
            save_promos(promos)
            return jsonify(p)
    abort(404, description="Промокод не найден")


@app.route("/api/admin/promos/<int:pid>", methods=["DELETE"])
@locked
def admin_delete_promo(pid):
    require_admin()
    promos = load_promos()
    new_promos = [p for p in promos if p.get("id") != pid]
    if len(new_promos) == len(promos):
        abort(404, description="Промокод не найден")
    save_promos(new_promos)
    return jsonify({"ok": True})


# =====================================================================
#  АКЦИИ И ОБЪЯВЛЕНИЯ
#  Хранятся в таблице announcements. Срок публикации — «настенное» время магазина
#  (SHOP_TIMEZONE) в формате YYYY-MM-DDTHH:MM; покупателям отдаются только те
#  объявления, которые сейчас включены и попадают в свой срок.
# =====================================================================

ANN_TITLE_MAX = 120
ANN_TEXT_MAX = 2000
ANN_DT_FORMAT = "%Y-%m-%dT%H:%M"
_RU_MONTHS = ("января", "февраля", "марта", "апреля", "мая", "июня",
              "июля", "августа", "сентября", "октября", "ноября", "декабря")


def _shop_now():
    """Текущее время магазина без часового пояса (для сравнения со сроками объявлений)."""
    try:
        from zoneinfo import ZoneInfo
        tz = ZoneInfo(os.environ.get("SHOP_TIMEZONE") or "Asia/Krasnoyarsk")
    except Exception:
        tz = timezone(timedelta(hours=7))
    return datetime.now(tz).replace(tzinfo=None)


def sanitize_ann_datetime(raw, label):
    s = str(raw or "").strip().replace(" ", "T")
    if not s:
        return None
    for fmt in ("%Y-%m-%dT%H:%M", "%Y-%m-%dT%H:%M:%S", "%Y-%m-%d"):
        try:
            return datetime.strptime(s, fmt).strftime(ANN_DT_FORMAT)
        except ValueError:
            continue
    abort(400, description=f"Некорректная дата: {label}")


def sanitize_ann_link(raw):
    s = str(raw or "").strip()
    if not s:
        return ""
    if len(s) > 500:
        abort(400, description="Ссылка слишком длинная")
    if s.startswith("@"):
        if not re.fullmatch(r"@[A-Za-z0-9_]{3,64}", s):
            abort(400, description="Некорректный @username в ссылке")
        s = "https://t.me/" + s[1:]
    elif re.match(r"(?i)^(t\.me|telegram\.me)/", s):
        s = "https://" + s
    if not re.fullmatch(r"(?i)https?://[^\s]+", s):
        abort(400, description="Ссылка должна начинаться с https:// (или @username для Telegram)")
    return s


def sanitize_ann_image(raw):
    s = str(raw or "").strip()
    if not s:
        return ""
    if len(s) > 500 or not re.fullmatch(r"(?i)(/uploads/[A-Za-z0-9._-]+|https?://\S+)", s):
        abort(400, description="Некорректный адрес изображения")
    return s


def announcement_state(a, now=None):
    """disabled — выключено вручную; scheduled — ещё не началось; expired — срок вышел; active — показывается."""
    if not a.get("active", True):
        return "disabled"
    now_s = (now or _shop_now()).strftime(ANN_DT_FORMAT)
    start, end = a.get("starts_at"), a.get("ends_at")
    if start and now_s < start:
        return "scheduled"
    if end and now_s >= end:
        return "expired"
    return "active"


def _ann_ends_label(a):
    end = a.get("ends_at")
    if not end:
        return ""
    try:
        dt = datetime.strptime(end, ANN_DT_FORMAT)
    except ValueError:
        return ""
    label = f"до {dt.day} {_RU_MONTHS[dt.month - 1]}"
    if dt.year != _shop_now().year:
        label += f" {dt.year}"
    if (dt.hour, dt.minute) not in ((0, 0), (23, 59)):
        label += f", {dt:%H:%M}"
    return label


def _ann_sort_key(a):
    return (0 if a.get("pinned") else 1, -int(a.get("id", 0)))      # закреплённые сверху, затем новые


def public_announcement(a):
    return {"id": a["id"], "title": a.get("title") or "", "text": a.get("text") or "",
            "image": a.get("image") or "", "link": a.get("link") or "",
            "pinned": bool(a.get("pinned")), "ends_label": _ann_ends_label(a)}


def admin_announcement(a, now=None):
    out = dict(a)
    out["state"] = announcement_state(a, now)
    out["ends_label"] = _ann_ends_label(a)
    return out


def _ann_apply(a, data):
    """Проверяет и записывает в объявление только те поля, что пришли в data."""
    if "title" in data:
        title = " ".join(str(data.get("title") or "").split())
        if not title:
            abort(400, description="Укажите заголовок")
        if len(title) > ANN_TITLE_MAX:
            abort(400, description=f"Заголовок — не длиннее {ANN_TITLE_MAX} символов")
        a["title"] = title
    if "text" in data:
        text = str(data.get("text") or "").replace("\r\n", "\n").strip()
        if len(text) > ANN_TEXT_MAX:
            abort(400, description=f"Текст — не длиннее {ANN_TEXT_MAX} символов")
        a["text"] = text
    if "image" in data:
        a["image"] = sanitize_ann_image(data.get("image"))
    if "link" in data:
        a["link"] = sanitize_ann_link(data.get("link"))
    if "starts_at" in data:
        a["starts_at"] = sanitize_ann_datetime(data.get("starts_at"), "начало публикации")
    if "ends_at" in data:
        a["ends_at"] = sanitize_ann_datetime(data.get("ends_at"), "окончание публикации")
    if a.get("starts_at") and a.get("ends_at") and a["ends_at"] <= a["starts_at"]:
        abort(400, description="Окончание публикации должно быть позже начала")
    if "active" in data:
        a["active"] = bool(data.get("active"))
    if "pinned" in data:
        a["pinned"] = bool(data.get("pinned"))


@app.route("/api/announcements", methods=["GET"])
def public_announcements():
    """Объявления, которые покупатель видит сейчас: включены и в пределах срока публикации."""
    now = _shop_now()
    items = [a for a in load_announcements() if announcement_state(a, now) == "active"]
    items.sort(key=_ann_sort_key)
    resp = jsonify([public_announcement(a) for a in items])
    resp.headers["Cache-Control"] = "no-store"
    return resp


@app.route("/api/admin/announcements", methods=["GET"])
def admin_get_announcements():
    require_admin()
    now = _shop_now()
    items = load_announcements()
    items.sort(key=_ann_sort_key)
    return jsonify([admin_announcement(a, now) for a in items])


@app.route("/api/admin/announcements", methods=["POST"])
@locked
def admin_create_announcement():
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    if not str(data.get("title") or "").strip():
        abort(400, description="Укажите заголовок")
    items = load_announcements()
    now_iso = datetime.now(timezone.utc).isoformat()
    ann = {"id": max([x.get("id", 0) for x in items], default=0) + 1,
           "title": "", "text": "", "image": "", "link": "",
           "starts_at": None, "ends_at": None, "active": True, "pinned": False,
           "created_at": now_iso, "updated_at": now_iso}
    _ann_apply(ann, data)
    items.append(ann)
    save_announcements(items)
    return jsonify(admin_announcement(ann)), 201


@app.route("/api/admin/announcements/<int:aid>", methods=["PUT"])
@locked
def admin_update_announcement(aid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    items = load_announcements()
    for a in items:
        if a.get("id") == aid:
            old_image = a.get("image")
            _ann_apply(a, data)
            a["updated_at"] = datetime.now(timezone.utc).isoformat()
            save_announcements(items)
            if old_image and old_image != a.get("image"):
                purge_unused_images([old_image])          # заменённое фото больше не нужно
            return jsonify(admin_announcement(a))
    abort(404, description="Объявление не найдено")


@app.route("/api/admin/announcements/<int:aid>", methods=["DELETE"])
@locked
def admin_delete_announcement(aid):
    require_admin()
    items = load_announcements()
    removed = next((a for a in items if a.get("id") == aid), None)
    if removed is None:
        abort(404, description="Объявление не найдено")
    save_announcements([a for a in items if a.get("id") != aid])
    if removed.get("image"):
        purge_unused_images([removed["image"]])
    return jsonify({"ok": True})


@app.route("/api/admin/orders", methods=["GET"])
def admin_get_orders():
    require_admin()
    orders = load_orders()
    orders.sort(key=lambda o: o.get("id", 0), reverse=True)
    cost_by_id = {p.get("id"): sanitize_cost_price(p.get("cost_price")) for p in load_products()}
    return jsonify([admin_order(o, cost_by_id) for o in orders])


# --- Топ товаров по периодам --------------------------------------------

try:
    from zoneinfo import ZoneInfo
    SHOP_TZ = ZoneInfo(os.environ.get("SHOP_TIMEZONE") or "Asia/Krasnoyarsk")   # границы «сегодня/месяца»
except Exception:
    SHOP_TZ = timezone.utc

TOP_LIMIT = 10


def _order_dt(o):
    try:
        dt = datetime.fromisoformat(str(o.get("created_at")))
    except (TypeError, ValueError):
        return None
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(SHOP_TZ)


def _top_products(orders, cost_by_id, names_by_id):
    """Топ товаров по продажам для списка заказов: штуки, выручка, прибыль."""
    stats = {}
    for raw in orders:
        o = admin_order(raw, cost_by_id)
        for i in o.get("items") or []:
            if not isinstance(i, dict):
                continue
            try:
                pid = int(i.get("id"))
            except (TypeError, ValueError):
                pid = None
            try:
                qty = int(i.get("qty") or 1)
                price = float(i.get("price") or 0)
            except (TypeError, ValueError):
                continue
            st = stats.setdefault(pid if pid is not None else ("name", i.get("name")), {
                "product_id": pid, "name": names_by_id.get(pid) or i.get("name") or "—",
                "units": 0, "revenue": 0.0, "profit": 0.0, "profit_complete": True})
            st["units"] += qty
            st["revenue"] += price * qty
            if i.get("profit") is None:
                st["profit_complete"] = False
            else:
                st["profit"] += i["profit"]
    top = sorted(stats.values(), key=lambda s: (-s["units"], -s["revenue"], str(s["name"])))[:TOP_LIMIT]
    for n, st in enumerate(top, 1):
        st["rank"] = n
        st["revenue"] = _num(round(st["revenue"], 2))
        st["profit"] = _num(round(st["profit"], 2))
    return top


@app.route("/api/admin/top-products", methods=["GET"])
def admin_top_products():
    """Топ товаров за сегодня / 7 дней / текущий месяц / всё время (только администратор).
    Учитываются только подтверждённые заказы (принят, выполнен); отменённые и необработанные — нет."""
    require_admin()
    products = load_products()
    cost_by_id = {p.get("id"): sanitize_cost_price(p.get("cost_price")) for p in products}
    names_by_id = {p.get("id"): p.get("name") for p in products}

    now = datetime.now(SHOP_TZ)
    today = now.replace(hour=0, minute=0, second=0, microsecond=0)
    starts = {
        "today": today,
        "week": today - timedelta(days=6),          # сегодня и 6 предыдущих дней
        "month": today.replace(day=1),
        "all": None,
    }
    confirmed = []
    for o in load_orders():
        if o.get("status") in ACCEPTED_STATUSES:
            confirmed.append((o, _order_dt(o)))

    result = {}
    for key, start in starts.items():
        chosen = [o for o, dt in confirmed if start is None or (dt is not None and dt >= start)]
        result[key] = {"orders": len(chosen), "products": _top_products(chosen, cost_by_id, names_by_id)}
    return jsonify(result)


# --- Топ покупателей недели -----------------------------------------------
# Рейтинг за текущую календарную неделю (с понедельника 00:00 по времени магазина, SHOP_TIMEZONE).
# В зачёт идут подтверждённые заказы (accepted / courier / done): онлайн-оплаты в магазине нет, «оплаченный»
# заказ = принятый менеджером. Сумма — поле total (к оплате деньгами: после промокода и баллов, с доставкой).
# Заказы лежат JSON-документами в orders.data, поэтому выборка идёт по JSON-полям; один запрос отдаёт и топ-N,
# и точное место текущего пользователя, даже если он за пределами топа (оконная функция ROW_NUMBER).

WEEKLY_TOP_LIMIT = 10

_DEFAULT_WEEKLY_BONUSES = [
    {"place": "1 место", "bonus": "+300 баллов"},
    {"place": "2 место", "bonus": "+200 баллов"},
    {"place": "3 место", "bonus": "+100 баллов"},
    {"place": "4–10 места", "bonus": "+30 баллов"},
]


def _weekly_bonuses():
    """Описание бонусов лидеров. Можно переопределить переменной WEEKLY_TOP_BONUSES (JSON-список
    [{"place": "1 место", "bonus": "..."}]). Это только текст для витрины: баллы автоматически не начисляются."""
    raw = os.environ.get("WEEKLY_TOP_BONUSES")
    if raw:
        try:
            items = json.loads(raw)
            out = [{"place": str(i["place"])[:40], "bonus": str(i["bonus"])[:120]}
                   for i in items if isinstance(i, dict) and i.get("place") and i.get("bonus")]
            if out:
                return out[:6]
        except (ValueError, TypeError, KeyError):
            log.warning("WEEKLY_TOP_BONUSES: некорректный JSON, использую значения по умолчанию")
    return _DEFAULT_WEEKLY_BONUSES


def _week_bounds(now=None):
    """(начало, конец) текущей недели: понедельник 00:00 → следующий понедельник 00:00, по времени магазина."""
    now = (now or datetime.now(SHOP_TZ)).astimezone(SHOP_TZ)
    monday = now.date() - timedelta(days=now.weekday())
    start = datetime(monday.year, monday.month, monday.day, tzinfo=SHOP_TZ)
    nxt = monday + timedelta(days=7)
    end = datetime(nxt.year, nxt.month, nxt.day, tzinfo=SHOP_TZ)
    return start, end


def _mask_name(name):
    """«Иван» → «И•••»: в общем списке показываем только первую букву."""
    name = " ".join(str(name or "").split())
    return (name[0].upper() + "•••") if name else "Покупатель"


def _weekly_top_sql():
    """SQL рейтинга. Дата в документе — ISO-строка в UTC, поэтому границы недели сравниваются как строки
    (корректно для одного формата) — это позволяет использовать индекс по data->>'created_at'
    (см. 002_weekly_top_index.sql). SQLite (локальная разработка) — через json_extract."""
    if engine.dialect.name == "postgresql":
        status, created = "data->>'status'", "data->>'created_at'"
        tg_raw = "data->>'customer_chat_id'"
        tg, total = f"CAST({tg_raw} AS BIGINT)", "CAST(data->>'total' AS NUMERIC)"
    else:
        status, created = "json_extract(data, '$.status')", "json_extract(data, '$.created_at')"
        tg_raw = "json_extract(data, '$.customer_chat_id')"
        tg, total = f"CAST({tg_raw} AS INTEGER)", "CAST(json_extract(data, '$.total') AS REAL)"
    statuses = ", ".join("'%s'" % s for s in sorted(ACCEPTED_STATUSES))      # константы кода, не ввод пользователя
    return f"""
        WITH w AS (                                   -- 1) сумма и число заказов на покупателя за неделю
            SELECT {tg} AS tg, SUM({total}) AS spent, COUNT(*) AS orders_count, MIN({created}) AS first_at
            FROM orders
            WHERE {status} IN ({statuses})
              AND {created} >= :week_start AND {created} < :week_end
              AND {tg_raw} IS NOT NULL
            GROUP BY 1
        ), r AS (                                     -- 2) места: больше сумма — выше; при равенстве раньше набравший
            SELECT w.tg, w.spent, w.orders_count,
                   ROW_NUMBER() OVER (ORDER BY w.spent DESC, w.first_at ASC, w.tg ASC) AS place
            FROM w
            LEFT JOIN banned_users b ON b.telegram_id = w.tg
            WHERE b.telegram_id IS NULL AND w.spent > 0
        )
        SELECT r.place, r.tg, r.spent, r.orders_count, u.first_name   -- 3) топ-N + строка текущего пользователя
        FROM r
        LEFT JOIN users u ON u.telegram_id = r.tg
        WHERE r.place <= :lim OR r.tg = :me
        ORDER BY r.place
    """


@app.route("/api/leaderboard/weekly", methods=["GET"])
def weekly_leaderboard():
    """Топ-10 покупателей текущей недели. Имена в списке замаскированы. Если открыто из Telegram (подпись initData
    верна) — в ответе есть `me` с точным местом и суммой текущего пользователя, даже вне топ-10."""
    tg_user = verify_telegram_init_data(request.headers.get("X-Telegram-Init-Data", ""))
    me_id = tg_user["id"] if tg_user else None
    start, end = _week_bounds()
    params = {
        "week_start": start.astimezone(timezone.utc).isoformat(),
        "week_end": end.astimezone(timezone.utc).isoformat(),
        "lim": WEEKLY_TOP_LIMIT,
        "me": me_id,
    }
    try:
        with DocSession() as db:
            rows = db.execute(text_sql(_weekly_top_sql()), params).all()
    except Exception:
        log.exception("Не удалось построить топ недели")
        return jsonify({"error": "Не удалось загрузить рейтинг, попробуйте позже"}), 500

    top, me = [], None
    for place, tg, spent, cnt, first_name in rows:
        item = {"place": int(place), "name": _mask_name(first_name), "spent": _num(round(float(spent), 2)),
                "orders": int(cnt), "is_me": me_id is not None and int(tg) == me_id}
        if int(place) <= WEEKLY_TOP_LIMIT:
            top.append(item)
        if item["is_me"]:
            me = {"place": item["place"], "spent": item["spent"], "orders": item["orders"],
                  "in_top": item["place"] <= WEEKLY_TOP_LIMIT}
    if me_id is not None and me is None:       # на этой неделе покупок ещё нет
        me = {"place": None, "spent": 0, "orders": 0, "in_top": False}

    resp = jsonify({
        "week_start": start.isoformat(),
        "week_end": end.isoformat(),
        "ends_in": max(0, int((end - datetime.now(SHOP_TZ)).total_seconds())),
        "limit": WEEKLY_TOP_LIMIT,
        "top": top,
        "me": me,
        "bonuses": _weekly_bonuses(),
    })
    resp.headers["Cache-Control"] = "no-store"
    return resp


# --- Районы доставки (админка) -------------------------------------------

def _district_name(raw):
    return " ".join(str(raw or "").split())[:64]


def _district_out(x):
    d = dict(x)
    d["payment"] = district_payment(x)
    return d


def _district_dup(items, name, skip_id=None):
    return any(x.get("id") != skip_id and str(x.get("name", "")).casefold() == name.casefold() for x in items)


@app.route("/api/admin/districts", methods=["GET"])
def admin_get_districts():
    require_admin()
    return jsonify([_district_out(x) for x in load_districts()])


@app.route("/api/admin/districts", methods=["POST"])
@locked
def admin_create_district():
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    name = _district_name(data.get("name"))
    if not name:
        abort(400, description="Укажите название района")
    fee = sanitize_fee(data.get("fee"))
    if fee is None:
        abort(400, description="Укажите цену доставки (число от 0)")
    items = load_districts()
    if _district_dup(items, name):
        abort(400, description="Район с таким названием уже есть")
    payment = data.get("payment", "both")
    if payment not in PAYMENT_MODES:
        abort(400, description="Некорректный способ оплаты")
    district = {"id": max([x.get("id", 0) for x in items], default=0) + 1,
                "name": name, "fee": fee, "active": bool(data.get("active", True)), "payment": payment}
    items.append(district)
    save_districts(items)
    return jsonify(_district_out(district)), 201


@app.route("/api/admin/districts/<int:did>", methods=["PUT"])
@locked
def admin_update_district(did):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    items = load_districts()
    for x in items:
        if x.get("id") == did:
            if "name" in data:
                name = _district_name(data.get("name"))
                if not name:
                    abort(400, description="Укажите название района")
                if _district_dup(items, name, skip_id=did):
                    abort(400, description="Район с таким названием уже есть")
                x["name"] = name
            if "fee" in data:
                fee = sanitize_fee(data.get("fee"))
                if fee is None:
                    abort(400, description="Укажите цену доставки (число от 0)")
                x["fee"] = fee
            if "active" in data:
                x["active"] = bool(data.get("active"))
            if "payment" in data:
                if data.get("payment") not in PAYMENT_MODES:
                    abort(400, description="Некорректный способ оплаты")
                x["payment"] = data.get("payment")
            save_districts(items)
            return jsonify(_district_out(x))
    abort(404, description="Район не найден")


@app.route("/api/admin/districts/<int:did>", methods=["DELETE"])
@locked
def admin_delete_district(did):
    require_admin()
    items = load_districts()
    new_items = [x for x in items if x.get("id") != did]
    if len(new_items) == len(items):
        abort(404, description="Район не найден")
    save_districts(new_items)      # в старых заказах район и цена остаются как были
    return jsonify({"ok": True})


@app.route("/api/admin/sales", methods=["GET"])
def admin_sales():
    """Статистика продаж товаров (только администратор). Отменённые и отклонённые заказы не учитываются.
    Выручка = сумма (цена × количество) по позициям; прибыль = выручка − закупка (по позициям, где закупка задана)."""
    require_admin()
    products_by_id = {p.get("id"): p for p in load_products()}
    cost_by_id = {pid: sanitize_cost_price(p.get("cost_price")) for pid, p in products_by_id.items()}
    stats = {}
    orders_count = units = 0
    revenue = profit = 0.0
    profit_complete = True
    for raw in load_orders():
        if raw.get("status") in CANCEL_STATUSES:
            continue
        o = admin_order(raw, cost_by_id)
        orders_count += 1
        for i in o.get("items") or []:
            if not isinstance(i, dict):
                continue
            try:
                pid = int(i.get("id"))
            except (TypeError, ValueError):
                pid = None
            try:
                qty = int(i.get("qty") or 1)
                price = float(i.get("price") or 0)
            except (TypeError, ValueError):
                continue
            key = pid if pid is not None else ("name", i.get("name"))
            st = stats.setdefault(key, {
                "product_id": pid,
                "name": (products_by_id.get(pid) or {}).get("name") or i.get("name") or "—",
                "category": (products_by_id.get(pid) or {}).get("category") or "",
                "units": 0, "orders": set(), "revenue": 0.0, "profit": 0.0, "profit_complete": True,
            })
            st["units"] += qty
            st["orders"].add(o.get("id"))
            st["revenue"] += price * qty
            units += qty
            revenue += price * qty
            if i.get("profit") is None:
                st["profit_complete"] = False
                profit_complete = False
            else:
                st["profit"] += i["profit"]
                profit += i["profit"]
    ranking = sorted(stats.values(), key=lambda s: (-s["units"], -s["revenue"], str(s["name"])))
    for n, st in enumerate(ranking, 1):
        st["rank"] = n
        st["orders"] = len(st["orders"])
        st["revenue"] = _num(round(st["revenue"], 2))
        st["profit"] = _num(round(st["profit"], 2))
    return jsonify({
        "orders": orders_count,
        "units": units,
        "revenue": _num(round(revenue, 2)),
        "profit": _num(round(profit, 2)),
        "profit_complete": profit_complete,     # False — у части проданных товаров не задана закупочная цена
        "products": ranking,
    })


@app.route("/api/admin/orders/<int:oid>/status", methods=["PUT"])
@locked
def admin_update_order_status(oid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    status = (data.get("status") or "").strip()
    if status not in ALL_STATUSES:
        abort(400, description="Некорректный статус")
    orders = load_orders()
    for o in orders:
        if o.get("id") == oid:
            err, changed = set_order_status(o, status, "admin")   # склад и баллы следуют за статусом
            if err:
                abort(400, description=err)
            if changed:
                save_orders(orders)
                notify_customer_status(o)          # клиенту — уведомление с новым статусом
            return jsonify(admin_order(o))
    abort(404, description="Заказ не найден")


@app.route("/api/admin/orders/<int:oid>/message", methods=["POST"])
@locked
def admin_message_customer(oid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    text = (data.get("text") or "").strip()
    if not text:
        abort(400, description="Введите текст сообщения")

    orders = load_orders()
    order = next((o for o in orders if o.get("id") == oid), None)
    if not order:
        abort(404, description="Заказ не найден")

    chat_id = order.get("customer_chat_id")
    if not chat_id:
        abort(400, description="У этого заказа нет чата с покупателем в Telegram")

    try:
        bot.send_message(
            chat_id,
            f"💬 Сообщение от RED LINE SHOP по заказу RL-{oid}:\n\n{text}"
        )
    except Exception as e:
        abort(400, description=f"Не удалось отправить сообщение: {e}")

    order.setdefault("messages", []).append({
        "text": text,
        "at": datetime.now(timezone.utc).isoformat(),
    })
    if order.get("status") == "new":
        order["status"] = "contacted"
        _hist = order.setdefault("status_history", [])
        if not _hist and order.get("created_at"):
            _hist.append({"status": "new", "at": order["created_at"], "by": "customer"})
        order["status_changed_at"] = _now_iso()
        _hist.append({"status": "contacted", "at": order["status_changed_at"], "by": "admin"})
    save_orders(orders)
    return jsonify(admin_order(order))


# --- Управление баллами покупателей (админка) -----------------------------

def _loyalty_customers():
    """Покупатели с балансом + данные из их заказов (имя, @username, резерв баллов)."""
    with DocSession() as db:
        rows = [(u.telegram_id, int(u.points_balance or 0), float(u.total_spent or 0), u.created_at)
                for u in db.query(LoyaltyUser).all()]
    info = {}
    for o in sorted(load_orders(), key=lambda x: x.get("id", 0)):
        tg = o.get("customer_chat_id")
        if not tg:
            continue
        d = info.setdefault(tg, {"orders": 0, "reserved": 0, "name": "", "username": "", "phone": "", "last_order": None})
        d["orders"] += 1
        d["name"] = o.get("name") or d["name"]
        d["username"] = o.get("customer_username") or d["username"]
        d["phone"] = o.get("phone") or d["phone"]
        d["last_order"] = o.get("created_at") or d["last_order"]
        if o.get("status") in PENDING_STATUSES and o.get("loyalty_applied"):
            d["reserved"] += int(o.get("points_spent") or 0)
    out = []
    for tg, bal, spent, created in rows:
        d = info.get(tg, {})
        if not bal and not d:        # открыл магазин, но баллов и заказов нет — не показываем
            continue
        out.append({
            "telegram_id": tg, "points_balance": bal, "total_spent": round(spent, 2),
            "name": d.get("name", ""), "username": d.get("username", ""), "phone": d.get("phone", ""),
            "orders": d.get("orders", 0), "reserved": d.get("reserved", 0),
            "last_order": d.get("last_order"),
        })
    out.sort(key=lambda c: (-c["points_balance"], -c["orders"]))
    return out


@app.route("/api/admin/loyalty", methods=["GET"])
def admin_get_loyalty():
    require_admin()
    customers = _loyalty_customers()
    return jsonify({
        "customers": customers,
        "point_value": POINT_VALUE,
        "total_points": sum(c["points_balance"] for c in customers),
        "with_points": sum(1 for c in customers if c["points_balance"] > 0),
    })


@app.route("/api/admin/loyalty/<int:tg_id>/history", methods=["GET"])
def admin_loyalty_history(tg_id):
    require_admin()
    with DocSession() as db:
        rows = (db.query(LoyaltyLog).filter(LoyaltyLog.telegram_id == tg_id)
                .order_by(LoyaltyLog.id.desc()).limit(60).all())
        return jsonify([{
            "id": r.id, "delta": r.delta, "balance_after": r.balance_after, "kind": r.kind,
            "note": r.note or "", "at": r.created_at.isoformat() if r.created_at else None,
        } for r in rows])


@app.route("/api/admin/loyalty/<int:tg_id>/adjust", methods=["POST"])
def admin_loyalty_adjust(tg_id):
    """Начислить / списать / установить / обнулить баллы покупателя."""
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    action = (data.get("action") or "").strip()
    if action not in ("add", "subtract", "set", "reset"):
        abort(400, description="Некорректное действие")
    note = (data.get("note") or "").strip()[:200]

    amount = 0
    if action != "reset":
        try:
            amount = int(float(data.get("amount")))
        except (TypeError, ValueError):
            abort(400, description="Укажите количество баллов целым числом")
        if amount < 0 or (amount == 0 and action != "set"):
            abort(400, description="Количество баллов должно быть больше нуля")
        if amount > MAX_ADMIN_POINTS:
            abort(400, description="Слишком большое значение")

    try:
        old, new = loyalty_admin_adjust(tg_id, action, amount, note or "Корректировка администратором")
    except Exception:
        log.exception("Не удалось изменить баланс баллов")
        return jsonify({"error": "Не удалось изменить баланс, попробуйте ещё раз"}), 500

    delta = new - old
    notified = False
    if delta and data.get("notify"):
        if delta > 0:
            text = f"🎁 Вам начислено {delta} б. Баланс: {new} б."
        else:
            text = f"ℹ️ С вашего баланса списано {-delta} б. Баланс: {new} б."
        if note:
            text += f"\nПричина: {note}"
        try:
            bot.send_message(tg_id, text)
            notified = True
        except Exception as e:
            log.warning("Не удалось уведомить покупателя %s: %s", tg_id, e)

    return jsonify({"ok": True, "telegram_id": tg_id, "old_balance": old, "points_balance": new,
                    "delta": delta, "notified": notified})


@app.route("/api/admin/questions", methods=["GET"])
def admin_get_questions():
    require_admin()
    questions = load_questions()
    questions.sort(key=lambda q: q.get("id", 0), reverse=True)
    return jsonify(questions)


@app.route("/api/admin/questions/<int:qid>/message", methods=["POST"])
@locked
def admin_message_question(qid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    text = (data.get("text") or "").strip()
    if not text:
        abort(400, description="Введите текст ответа")

    questions = load_questions()
    q = next((x for x in questions if x.get("id") == qid), None)
    if not q:
        abort(404, description="Вопрос не найден")

    chat_id = q.get("customer_chat_id")
    if not chat_id:
        abort(400, description="У этого вопроса нет чата с покупателем в Telegram")

    try:
        bot.send_message(
            chat_id,
            f"💬 Ответ от RED LINE SHOP по товару «{q.get('product_name','')}»:\n\n{text}"
        )
    except Exception as e:
        abort(400, description=f"Не удалось отправить ответ: {e}")

    q.setdefault("messages", []).append({
        "text": text,
        "at": datetime.now(timezone.utc).isoformat(),
    })
    q["status"] = "answered"
    save_questions(questions)
    return jsonify(q)


# =====================================================================
#  КОЛЕСО УДАЧИ
# =====================================================================
# Попытка начисляется за каждый подтверждённый заказ (статус accepted / courier / done — онлайн-оплаты в магазине
# нет, «оплаченный» = принятый менеджером) на сумму total >= SPIN_MIN_ORDER. Повторное начисление за один заказ
# исключает уникальный индекс spin_grants.order_id. Число попыток — loyalty_users.spin_count.
# Выигрыш выбирается только здесь, на сервере; попытка списывается условным UPDATE (spin_count > 0) в той же
# транзакции, что и запись выигрыша: либо всё, либо ничего.

SPIN_MIN_KEY = "spin_min_order"
SPIN_DAYS_KEY = "spin_coupon_days"
SPIN_ON_KEY = "spin_enabled"
SPIN_MIN_MAX = 1_000_000
SPIN_DAYS_MAX = 3650
SPIN_RELEASE_GRACE_DAYS = 7           # вернувшийся (из отклонённого заказа) купон живёт не меньше стольких дней


def _env_int(name, default):
    try:
        return int(float(os.environ.get(name, default)))
    except (TypeError, ValueError):
        return default


SPIN_MIN_DEFAULT = max(0, _env_int("SPIN_MIN_ORDER", 1000))        # заказ от 1 000 ₽
SPIN_DAYS_DEFAULT = max(0, _env_int("SPIN_COUPON_DAYS", 30))       # срок жизни купона, дней (0 — бессрочно)

_CODE_ALPHABET = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"                # без похожих символов (0/O, 1/I)


class SpinError(Exception):
    def __init__(self, message, status=400, code="error"):
        super().__init__(message)
        self.message, self.status, self.code = message, status, code


def _utcnow():
    return datetime.now(timezone.utc)


def _as_utc(dt):
    if dt is not None and dt.tzinfo is None:          # SQLite отдаёт время без пояса
        dt = dt.replace(tzinfo=timezone.utc)
    return dt


def spin_settings():
    """Настройки колеса из таблицы meta (меняются в админке и действуют сразу), иначе значения по умолчанию."""
    out = {"enabled": True, "min_order": SPIN_MIN_DEFAULT, "coupon_days": SPIN_DAYS_DEFAULT}
    try:
        with DocSession() as db:
            rows = {r.key: r.value for r in db.query(Meta).filter(
                Meta.key.in_([SPIN_MIN_KEY, SPIN_DAYS_KEY, SPIN_ON_KEY])).all()}
        if SPIN_ON_KEY in rows:
            out["enabled"] = str(rows[SPIN_ON_KEY]).strip() != "0"
        if str(rows.get(SPIN_MIN_KEY) or "").strip() != "":
            out["min_order"] = max(0, min(int(float(rows[SPIN_MIN_KEY])), SPIN_MIN_MAX))
        if str(rows.get(SPIN_DAYS_KEY) or "").strip() != "":
            out["coupon_days"] = max(0, min(int(float(rows[SPIN_DAYS_KEY])), SPIN_DAYS_MAX))
    except Exception:
        log.exception("Не удалось прочитать настройки колеса")
    return out


def _set_meta(db, key, value):
    row = db.get(Meta, key)
    if row is None:
        db.add(Meta(key=key, value=str(value)))
    else:
        row.value = str(value)


# --- Попытки -------------------------------------------------------------

def _spin_add(db, tg_id, delta):
    """Меняет spin_count на delta (не ниже нуля). Строка покупателя блокируется (FOR UPDATE)."""
    user = _get_or_create_loyalty(db, tg_id, lock=True)
    user.spin_count = max(0, int(user.spin_count or 0) + int(delta))
    return user.spin_count


def spin_count_of(tg_id):
    with DocSession() as db:
        return int(db.query(LoyaltyUser.spin_count).filter(LoyaltyUser.telegram_id == tg_id).scalar() or 0)


def spin_grant_for_order(o):
    """Начисляет 1 попытку за подтверждённый заказ от SPIN_MIN_ORDER ₽. Возвращает True, только если попытка
    начислена сейчас. Повторные вызовы (смена статуса accepted → courier → done, повторное «Принять»,
    параллельные запросы) ничего не добавляют: за заказ отвечает уникальный order_id в spin_grants."""
    tg, oid = o.get("customer_chat_id"), o.get("id")
    if not tg or oid is None:
        return False
    cfg = spin_settings()
    if not cfg["enabled"]:
        return False
    try:
        total = float(o.get("total") or 0)
    except (TypeError, ValueError):
        total = 0.0
    if total < cfg["min_order"] or total <= 0:
        return False
    with DocSession() as db:
        try:
            _get_or_create_loyalty(db, tg, lock=True)      # строка покупателя создаётся/блокируется первой
            grant = db.query(SpinGrant).filter(SpinGrant.order_id == oid).with_for_update().first()
            if grant is None:
                db.add(SpinGrant(order_id=oid, telegram_id=tg, revoked=False))
                db.flush()                                  # параллельный дубль упадёт на уникальном индексе
            elif grant.revoked:                             # заказ отменяли и вернули: попытка возвращается
                grant.revoked = False
            else:
                return False
            _spin_add(db, tg, +1)
            db.commit()
            return True
        except IntegrityError:
            db.rollback()
            return False
        except Exception:
            db.rollback()
            raise


def spin_revoke_for_order(o):
    """Снимает попытку, начисленную за заказ, если его отклонили/отменили (как и кешбэк). True — снята."""
    tg, oid = o.get("customer_chat_id"), o.get("id")
    if not tg or oid is None:
        return False
    with DocSession() as db:
        try:
            _get_or_create_loyalty(db, tg, lock=True)
            grant = db.query(SpinGrant).filter(SpinGrant.order_id == oid).with_for_update().first()
            if grant is None or grant.revoked:
                return False
            grant.revoked = True
            _spin_add(db, tg, -1)
            db.commit()
            return True
        except Exception:
            db.rollback()
            raise


def notify_spin_granted(tg_id, order_id):
    """Сообщение в Telegram: за заказ начислена попытка (кнопка открывает колесо)."""
    try:
        markup = None
        if BASE_URL:
            markup = types.InlineKeyboardMarkup()
            markup.add(types.InlineKeyboardButton(text="🎡 Крутить колесо",
                                                  web_app=types.WebAppInfo(url=BASE_URL + "/?open=wheel")))
        bot.send_message(tg_id, f"🎡 За заказ RL-{order_id} вам начислена попытка колеса удачи!\n"
                                f"Скидки, бесплатная доставка и подарки ждут вас.", reply_markup=markup)
    except Exception as e:
        log.warning("Не удалось уведомить о попытке колеса: %s", e)


# --- Купоны --------------------------------------------------------------

def _coupon_expired(c, now=None):
    exp = _as_utc(c.expires_at)
    return exp is not None and exp <= (now or _utcnow())


def coupon_public(c):
    return {"id": c.id, "code": c.code, "kind": c.kind, "value": int(c.value or 0), "title": c.title,
            "gift_text": c.gift_text, "expires_at": _iso(c.expires_at)}


def active_coupons(db, tg_id):
    now = _utcnow()
    return (db.query(SpinCoupon)
            .filter(SpinCoupon.telegram_id == tg_id, SpinCoupon.status == "active",
                    or_(SpinCoupon.expires_at.is_(None), SpinCoupon.expires_at > now))
            .order_by(SpinCoupon.id.desc()).all())


def coupon_lookup(coupon_id, tg_id):
    """(купон, None) либо (None, текст ошибки). Купон должен принадлежать tg_id, быть активным и не просроченным."""
    with DocSession() as db:
        c = db.get(SpinCoupon, coupon_id)
        if c is None or c.telegram_id != tg_id:
            return None, "Купон не найден"
        if c.status != "active":
            return None, "Купон уже использован"
        if _coupon_expired(c):
            return None, "Срок действия купона истёк"
        return coupon_public(c), None


def coupon_reserve(coupon_id, tg_id, order_id, check_expiry=True):
    """Атомарно помечает купон использованным под заказ. False — купон уже занят/просрочен/чужой."""
    now = _utcnow()
    conds = [SpinCoupon.id == coupon_id, SpinCoupon.telegram_id == tg_id, SpinCoupon.status == "active"]
    if check_expiry:
        conds.append(or_(SpinCoupon.expires_at.is_(None), SpinCoupon.expires_at > now))
    with DocSession() as db:
        try:
            res = db.execute(update(SpinCoupon).where(*conds)
                             .values(status="used", used_at=now, order_id=order_id))
            db.commit()
            return res.rowcount == 1
        except Exception:
            db.rollback()
            raise


def coupon_release(coupon_id):
    """Возвращает купон покупателю (заказ отклонён/отменён). Срок продлевается минимум на неделю."""
    with DocSession() as db:
        try:
            c = db.get(SpinCoupon, coupon_id)
            if c is not None and c.status == "used":
                c.status, c.used_at, c.order_id = "active", None, None
                exp = _as_utc(c.expires_at)
                floor = _utcnow() + timedelta(days=SPIN_RELEASE_GRACE_DAYS)
                if exp is not None and exp < floor:
                    c.expires_at = floor
            db.commit()
        except Exception:
            db.rollback()
            raise


def _new_coupon_code():
    return "WH-" + "".join(secrets.choice(_CODE_ALPHABET) for _ in range(8))


# --- Прокрутка -----------------------------------------------------------

def _pick_prize(prizes):
    """Взвешенный случайный выбор (криптостойкий генератор ОС). prizes — только активные с weight > 0."""
    total = sum(int(p.weight) for p in prizes)
    roll = random.SystemRandom().randrange(total)
    acc = 0
    for p in prizes:
        acc += int(p.weight)
        if roll < acc:
            return p
    return prizes[-1]


def do_spin(tg_id):
    """Одна прокрутка. Попытка списывается условным UPDATE (spin_count > 0) — проверка и списание в одной
    атомарной операции, поэтому две параллельные прокрутки на последнюю попытку не пройдут обе. Выигрыш, купон
    и запись в журнал пишутся в той же транзакции: при любой ошибке откатывается и списание попытки."""
    cfg = spin_settings()
    if not cfg["enabled"]:
        raise SpinError("Колесо удачи временно отключено", 403, "disabled")
    with DocSession() as db:
        try:
            prizes = (db.query(SpinPrize).filter(SpinPrize.active.is_(True), SpinPrize.weight > 0)
                      .order_by(SpinPrize.sort, SpinPrize.id).all())
            if not prizes:
                raise SpinError("Призы пока не настроены — попробуйте позже", 503, "no_prizes")
            res = db.execute(update(LoyaltyUser)
                             .where(LoyaltyUser.telegram_id == tg_id, LoyaltyUser.spin_count > 0)
                             .values(spin_count=LoyaltyUser.spin_count - 1))
            if res.rowcount != 1:
                raise SpinError("У вас нет попыток. Попытка начисляется за заказ от "
                                f"{fmt_price(cfg['min_order'])}.", 409, "no_spins")
            prize = _pick_prize(prizes)
            coupon = None
            if prize.kind in ("percent", "free_delivery", "gift"):
                expires = _utcnow() + timedelta(days=cfg["coupon_days"]) if cfg["coupon_days"] > 0 else None
                coupon = SpinCoupon(telegram_id=tg_id, prize_id=prize.id, kind=prize.kind,
                                    value=int(prize.value or 0), title=prize.title,
                                    gift_text=prize.gift_text if prize.kind == "gift" else None,
                                    code=_new_coupon_code(), status="active", expires_at=expires)
                db.add(coupon)
                db.flush()
            elif prize.kind == "retry" and prize.refund_spin:
                db.execute(update(LoyaltyUser).where(LoyaltyUser.telegram_id == tg_id)
                           .values(spin_count=LoyaltyUser.spin_count + 1))
            db.add(SpinHistory(telegram_id=tg_id, prize_id=prize.id, title=prize.title, kind=prize.kind,
                               coupon_id=coupon.id if coupon is not None else None))
            left = int(db.query(LoyaltyUser.spin_count).filter(LoyaltyUser.telegram_id == tg_id).scalar() or 0)
            db.commit()
            return {
                "prize": {"id": prize.id, "title": prize.title, "kind": prize.kind, "value": int(prize.value or 0),
                          "gift_text": prize.gift_text if prize.kind == "gift" else None,
                          "refunded": bool(prize.kind == "retry" and prize.refund_spin)},
                "coupon": coupon_public(coupon) if coupon is not None else None,
                "spin_count": left,
            }
        except Exception:
            db.rollback()
            raise


def _prize_public(p):
    return {"id": p.id, "title": p.title, "kind": p.kind, "value": int(p.value or 0),
            "gift_text": p.gift_text if p.kind == "gift" else None}


@app.route("/api/wheel", methods=["GET"])
def wheel_state():
    """Состояние колеса: секторы (только выигрышные призы, без шансов), попытки и активные купоны покупателя.
    Покупатель определяется по подписанному initData; вне Telegram попыток и купонов нет."""
    user = verify_telegram_init_data(request.headers.get("X-Telegram-Init-Data", ""))
    cfg = spin_settings()
    try:
        with DocSession() as db:
            prizes = (db.query(SpinPrize).filter(SpinPrize.active.is_(True), SpinPrize.weight > 0)
                      .order_by(SpinPrize.sort, SpinPrize.id).all())
            spins, coupons = 0, []
            if user:
                spins = int(db.query(LoyaltyUser.spin_count).filter(LoyaltyUser.telegram_id == user["id"]).scalar() or 0)
                coupons = [coupon_public(c) for c in active_coupons(db, user["id"])]
            out = {"enabled": cfg["enabled"], "min_order": cfg["min_order"], "coupon_days": cfg["coupon_days"],
                   "spin_count": spins, "authorized": bool(user),
                   "prizes": [_prize_public(p) for p in prizes], "coupons": coupons}
    except Exception:
        log.exception("Не удалось загрузить колесо")
        return jsonify({"error": "Не удалось загрузить колесо, попробуйте позже"}), 500
    resp = jsonify(out)
    resp.headers["Cache-Control"] = "no-store"
    return resp


@app.route("/api/wheel/spin", methods=["POST"])
def wheel_spin():
    """Крутит колесо. Всё решает сервер: клиент получает уже готовый результат и только рисует анимацию."""
    user = require_tg_user()
    try:
        result = do_spin(user["id"])
    except SpinError as e:
        return jsonify({"error": e.message, "code": e.code}), e.status
    except Exception:
        log.exception("Колесо: ошибка прокрутки")
        return jsonify({"error": "Не удалось прокрутить колесо, попытка не потрачена. Попробуйте ещё раз."}), 500
    resp = jsonify(result)
    resp.headers["Cache-Control"] = "no-store"
    return resp


# --- Админка: призы, настройки, журнал ----------------------------------

def _prize_admin(p, total_weight, wins):
    chance = round(p.weight * 100.0 / total_weight, 1) if (p.active and p.weight > 0 and total_weight) else 0
    return {"id": p.id, "title": p.title, "kind": p.kind, "value": int(p.value or 0), "gift_text": p.gift_text or "",
            "weight": int(p.weight), "active": bool(p.active), "refund_spin": bool(p.refund_spin),
            "sort": int(p.sort or 0), "chance": chance, "wins": int(wins.get(p.id, 0))}


def _admin_prizes_payload(db):
    prizes = db.query(SpinPrize).order_by(SpinPrize.sort, SpinPrize.id).all()
    wins = dict(db.query(SpinHistory.prize_id, func.count(SpinHistory.id)).group_by(SpinHistory.prize_id).all())
    total_w = sum(p.weight for p in prizes if p.active and p.weight > 0)
    return [_prize_admin(p, total_w, wins) for p in prizes]


def _int_field(data, key, default, lo, hi, label):
    raw = data.get(key, default)
    if raw in (None, ""):
        raw = default
    if isinstance(raw, bool):
        abort(400, description=f"{label}: введите число")
    try:
        v = int(float(str(raw).replace(" ", "").replace(",", ".")))
    except (TypeError, ValueError):
        abort(400, description=f"{label}: введите число")
    if v < lo or v > hi:
        abort(400, description=f"{label}: от {lo} до {hi}")
    return v


def _apply_prize_data(p, data, creating):
    if creating or "title" in data:
        title = " ".join(str(data.get("title") or "").split())
        if not title or len(title) > 60:
            abort(400, description="Название приза: от 1 до 60 символов")
        p.title = title
    if creating or "kind" in data:
        kind = data.get("kind")
        if kind not in SPIN_KINDS:
            abort(400, description="Неизвестный тип приза")
        p.kind = kind
    if p.kind == "percent":
        p.value = _int_field(data, "value", p.value if not creating else 10, 1, 100, "Скидка, %")
    elif creating or "kind" in data or "value" in data:
        p.value = 0
    if p.kind == "gift":
        gift = " ".join(str(data.get("gift_text", p.gift_text) or "").split())
        if not gift or len(gift) > 120:
            abort(400, description="Опишите подарок (до 120 символов)")
        p.gift_text = gift
    elif creating or "kind" in data:
        p.gift_text = None
    if creating or "weight" in data:
        p.weight = _int_field(data, "weight", 10, 0, 100000, "Вес (шанс)")
    if creating or "active" in data:
        p.active = bool(data.get("active", True))
    if creating or "refund_spin" in data or "kind" in data:
        p.refund_spin = bool(data.get("refund_spin", False)) if p.kind == "retry" else False
    if creating or "sort" in data:
        p.sort = _int_field(data, "sort", p.sort or 0, -100000, 100000, "Порядок")


@app.route("/api/admin/wheel", methods=["GET"])
def admin_wheel():
    require_admin()
    cfg = spin_settings()
    with DocSession() as db:
        now = _utcnow()
        stats = {
            "spins": db.query(func.count(SpinHistory.id)).scalar() or 0,
            "coupons_active": db.query(func.count(SpinCoupon.id)).filter(
                SpinCoupon.status == "active",
                or_(SpinCoupon.expires_at.is_(None), SpinCoupon.expires_at > now)).scalar() or 0,
            "coupons_used": db.query(func.count(SpinCoupon.id)).filter(SpinCoupon.status == "used").scalar() or 0,
            "spins_available": int(db.query(func.coalesce(func.sum(LoyaltyUser.spin_count), 0)).scalar() or 0),
        }
        return jsonify({"prizes": _admin_prizes_payload(db), "settings": cfg, "stats": stats})


@app.route("/api/admin/wheel/prizes", methods=["POST"])
def admin_wheel_create_prize():
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    p = SpinPrize(title="", kind="percent", value=0, weight=10, active=True, refund_spin=False, sort=0)
    _apply_prize_data(p, data, creating=True)
    with DocSession() as db:
        if not data.get("sort") and data.get("sort") != 0:
            p.sort = int(db.query(func.coalesce(func.max(SpinPrize.sort), 0)).scalar() or 0) + 1
        db.add(p)
        db.commit()
        return jsonify({"prizes": _admin_prizes_payload(db)}), 201


@app.route("/api/admin/wheel/prizes/<int:pid>", methods=["PUT"])
def admin_wheel_update_prize(pid):
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    with DocSession() as db:
        p = db.get(SpinPrize, pid)
        if p is None:
            abort(404, description="Приз не найден")
        _apply_prize_data(p, data, creating=False)
        db.commit()
        return jsonify({"prizes": _admin_prizes_payload(db)})


@app.route("/api/admin/wheel/prizes/<int:pid>", methods=["DELETE"])
def admin_wheel_delete_prize(pid):
    """Удаляет приз. Уже выданные купоны и журнал хранят снимок названия — они не меняются."""
    require_admin()
    with DocSession() as db:
        p = db.get(SpinPrize, pid)
        if p is None:
            abort(404, description="Приз не найден")
        db.delete(p)
        db.commit()
        return jsonify({"prizes": _admin_prizes_payload(db)})


@app.route("/api/admin/wheel/settings", methods=["PUT"])
def admin_wheel_settings():
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    with DocSession() as db:
        try:
            if "enabled" in data:
                _set_meta(db, SPIN_ON_KEY, "1" if data.get("enabled") else "0")
            if "min_order" in data:
                _set_meta(db, SPIN_MIN_KEY, _int_field(data, "min_order", SPIN_MIN_DEFAULT, 0, SPIN_MIN_MAX,
                                                       "Сумма заказа для попытки"))
            if "coupon_days" in data:
                _set_meta(db, SPIN_DAYS_KEY, _int_field(data, "coupon_days", SPIN_DAYS_DEFAULT, 0, SPIN_DAYS_MAX,
                                                        "Срок купона, дней"))
            db.commit()
        except Exception:
            db.rollback()
            raise
    return jsonify({"settings": spin_settings()})


@app.route("/api/admin/wheel/history", methods=["GET"])
def admin_wheel_history():
    """Последние 100 прокруток с покупателем и статусом выданного купона."""
    require_admin()
    with DocSession() as db:
        rows = (db.query(SpinHistory, SpinCoupon, User)
                .outerjoin(SpinCoupon, SpinCoupon.id == SpinHistory.coupon_id)
                .outerjoin(User, User.telegram_id == SpinHistory.telegram_id)
                .order_by(SpinHistory.id.desc()).limit(100).all())
        out = []
        for h, c, u in rows:
            status = None
            if c is not None:
                status = "used" if c.status == "used" else ("expired" if _coupon_expired(c) else "active")
            out.append({"id": h.id, "telegram_id": h.telegram_id, "name": (u.first_name if u else None),
                        "username": (u.username if u else None), "title": h.title, "kind": h.kind,
                        "coupon_code": c.code if c is not None else None, "coupon_status": status,
                        "order_id": c.order_id if c is not None else None, "created_at": _iso(h.created_at)})
        return jsonify(out)


@app.route("/api/admin/wheel/spins/<int:tg_id>", methods=["POST"])
def admin_wheel_adjust_spins(tg_id):
    """Ручная корректировка попыток клиента: add (начислить), subtract (списать), set (установить)."""
    require_admin()
    data = request.get_json(force=True, silent=True) or {}
    action = data.get("action")
    if action not in ("add", "subtract", "set"):
        abort(400, description="Неизвестное действие")
    amount = _int_field(data, "amount", 0, 0, 1000, "Количество попыток")
    with DocSession() as db:
        try:
            user = _get_or_create_loyalty(db, tg_id, lock=True)
            old = int(user.spin_count or 0)
            new = old + amount if action == "add" else (max(0, old - amount) if action == "subtract" else amount)
            user.spin_count = new
            db.commit()
        except Exception:
            db.rollback()
            raise
    return jsonify({"telegram_id": tg_id, "old": old, "new": new})


_DEFAULT_SPIN_PRIZES = [
    # (название, тип, процент, текст подарка, вес)
    ("Скидка 10%", "percent", 10, None, 25),
    ("Скидка 20%", "percent", 20, None, 10),
    ("Бесплатная доставка", "free_delivery", 0, None, 20),
    ("Подарок", "gift", 0, "Подарок к заказу — менеджер уточнит, какой", 5),
    ("Попробуйте снова", "retry", 0, None, 40),
]


def seed_spin_prizes_once():
    """При первом запуске заполняет колесо стартовыми призами (дальше всё правится в админке)."""
    try:
        with DocSession() as db:
            if db.get(Meta, "spin_prizes_seeded_v1") is not None:
                return
            if db.query(func.count(SpinPrize.id)).scalar() == 0:
                for i, (title, kind, value, gift, weight) in enumerate(_DEFAULT_SPIN_PRIZES, 1):
                    db.add(SpinPrize(title=title, kind=kind, value=value, gift_text=gift, weight=weight,
                                     active=True, refund_spin=False, sort=i))
            db.add(Meta(key="spin_prizes_seeded_v1", value=_utcnow().isoformat()))
            db.commit()
    except Exception:
        log.exception("Не удалось создать стартовые призы колеса")


seed_spin_prizes_once()


@app.route(f"/webhook/{BOT_TOKEN}", methods=["POST"])
def webhook():
    if request.headers.get("content-type") != "application/json":
        abort(403)
    update = telebot.types.Update.de_json(request.get_data().decode("utf-8"))
    bot.process_new_updates([update])
    return "OK", 200


@app.errorhandler(400)
@app.errorhandler(401)
@app.errorhandler(403)
@app.errorhandler(404)
def handle_api_errors(err):
    if request.path.startswith("/api/"):
        return jsonify({"error": getattr(err, "description", str(err))}), err.code
    return err


def setup_webhook():
    if not BASE_URL:
        log.warning("WEBHOOK_URL / RENDER_EXTERNAL_URL не заданы — вебхук не установлен.")
        return
    url = f"{BASE_URL}/webhook/{BOT_TOKEN}"
    bot.remove_webhook()
    bot.set_webhook(url=url, allowed_updates=["message", "callback_query", "my_chat_member"])
    log.info("Webhook установлен: %s", url)


setup_webhook()
start_cart_reminder_thread()

if __name__ == "__main__":
    port = int(os.environ.get("PORT", 5000))
    app.run(host="0.0.0.0", port=port)
