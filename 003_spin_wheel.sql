-- Колесо удачи. Приложение создаёт таблицы и колонку САМО при запуске (create_all + _ensure_spin_column),
-- так что запуск скрипта необязателен: он нужен для ручной подготовки базы (Neon SQL Editor). Повторный запуск безопасен. PostgreSQL.

-- Число попыток покупателя
ALTER TABLE loyalty_users ADD COLUMN IF NOT EXISTS spin_count INTEGER NOT NULL DEFAULT 0;

CREATE TABLE IF NOT EXISTS spin_prizes (
    id          SERIAL PRIMARY KEY,
    title       VARCHAR(60)  NOT NULL,
    kind        VARCHAR(16)  NOT NULL,
    value       INTEGER      NOT NULL DEFAULT 0,
    gift_text   VARCHAR(120),
    weight      INTEGER      NOT NULL DEFAULT 10,
    active      BOOLEAN      NOT NULL DEFAULT TRUE,
    refund_spin BOOLEAN      NOT NULL DEFAULT FALSE,
    sort        INTEGER      NOT NULL DEFAULT 0,
    created_at  TIMESTAMPTZ  NOT NULL DEFAULT now(),
    CONSTRAINT ck_spin_prizes_kind   CHECK (kind IN ('percent','free_delivery','gift','retry')),
    CONSTRAINT ck_spin_prizes_weight CHECK (weight >= 0)
);
CREATE INDEX IF NOT EXISTS ix_spin_prizes_active ON spin_prizes (active);

CREATE TABLE IF NOT EXISTS spin_coupons (
    id          SERIAL PRIMARY KEY,
    telegram_id BIGINT       NOT NULL,
    prize_id    INTEGER,
    kind        VARCHAR(16)  NOT NULL,
    value       INTEGER      NOT NULL DEFAULT 0,
    title       VARCHAR(120) NOT NULL,
    gift_text   VARCHAR(120),
    code        VARCHAR(16)  NOT NULL UNIQUE,
    status      VARCHAR(12)  NOT NULL DEFAULT 'active',
    created_at  TIMESTAMPTZ  NOT NULL DEFAULT now(),
    expires_at  TIMESTAMPTZ,
    used_at     TIMESTAMPTZ,
    order_id    INTEGER
);
CREATE INDEX IF NOT EXISTS ix_spin_coupons_telegram_id ON spin_coupons (telegram_id);
CREATE INDEX IF NOT EXISTS ix_spin_coupons_status      ON spin_coupons (status);

CREATE TABLE IF NOT EXISTS spin_history (
    id          SERIAL PRIMARY KEY,
    telegram_id BIGINT       NOT NULL,
    prize_id    INTEGER,
    title       VARCHAR(120) NOT NULL,
    kind        VARCHAR(16)  NOT NULL,
    coupon_id   INTEGER,
    created_at  TIMESTAMPTZ  NOT NULL DEFAULT now()
);
CREATE INDEX IF NOT EXISTS ix_spin_history_telegram_id ON spin_history (telegram_id);
CREATE INDEX IF NOT EXISTS ix_spin_history_prize_id    ON spin_history (prize_id);
CREATE INDEX IF NOT EXISTS ix_spin_history_created_at  ON spin_history (created_at);

-- Один заказ — одна попытка: уникальный order_id
CREATE TABLE IF NOT EXISTS spin_grants (
    id          SERIAL PRIMARY KEY,
    order_id    INTEGER      NOT NULL UNIQUE,
    telegram_id BIGINT       NOT NULL,
    revoked     BOOLEAN      NOT NULL DEFAULT FALSE,
    created_at  TIMESTAMPTZ  NOT NULL DEFAULT now()
);
CREATE INDEX IF NOT EXISTS ix_spin_grants_telegram_id ON spin_grants (telegram_id);
