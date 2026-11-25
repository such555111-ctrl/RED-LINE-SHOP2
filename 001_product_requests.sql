-- Пожелания по ассортименту («Чего не хватает в наличии?»).
-- Приложение создаёт эту таблицу САМО при запуске (Base.metadata.create_all), так что отдельный
-- запуск скрипта не обязателен. Файл нужен, если таблицу хотят создать вручную (Neon SQL Editor)
-- или заранее, до выкладки новой версии. Повторный запуск безопасен. PostgreSQL.

CREATE TABLE IF NOT EXISTS product_requests (
    id          SERIAL PRIMARY KEY,
    telegram_id BIGINT       NOT NULL,
    username    VARCHAR(64),
    author_name VARCHAR(64)  NOT NULL,
    text        VARCHAR(300) NOT NULL,
    status      VARCHAR(16)  NOT NULL DEFAULT 'new',
    created_at  TIMESTAMPTZ  NOT NULL DEFAULT now(),
    CONSTRAINT ck_product_requests_status CHECK (status IN ('new','seen','done','rejected'))
);
CREATE INDEX IF NOT EXISTS ix_product_requests_telegram_id  ON product_requests (telegram_id);
CREATE INDEX IF NOT EXISTS ix_product_requests_status       ON product_requests (status);
CREATE INDEX IF NOT EXISTS ix_product_requests_created_at   ON product_requests (created_at);
CREATE INDEX IF NOT EXISTS ix_product_requests_user_created ON product_requests (telegram_id, created_at);
