-- Необязательно (PostgreSQL / Neon): ускоряет рейтинг «Топ недели» (/api/leaderboard/weekly).
-- Частичный индекс только по подтверждённым заказам, по дате создания (ISO-строка в UTC).
-- Выражение и список статусов должны совпадать с запросом в main.py (_weekly_top_sql).
CREATE INDEX IF NOT EXISTS idx_orders_weekly_top
    ON orders ((data->>'created_at'))
    WHERE data->>'status' IN ('accepted', 'courier', 'done');
