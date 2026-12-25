WITH request(days) AS (VALUES(500)) SELECT CASE WHEN days <= 500 THEN 1 ELSE 0 END FROM request;
