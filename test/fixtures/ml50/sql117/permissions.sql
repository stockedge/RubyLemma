SELECT p.scope COLLATE "C" AS resource, COUNT(*) AS matches,
       COUNT(p.weight) AS known, SUM(p.weight) AS total
FROM membership AS m
JOIN permission AS p ON m.role_id = p.role_id
WHERE m.active AND p.allowed
GROUP BY p.scope COLLATE "C"
ORDER BY matches DESC, resource ASC;
