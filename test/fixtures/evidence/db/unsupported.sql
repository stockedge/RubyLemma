CREATE TABLE balances (
  id INTEGER PRIMARY KEY,
  amount INTEGER CHECK (amount >= 0)
);
