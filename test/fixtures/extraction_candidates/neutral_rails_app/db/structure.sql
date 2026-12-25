CREATE TABLE employees (
  id INTEGER PRIMARY KEY,
  role_kind VARCHAR NOT NULL,
  department VARCHAR NOT NULL,
  annual_leave_total INTEGER NOT NULL,
  leave_used INTEGER NOT NULL
);

CREATE TABLE leave_requests (
  id INTEGER PRIMARY KEY,
  employee_id INTEGER NOT NULL,
  requested_days INTEGER NOT NULL CHECK (requested_days >= 0),
  approved_by_id INTEGER NOT NULL DEFAULT 0,
  request_key VARCHAR,
  status VARCHAR
);

CREATE UNIQUE INDEX idx_leave_requests_key ON leave_requests (request_key);

CREATE TABLE fees (
  id INTEGER PRIMARY KEY,
  amount INTEGER NOT NULL,
  fee INTEGER NOT NULL CHECK (fee >= 0)
);
