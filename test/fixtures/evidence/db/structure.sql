CREATE TABLE leave_requests (
  id INTEGER PRIMARY KEY,
  request_key TEXT,
  employee_id INTEGER NOT NULL,
  FOREIGN KEY (employee_id) REFERENCES employees(id)
);
CREATE UNIQUE INDEX idx_leave_request_key ON leave_requests(request_key);
