#!/usr/bin/env ruby
# frozen_string_literal: true

# Real ActiveRecord + PostgreSQL differential for issue #16.
#
# The SQLite differential exercises raw SQL.  This probe additionally requires
# the ActiveRecord query plans admitted by Rails.RelationalSqlRefinement
# (find, where/filter, find_by, NULL filter, association join, exists?, count)
# to return the same rows on a real PostgreSQL server.  It is gated on an
# explicit DSN and never uses SQLite output as PostgreSQL evidence.

require "json"

def emit(status, details = {})
  puts JSON.generate({ "status" => status }.merge(details))
end

dsn = ENV["RAILS_FORMAL_POSTGRES_DSN"].to_s
if dsn.empty?
  emit("blocked_external", backend: "postgresql", reason: "RAILS_FORMAL_POSTGRES_DSN is not set")
  exit 2
end

begin
  require "active_record"
  require "pg"
rescue LoadError => error
  emit("blocked_external", backend: "postgresql", reason: "driver unavailable: #{error.message}")
  exit 2
end

require "uri"

def normalize(rows)
  Array(rows).map do |row|
    value = row.is_a?(Array) ? row : [row]
    value.map do |item|
      case item
      when true then 1
      when false then 0
      else item
      end
    end
  end
end

def normalize_result(raw)
  raw.is_a?(Array) && raw.first.is_a?(Array) ? normalize(raw) : normalize([raw])
end

uri = URI.parse(dsn)
ActiveRecord::Base.establish_connection(
  adapter: "postgresql", host: uri.host, port: uri.port || 5432,
  username: uri.user, password: uri.password,
  database: uri.path.to_s.delete_prefix("/")
)

begin
  connection = ActiveRecord::Base.connection
  connection.execute("SELECT 1")
rescue StandardError => error
  emit("blocked_external", backend: "postgresql",
       reason: "PostgreSQL is unreachable: #{error.message.lines.first.to_s.strip}")
  exit 2
end

suffix = "#{Process.pid}_#{rand(1_000_000)}"
employees_table = "diff_employees_#{suffix}"
requests_table = "diff_leave_requests_#{suffix}"

begin
  connection.execute("DROP TABLE IF EXISTS #{requests_table}")
  connection.execute("DROP TABLE IF EXISTS #{employees_table}")
  connection.execute("CREATE TABLE #{employees_table} (id integer PRIMARY KEY, annual_total integer NOT NULL, leave_used integer NOT NULL DEFAULT 0)")
  connection.execute("CREATE TABLE #{requests_table} (id integer PRIMARY KEY, employee_id integer NOT NULL REFERENCES #{employees_table}(id), requested_days integer NOT NULL, request_key text, approved_by_id integer, UNIQUE(employee_id, request_key))")

  employee_class = Class.new(ActiveRecord::Base) { self.table_name = employees_table }
  Object.const_set(:DifferentialEmployee, employee_class)
  request_class = Class.new(ActiveRecord::Base) do
    self.table_name = requests_table
    belongs_to :employee, class_name: "DifferentialEmployee", foreign_key: :employee_id
  end
  Object.const_set(:DifferentialRequest, request_class)

  fixture = JSON.parse(File.read(File.expand_path("../../test/fixtures/contracts/rails_sql_differential.json", __dir__)))
  fixture.fetch("rows").fetch("employees").each do |row|
    connection.raw_connection.exec_params(
      "INSERT INTO #{employees_table} (id, annual_total, leave_used) VALUES ($1,$2,$3)", row
    )
  end
  fixture.fetch("rows").fetch("leave_requests").each do |row|
    connection.raw_connection.exec_params(
      "INSERT INTO #{requests_table} (id, employee_id, requested_days, request_key, approved_by_id) VALUES ($1,$2,$3,$4,$5)", row
    )
  end

  queries = {
    "text_keys_preserve_type" => -> { request_class.where(employee_id: 2).order(:id).pluck(:id, :request_key) },
    "filter_requests_for_employee" => lambda {
      request_class.where(employee_id: 1).order(:id).pluck(:id, :employee_id, :requested_days, :request_key)
    },
    "request_by_unique_key" => lambda {
      request_class.where(employee_id: 1, request_key: "key-a").pluck(:id, :employee_id, :requested_days, :request_key)
    },
    "null_key_filter" => -> { [request_class.where(request_key: nil).count] },
    "join_employee" => lambda {
      request_class.joins(:employee).where(employee_id: 1).order(Arel.sql("#{requests_table}.id"))
                   .pluck(Arel.sql("#{requests_table}.id, #{requests_table}.employee_id, #{employees_table}.annual_total"))
    },
    "exists_request_key" => -> { [request_class.exists?(employee_id: 1, request_key: "key-b")] },
    "count_requests" => -> { [request_class.where(employee_id: 1).count] }
  }

  observed = {}
  queries.each do |name, block|
    fixture_query = fixture.fetch("queries").find { |query| query.fetch("name") == name }
    expected = normalize(fixture_query.fetch("expected"))
    actual = normalize_result(block.call)
    observed[name] = { "rows" => actual, "expected" => expected, "match" => actual == expected }
  end

  constraints = {
    "primary_key_duplicate" => "INSERT INTO #{employees_table} (id, annual_total, leave_used) VALUES (1, 10, 3)",
    "unique_request_key_duplicate" => "INSERT INTO #{requests_table} (id, employee_id, requested_days, request_key) VALUES (10, 1, 1, 'key-a')",
    "foreign_key_violation" => "INSERT INTO #{requests_table} (id, employee_id, requested_days, request_key) VALUES (11, 99, 1, 'key-c')"
  }
  constraint_observed = constraints.to_h do |name, sql|
    begin
      connection.execute(sql)
      [name, { "error" => nil, "sqlstate" => nil }]
    rescue ActiveRecord::StatementInvalid => error
      cause = error.cause
      sqlstate = cause.respond_to?(:result) && cause.result ? cause.result.error_field(PG::PG_DIAG_SQLSTATE) : nil
      [name, { "error" => error.message.lines.first.to_s.strip, "sqlstate" => sqlstate }]
    end
  end

  expected_sqlstate = { "primary_key_duplicate" => "23505", "unique_request_key_duplicate" => "23505",
                        "foreign_key_violation" => "23503" }
  constraint_ok = constraint_observed.keys.sort == expected_sqlstate.keys.sort && constraint_observed.all? do |name, row|
    row["sqlstate"] == expected_sqlstate.fetch(name) && !row["error"].to_s.empty?
  end
  expected_names = fixture.fetch("queries").map { |query| query.fetch("name") }
  queries_ok = !expected_names.empty? && observed.keys.sort == expected_names.sort &&
               observed.values.all? { |row| row.fetch("match") }
  status = queries_ok && constraint_ok ? "passed" : "failed"
  emit(status, backend: "postgresql",
       server: connection.select_value("SELECT version()").to_s,
       active_record: ActiveRecord::VERSION::STRING,
       queries: observed,
       constraints: constraint_observed,
       constraint_sqlstate_expected: expected_sqlstate,
       unsupported_sql_policy: "Rejected by Rails.RelationalSqlRefinement.parseSelect?; this probe executes only the admitted subset.",
       cross_backend_inference: false)
  exit(status == "passed" ? 0 : 1)
ensure
  begin
    connection&.execute("DROP TABLE IF EXISTS #{requests_table}")
    connection&.execute("DROP TABLE IF EXISTS #{employees_table}")
    ActiveRecord::Base.connection_handler.clear_all_connections!
  rescue StandardError
    nil
  end
end
