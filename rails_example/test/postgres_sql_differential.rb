#!/usr/bin/env ruby
# frozen_string_literal: true

# PostgreSQL side of the issue #16 query differential.  It is intentionally
# gated on an explicit DSN; without a server it reports `blocked_external`
# instead of treating SQLite output as PostgreSQL evidence.

require "json"

fixture_path = File.expand_path("../../test/fixtures/contracts/rails_sql_differential.json", __dir__)
fixture = JSON.parse(File.read(fixture_path))

def emit(status, details = {})
  puts JSON.generate({ status: status }.merge(details))
end

dsn = ENV["RAILS_FORMAL_POSTGRES_DSN"]
if dsn.nil? || dsn.empty?
  emit("blocked_external", reason: "RAILS_FORMAL_POSTGRES_DSN is not set")
  exit 2
end

begin
  require "pg"
rescue LoadError => error
  emit("blocked_external", reason: "pg driver is unavailable: #{error.message}")
  exit 2
end

begin
  connection = PG.connect(dsn)
  connection.exec("CREATE TEMP TABLE employees (id integer PRIMARY KEY, annual_total integer NOT NULL, leave_used integer NOT NULL DEFAULT 0)")
  connection.exec("CREATE TEMP TABLE leave_requests (id integer PRIMARY KEY, employee_id integer NOT NULL REFERENCES employees(id), requested_days integer NOT NULL, request_key text, approved_by_id integer, UNIQUE(employee_id, request_key))")
  fixture.fetch("rows").fetch("employees").each do |row|
    connection.exec_params("INSERT INTO employees (id, annual_total, leave_used) VALUES ($1, $2, $3)", row)
  end
  fixture.fetch("rows").fetch("leave_requests").each do |row|
    connection.exec_params("INSERT INTO leave_requests (id, employee_id, requested_days, request_key, approved_by_id) VALUES ($1, $2, $3, $4, $5)", row)
  end

  # Decode by PostgreSQL type, never by the spelling of a text key.
  connection.type_map_for_results = PG::BasicTypeMapForResults.new(connection)
  queries = fixture.fetch("queries").map do |query|
    rows = connection.exec(query.fetch("sql")).values.map do |row|
      row.map do |value|
        case value
        when true then 1
        when false then 0
        else value
        end
      end
    end
    { "name" => query.fetch("name"), "rows" => rows, "match" => rows == query.fetch("expected") }
  end
  constraints = fixture.fetch("constraint_checks").map do |check|
    begin
      connection.exec(check.fetch("sql"))
      { "name" => check.fetch("name"), "error" => nil, "sqlstate" => nil }
    rescue PG::Error => error
      sqlstate = error.respond_to?(:result) && error.result ? error.result.error_field(PG::PG_DIAG_SQLSTATE) : nil
      { "name" => check.fetch("name"), "error" => error.message, "sqlstate" => sqlstate }
    end
  end
  expected = fixture.fetch("external_postgres").fetch("observed_constraint_sqlstates")
  passed = !queries.empty? && queries.all? { |row| row.fetch("match") } &&
           !constraints.empty? && constraints.map { |row| row.fetch("name") }.sort == expected.keys.sort &&
           constraints.all? { |row| row["error"] && row["sqlstate"] && row["sqlstate"] == expected.fetch(row["name"]) }
  emit(passed ? "passed" : "failed", backend: "postgresql", queries: queries, constraints: constraints,
       cross_backend_inference: false)
  exit 1 unless passed
ensure
  connection&.close
end
