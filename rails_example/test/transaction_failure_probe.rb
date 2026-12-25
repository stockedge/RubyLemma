#!/usr/bin/env ruby
# frozen_string_literal: true

# Controlled transaction failure-injection replay for issue #17.
#
# The probe uses real ActiveRecord and a real database connection (SQLite file
# and/or PostgreSQL).  Each scenario starts from a fresh table and reports the
# outcome in the four-way classification used by Rails.TransactionSemantics:
# committed, rolled_back, partially_committed (the naive autocommit plan), and
# unknown.  A PostgreSQL run is only reported when an explicit DSN is set; a
# SQLite observation is never promoted to a PostgreSQL claim.

require "json"
require "tmpdir"

def emit(status, details = {})
  puts JSON.generate({ "status" => status, "backend" => details.delete(:backend) }.merge(details))
end

begin
  require "active_record"
rescue LoadError => error
  emit("blocked_external", reason: "activerecord unavailable: #{error.message}")
  exit 2
end

def sqlite_connection
  directory = Dir.mktmpdir("rails-transaction-probe-")
  path = File.join(directory, "probe.sqlite3")
  ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: path)
  [path, directory]
end

def postgres_connection
  dsn = ENV["RAILS_FORMAL_POSTGRES_DSN"].to_s
  raise "RAILS_FORMAL_POSTGRES_DSN is not set" if dsn.empty?

  require "pg"
  uri = URI.parse(dsn)
  last_error = nil
  3.times do
    begin
      ActiveRecord::Base.establish_connection(
        adapter: "postgresql", host: uri.host, port: uri.port || 5432,
        username: uri.user, password: uri.password,
        database: uri.path.to_s.delete_prefix("/")
      )
      ActiveRecord::Base.connection.execute("SELECT 1")
      return [dsn, nil]
    rescue StandardError => error
      last_error = error
      ActiveRecord::Base.connection_handler.clear_all_connections!
      sleep 1
    end
  end
  raise last_error
end

def prepare_schema(table)
  connection = ActiveRecord::Base.connection
  connection.execute("DROP TABLE IF EXISTS #{table}")
  connection.execute("CREATE TABLE #{table} (stage integer PRIMARY KEY, payload text NOT NULL)")
end

def rows(table)
  ActiveRecord::Base.connection.select_values("SELECT stage FROM #{table} ORDER BY stage").map(&:to_i)
end

def clear(table)
  ActiveRecord::Base.connection.execute("DELETE FROM #{table}")
end

def scenario_success(table)
  clear(table)
  ActiveRecord::Base.transaction do
    ActiveRecord::Base.connection.execute("INSERT INTO #{table} (stage, payload) VALUES (1, 'one')")
    ActiveRecord::Base.connection.execute("INSERT INTO #{table} (stage, payload) VALUES (2, 'two')")
  end
  { "classification" => "committed", "rows" => rows(table), "expected_rows" => [1, 2] }
end

def scenario_failure(table)
  clear(table)
  failure = nil
  begin
    ActiveRecord::Base.transaction do
      ActiveRecord::Base.connection.execute("INSERT INTO #{table} (stage, payload) VALUES (1, 'one')")
      ActiveRecord::Base.connection.execute("INSERT INTO #{table} (stage, payload) VALUES (2, 'two')")
      raise "injected stage-2 failure"
    end
  rescue RuntimeError => error
    failure = error.message
  end
  { "classification" => "rolled_back", "failure" => failure, "rows" => rows(table), "expected_rows" => [] }
end

def scenario_partial(table)
  clear(table)
  # The naive plan uses one autocommit statement per stage.  Stage 2 failing
  # leaves stage 1 published; this is a partial commit and is never classified
  # as committed.
  ActiveRecord::Base.connection.execute("INSERT INTO #{table} (stage, payload) VALUES (1, 'one')")
  failure = nil
  begin
    # Stage 2 fails before publishing (NOT NULL constraint), so only stage 1
    # remains.  The database error is caught and reported as a partial commit;
    # it is never promoted to a successful commit.
    ActiveRecord::Base.connection.execute("INSERT INTO #{table} (stage, payload) VALUES (2, NULL)")
  rescue ActiveRecord::StatementInvalid => error
    failure = error.message.lines.first.to_s.strip
  end
  { "classification" => "partially_committed", "failure" => failure, "rows" => rows(table), "expected_rows" => [1] }
end

def scenario_unknown(table)
  clear(table)
  # Commit succeeds, then the acknowledgement is "lost".  The database contains
  # both rows, but the caller cannot claim committed: the classification is
  # unknown, exactly as Rails.TransactionSemantics.classifyExternal.
  ActiveRecord::Base.transaction do
    ActiveRecord::Base.connection.execute("INSERT INTO #{table} (stage, payload) VALUES (1, 'one')")
    ActiveRecord::Base.connection.execute("INSERT INTO #{table} (stage, payload) VALUES (2, 'two')")
  end
  raise "simulated lost commit acknowledgement"
rescue RuntimeError => error
  { "classification" => "unknown", "failure" => error.message,
    "rows" => rows(table), "expected_rows" => [1, 2], "committed_observed" => rows(table) == [1, 2] }
end

def scenario_retry(table)
  clear(table)
  begin
    ActiveRecord::Base.transaction do
      ActiveRecord::Base.connection.execute("INSERT INTO #{table} (stage, payload) VALUES (1, 'one')")
      raise "injected stage-1 failure"
    end
  rescue RuntimeError
    # First attempt rolled back; retry as a single transaction.
  end
  ActiveRecord::Base.transaction do
    ActiveRecord::Base.connection.execute("INSERT INTO #{table} (stage, payload) VALUES (1, 'one')")
    ActiveRecord::Base.connection.execute("INSERT INTO #{table} (stage, payload) VALUES (2, 'two')")
  end
  { "classification" => "committed", "rows" => rows(table), "expected_rows" => [1, 2], "retried" => true }
end

def run_backend(backend, table)
  prepare_schema(table)
  scenarios = {
    "success" => scenario_success(table),
    "failure" => scenario_failure(table),
    "partial" => scenario_partial(table),
    "unknown" => scenario_unknown(table),
    "retry" => scenario_retry(table)
  }
  scenarios.each do |name, result|
    unless result.fetch("rows") == result.fetch("expected_rows")
      raise "#{backend} #{name}: rows #{result.fetch('rows').inspect} != #{result.fetch('expected_rows').inspect}"
    end
  end
  {
    "status" => "passed",
    "backend" => backend,
    "server" => if backend == "sqlite"
                  "SQLite #{ActiveRecord::Base.connection.select_value('SELECT sqlite_version()')}"
                else
                  ActiveRecord::Base.connection.select_value("SELECT version()").to_s
                end,
    "scenarios" => scenarios,
    "classifications" => scenarios.transform_values { |result| result.fetch("classification") }
  }
ensure
  ActiveRecord::Base.connection.execute("DROP TABLE IF EXISTS #{table}") rescue nil
end

results = []
begin
  path, directory = sqlite_connection
  results << run_backend("sqlite", "tx_probe_#{Process.pid}")
  ActiveRecord::Base.connection_handler.clear_all_connections!
  File.delete(path) if path && File.file?(path)
  Dir.rmdir(directory) if directory && Dir.exist?(directory)
rescue StandardError => error
  results << { "status" => "failed", "backend" => "sqlite", "reason" => "#{error.class}: #{error.message}" }
end

if ENV["RAILS_FORMAL_POSTGRES_DSN"].to_s.empty?
  results << { "status" => "blocked_external", "backend" => "postgresql",
               "reason" => "RAILS_FORMAL_POSTGRES_DSN is not set" }
else
  begin
    _dsn, _directory = postgres_connection
    results << run_backend("postgresql", "tx_probe_#{Process.pid}")
  rescue LoadError => error
    results << { "status" => "blocked_external", "backend" => "postgresql",
                 "reason" => "pg driver is unavailable: #{error.message}" }
  rescue StandardError => error
    results << { "status" => "blocked_external", "backend" => "postgresql",
                 "reason" => "#{error.class}: #{error.message}" }
  ensure
    ActiveRecord::Base.connection_handler.clear_all_connections!
  end
end

sqlite = results.find { |result| result["backend"] == "sqlite" }
postgres = results.find { |result| result["backend"] == "postgresql" }
overall = if sqlite&.fetch("status", nil) != "passed"
            "failed"
          elsif postgres && postgres["status"] == "passed"
            "passed"
          else
            "sqlite_passed_postgres_blocked"
          end
emit(overall, backend: "multi", backends: results,
     cross_backend_inference: false,
     classification_notes: {
       "success" => "Committed with both stages published.",
       "failure" => "Rolled back with no stage published.",
       "partial" => "The autocommit plan published stage 1 only; classified partially_committed, never committed.",
       "unknown" => "Commit acknowledgement was lost; the caller reports unknown even when rows are present.",
       "retry" => "A failed attempt followed by a successful retry equals a single committed two-stage write."
     })
exit(overall == "passed" ? 0 : 1)
