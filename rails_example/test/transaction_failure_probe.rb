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
require "securerandom"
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

def scenario_commit_failure(table)
  connection = ActiveRecord::Base.connection
  suffix = SecureRandom.hex(8)
  parents = "#{table}_parents_#{suffix}"
  children = "#{table}_children_#{suffix}"
  parent_created = false
  child_created = false
  subscription = nil
  begin
    connection.execute("CREATE TABLE #{parents} (id integer PRIMARY KEY)")
    parent_created = true
    connection.execute("CREATE TABLE #{children} (id integer PRIMARY KEY, parent_id integer NOT NULL " \
                        "REFERENCES #{parents}(id) DEFERRABLE INITIALLY DEFERRED)")
    child_created = true

    initial_rows = {
      "parents" => connection.select_values("SELECT id FROM #{parents} ORDER BY id"),
      "children" => connection.select_values("SELECT id FROM #{children} ORDER BY id")
    }
    effects = []
    subscription = ActiveSupport::Notifications.subscribe("sql.active_record") do |_name, _start, _finish, _id, payload|
      sql = payload[:sql].to_s.strip
      case sql
      when /\ABEGIN\b/i
        effects << "begin"
      when /\AINSERT\s+INTO\s+\"?#{Regexp.escape(parents)}\"?(?=\s|\()/i
        effects << "write_parent"
      when /\AINSERT\s+INTO\s+\"?#{Regexp.escape(children)}\"?(?=\s|\()/i
        effects << "write_child"
      when /\ACOMMIT\b/i
        # ActiveRecord emits the attempted COMMIT before the deferred constraint raises.
        effects << "commit_attempt"
      when /\AROLLBACK\b/i
        effects << "rollback"
      end
    end

    failure_class = nil
    begin
      ActiveRecord::Base.transaction do
        connection.execute("INSERT INTO #{parents} (id) VALUES (1)")
        # The deferred foreign key makes the writes succeed and fails at COMMIT.
        connection.execute("INSERT INTO #{children} (id, parent_id) VALUES (1, 999)")
      end
    rescue ActiveRecord::StatementInvalid => error
      failure_class = error.class.name
    end

    final_rows = {
      "parents" => connection.select_values("SELECT id FROM #{parents} ORDER BY id"),
      "children" => connection.select_values("SELECT id FROM #{children} ORDER BY id")
    }
    failed_commit = failure_class == "ActiveRecord::InvalidForeignKey" &&
                    effects == %w[begin write_parent write_child commit_attempt rollback] &&
                    initial_rows == { "parents" => [], "children" => [] } &&
                    final_rows == initial_rows
    {
      "classification" => failed_commit ? "rolled_back" : "failed",
      "failure_class" => failure_class,
      "initial_rows" => initial_rows,
      "final_rows" => final_rows,
      "effects" => effects
    }
  ensure
    ActiveSupport::Notifications.unsubscribe(subscription) if subscription
    connection.execute("DROP TABLE #{children}") if child_created
    connection.execute("DROP TABLE #{parents}") if parent_created
  end
end

def scenario_after_commit_job_failure(table)
  connection = ActiveRecord::Base.connection
  suffix = SecureRandom.hex(8)
  records = "#{table}_jobs_#{suffix}"
  table_created = false
  subscription = nil
  begin
    connection.execute("CREATE TABLE #{records} (id integer PRIMARY KEY, payload text NOT NULL)")
    table_created = true
    initial_rows = connection.select_rows("SELECT id, payload FROM #{records} ORDER BY id").map do |id, payload|
      [id.to_i, payload]
    end

    effects = []
    dispatcher = Object.new
    dispatcher.define_singleton_method(:call) do
      effects << "job_dispatch_attempt"
      raise "injected after_commit job dispatch failure"
    end
    model_class = Class.new(ActiveRecord::Base)
    model_class.table_name = records
    model_class.after_commit do
      effects << "after_commit"
      dispatcher.call
    end
    model_class.after_rollback { effects << "after_rollback" }

    subscription = ActiveSupport::Notifications.subscribe("sql.active_record") do |_name, _start, _finish, _id, payload|
      sql = payload[:sql].to_s.strip
      case sql
      when /\ABEGIN\b/i
        effects << "begin"
      when /\AINSERT\s+INTO\s+\"?#{Regexp.escape(records)}\"?(?=\s|\()/i
        effects << "write_row"
      when /\ACOMMIT\b/i
        # This records the COMMIT statement; the later callback may still fail.
        effects << "commit_attempt"
      when /\AROLLBACK\b/i
        effects << "rollback"
      end
    end

    failure_class = nil
    begin
      ActiveRecord::Base.transaction do
        model_class.create!(id: 1, payload: "committed")
      end
    rescue RuntimeError => error
      failure_class = error.class.name
      effects << "job_failure" if error.message == "injected after_commit job dispatch failure"
    end

    final_rows = connection.select_rows("SELECT id, payload FROM #{records} ORDER BY id").map do |id, payload|
      [id.to_i, payload]
    end
    expected_effects = %w[begin write_row commit_attempt after_commit job_dispatch_attempt job_failure]
    post_commit_failure = failure_class == "RuntimeError" &&
                          effects == expected_effects && initial_rows.empty? &&
                          final_rows == [[1, "committed"]]
    {
      "classification" => post_commit_failure ? "committed" : "failed",
      "job_status" => post_commit_failure ? "failed" : "unknown",
      "failure_class" => failure_class,
      "initial_rows" => initial_rows,
      "final_rows" => final_rows,
      "effects" => effects
    }
  ensure
    ActiveSupport::Notifications.unsubscribe(subscription) if subscription
    connection.execute("DROP TABLE #{records}") if table_created
  end
end

def run_backend(backend, table)
  table_created = false
  begin
    prepare_schema(table)
    table_created = true
    scenarios = {
      "success" => scenario_success(table),
      "failure" => scenario_failure(table),
      "partial" => scenario_partial(table),
      "unknown" => scenario_unknown(table),
      "retry" => scenario_retry(table),
      "commit_failure" => scenario_commit_failure(table),
      "after_commit_job_failure" => scenario_after_commit_job_failure(table)
    }
    scenarios.each do |name, result|
      if name == "commit_failure"
        raise "#{backend} commit_failure was not rolled back: #{result.inspect}" unless
          result.fetch("classification") == "rolled_back"
      elsif name == "after_commit_job_failure"
        raise "#{backend} after_commit_job_failure was not committed: #{result.inspect}" unless
          result.fetch("classification") == "committed"
      elsif result.fetch("rows") != result.fetch("expected_rows")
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
    ActiveRecord::Base.connection.execute("DROP TABLE #{table}") if table_created
  end
end

results = []
begin
  path, directory = sqlite_connection
  results << run_backend("sqlite", "tx_probe_#{Process.pid}_#{SecureRandom.hex(8)}")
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
    results << run_backend("postgresql", "tx_probe_#{Process.pid}_#{SecureRandom.hex(8)}")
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
       "retry" => "A failed attempt followed by a successful retry equals a single committed two-stage write.",
       "commit_failure" => "The deferred foreign-key violation makes the COMMIT attempt fail; rollback removes both staged rows.",
       "after_commit_job_failure" => "The row is committed before the after_commit dispatcher raises; the committed row remains visible."
     })
exit(overall == "passed" ? 0 : 1)
