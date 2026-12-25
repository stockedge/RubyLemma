#!/usr/bin/env ruby
# frozen_string_literal: true

# Controlled PostgreSQL concurrency probe for issue #18.
#
# This script never runs against an inferred or default database. It requires
# RAILS_FORMAL_POSTGRES_DSN and exits 2 with a machine-readable "blocked" status
# when the DSN or the pg driver is absent.
#
# Scenarios (each against a real PostgreSQL server):
#   * row_lock_blocks_second       SELECT ... FOR UPDATE serializes two writers.
#   * unique_violation_concurrent  Two concurrent inserts of the same unique key;
#                                  exactly one commits and the other gets 23505.
#   * deadlock_detected_then_retry Two transactions lock rows in opposite order;
#                                  PostgreSQL aborts one with 40P01 and a retry
#                                  commits only after locking in a fixed order.
#   * read_committed_lost_update   Two stale reads followed by blind writes let
#                                  the later writer erase the earlier increment.
#   * serializable_rejects_lost_update The stale second write must abort
#                                  with 40001 and the first write must persist.
#
# SQLite is not used here and its results must not be promoted to PostgreSQL
# guarantees (see rails_example/formal/concurrency_evidence.json).

require "json"
require "thread"
module PostgresConcurrencyProbe
  extend self

  def emit(status, details = {})
    puts JSON.generate({ "status" => status }.merge(details))
  end

  def connect(dsn)
    connection = PG.connect(dsn)
    connection.exec("SET lock_timeout = '2s'")
    connection
  end

  def with_table(prefix)
    table = "#{prefix}_#{Process.pid}_#{rand(1_000_000)}"
    yield table
  ensure
    begin
      connection = PG.connect(ENV.fetch("RAILS_FORMAL_POSTGRES_DSN"))
      connection.exec("DROP TABLE IF EXISTS #{table}")
      connection.close
    rescue StandardError
      nil
    end
  end

  def row_lock_scenario(dsn, table)
    first = connect(dsn)
    second = connect(dsn)
    first.exec("CREATE TABLE #{table} (id integer PRIMARY KEY, used integer NOT NULL)")
    first.exec("INSERT INTO #{table} VALUES (1, 0)")

    first.exec("BEGIN")
    first.exec("SELECT used FROM #{table} WHERE id = 1 FOR UPDATE")

    second.exec("BEGIN")
    second.exec("SET LOCAL lock_timeout = '250ms'")
    blocked = false
    begin
      second.exec("SELECT used FROM #{table} WHERE id = 1 FOR UPDATE")
    rescue PG::LockNotAvailable => error
      blocked = error.result&.error_field(PG::PG_DIAG_SQLSTATE)
    end

    first.exec("UPDATE #{table} SET used = used + 1 WHERE id = 1")
    first.exec("COMMIT")
    second.exec("ROLLBACK")
    final = first.exec("SELECT used FROM #{table} WHERE id = 1").first["used"].to_i
    {
      "name" => "row_lock_blocks_second", "status" => blocked == "55P03" && final == 1 ? "passed" : "failed",
      "second_wait_sqlstate" => blocked, "final_used" => final,
      "claim" => "the second writer cannot acquire FOR UPDATE on the row while the first holds FOR UPDATE"
    }
  ensure
    first&.close
    second&.close
  end

  def wait_for_blocker(owner, waiter_pid, timeout: 1.5)
    deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + timeout
    loop do
      row = owner.exec_params("SELECT pg_backend_pid() = ANY(pg_blocking_pids($1::int)) AS blocked", [waiter_pid]).first
      return true if row.fetch("blocked") == "t"
      return false if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
      sleep 0.01
    end
  end

  def unique_violation_scenario(dsn, table)
    first = connect(dsn)
    first.exec("CREATE TABLE #{table} (id serial PRIMARY KEY, employee_id integer NOT NULL, request_key text NOT NULL, UNIQUE(employee_id, request_key))")
    second = connect(dsn)
    insert = "INSERT INTO #{table} (employee_id, request_key) VALUES (1, 'key-a')"
    first.exec("BEGIN")
    second.exec("BEGIN")
    first.exec(insert)
    second.send_query(insert)
    # A duplicate after commit also raises 23505. Require the server to report
    # this transaction blocking the second backend before releasing the key.
    waited = wait_for_blocker(first, second.backend_pid)
    first.exec("COMMIT")
    results = [{ "outcome" => "committed" }]
    begin
      second.get_last_result
      second.exec("COMMIT")
      results << { "outcome" => "committed" }
    rescue PG::UniqueViolation => error
      second.exec("ROLLBACK")
      results << { "outcome" => "unique_violation",
                   "sqlstate" => error.result&.error_field(PG::PG_DIAG_SQLSTATE) }
    end
    count = first.exec("SELECT COUNT(*) FROM #{table}").first["count"].to_i
    commits = results.count { |row| row["outcome"] == "committed" }
    violations = results.count { |row| row["outcome"] == "unique_violation" && row["sqlstate"] == "23505" }
    {
      "name" => "unique_violation_concurrent",
      "waited_for_first_transaction" => waited,
      "status" => waited && commits == 1 && violations == 1 && count == 1 ? "passed" : "failed",
      "observed" => results, "rows" => count,
      "claim" => "the unique constraint admits exactly one of two concurrent duplicate inserts"
    }
  ensure
    first&.close
    second&.close
  end

  def deadlock_scenario(dsn, table)
    first = connect(dsn)
    second = connect(dsn)
    first.exec("CREATE TABLE #{table} (id integer PRIMARY KEY, used integer NOT NULL)")
    first.exec("INSERT INTO #{table} VALUES (1, 0), (2, 0)")
    first.exec("SET deadlock_timeout = '100ms'")
    second.exec("SET deadlock_timeout = '100ms'")
    outcomes = Queue.new
    increment = "UPDATE #{table} SET used = used + 1 WHERE id IN (1, 2)"

    # Establish both lock owners before either worker requests the other row.
    first.exec("BEGIN")
    second.exec("BEGIN")
    first.exec("SELECT used FROM #{table} WHERE id = 1 FOR UPDATE")
    second.exec("SELECT used FROM #{table} WHERE id = 2 FOR UPDATE")

    left = Thread.new do
      begin
        first.exec("SELECT used FROM #{table} WHERE id = 2 FOR UPDATE")
        first.exec(increment)
        first.exec("COMMIT")
        outcomes << { "worker" => "left", "outcome" => "committed" }
      rescue PG::TRDeadlockDetected => error
        first.exec("ROLLBACK") rescue nil
        outcomes << { "worker" => "left", "outcome" => "deadlock",
                      "sqlstate" => error.result&.error_field(PG::PG_DIAG_SQLSTATE) }
      end
    end
    right = Thread.new do
      begin
        second.exec("SELECT used FROM #{table} WHERE id = 1 FOR UPDATE")
        second.exec(increment)
        second.exec("COMMIT")
        outcomes << { "worker" => "right", "outcome" => "committed" }
      rescue PG::TRDeadlockDetected => error
        second.exec("ROLLBACK") rescue nil
        outcomes << { "worker" => "right", "outcome" => "deadlock",
                      "sqlstate" => error.result&.error_field(PG::PG_DIAG_SQLSTATE) }
      end
    end
    [left, right].each(&:join)
    observed = 2.times.map { outcomes.pop }
    deadlocks = observed.count { |row| row["outcome"] == "deadlock" && row["sqlstate"] == "40P01" }
    commits = observed.count { |row| row["outcome"] == "committed" }

    # Retry the aborted transaction in a fixed lock order.
    retry_connection = connect(dsn)
    read_values = -> { retry_connection.exec("SELECT used FROM #{table} ORDER BY id").map { |row| Integer(row.fetch("used")) } }
    before_retry = read_values.call
    retry_connection.exec("BEGIN")
    retry_connection.exec("SELECT used FROM #{table} WHERE id = 1 FOR UPDATE")
    retry_connection.exec("SELECT used FROM #{table} WHERE id = 2 FOR UPDATE")
    retry_connection.exec(increment)
    retry_connection.exec("COMMIT")
    after_retry = read_values.call
    {
      "name" => "deadlock_detected_then_retry",
      "status" => deadlocks == 1 && commits == 1 && before_retry == [1, 1] && after_retry == [2, 2] ? "passed" : "failed",
      "observed" => observed, "retry_sum_used" => after_retry.sum,
      "before_retry" => before_retry, "after_retry" => after_retry,
      "claim" => "PostgreSQL aborts one opposite-order transaction (40P01); an ordered retry commits"
    }
  ensure
    first&.close
    second&.close
    retry_connection&.close
  end

  def lost_update_scenario(dsn, table, isolation)
    first = connect(dsn)
    second = connect(dsn)
    first.exec("CREATE TABLE #{table} (id integer PRIMARY KEY, used integer NOT NULL)")
    first.exec("INSERT INTO #{table} VALUES (1, 0)")
    levels = []
    reads = [first, second].map do |connection|
      connection.exec("BEGIN ISOLATION LEVEL #{isolation}")
      levels << connection.exec("SHOW transaction_isolation").first.fetch("transaction_isolation").upcase
      Integer(connection.exec("SELECT used FROM #{table} WHERE id = 1").first.fetch("used"))
    end
    raise "unexpected transaction isolation" unless levels == [isolation, isolation]
    raise "unexpected initial snapshot" unless reads == [0, 0]

    first.exec("UPDATE #{table} SET used = 1 WHERE id = 1")
    first.exec("COMMIT")
    second_failure = nil
    begin
      second.exec("UPDATE #{table} SET used = 1 WHERE id = 1")
      second.exec("COMMIT")
    rescue PG::TRSerializationFailure => error
      second_failure = error.result.error_field(PG::PG_DIAG_SQLSTATE) or raise
      second.exec("ROLLBACK") rescue nil
    end
    final = first.exec("SELECT used FROM #{table} WHERE id = 1").first["used"].to_i
    { "name" => "lost_update_#{isolation.downcase.tr(' ', '_')}", "isolation" => isolation, "observed_isolations" => levels,
      "status" => (second_failure.nil? ? "observed" : "aborted"),
      "initial_reads" => reads, "serialization_failure_sqlstate" => second_failure, "final_used" => final,
      "lost_update_observed" => second_failure.nil? && final == 1 }
  ensure
    first&.close
    second&.close
  end

end

return unless $PROGRAM_NAME == __FILE__
extend PostgresConcurrencyProbe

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
  probe = PG.connect(dsn)
  probe.close
rescue PG::Error => error
  emit("blocked_external", backend: "postgresql",
       reason: "PostgreSQL is unreachable: #{error.message.lines.first.to_s.strip}")
  exit 2
end

scenarios = []
with_table("probe_lock") { |table| scenarios << row_lock_scenario(dsn, table) }
with_table("probe_unique") { |table| scenarios << unique_violation_scenario(dsn, table) }
with_table("probe_deadlock") { |table| scenarios << deadlock_scenario(dsn, table) }
with_table("probe_rc") { |table| scenarios << lost_update_scenario(dsn, table, "READ COMMITTED") }
with_table("probe_serial") { |table| scenarios << lost_update_scenario(dsn, table, "SERIALIZABLE") }

read_committed = scenarios.find { |scenario| scenario["name"] == "lost_update_read_committed" }
serializable = scenarios.find { |scenario| scenario["name"] == "lost_update_serializable" }
derived = {
  "read_committed_lost_update" => {
    "observed" => read_committed && read_committed["lost_update_observed"] == true,
    "interpretation" => "READ COMMITTED permits the observed blind-write lost update; this is a negative result, not serializability."
  },
  "serializable_rejects_lost_update" => {
    "observed" => serializable && serializable["status"] == "aborted" &&
      serializable["serialization_failure_sqlstate"] == "40001" && serializable["final_used"] == 1,
    "interpretation" => "For two stale reads followed by blind writes of 1, SERIALIZABLE rejects the second write and preserves the first."
  }
}

failed = []
scenarios.each do |scenario|
  next if scenario["name"].start_with?("lost_update_")
  failed << scenario["name"] unless scenario["status"] == "passed"
end
derived.each { |name, row| failed << name unless row["observed"] }
emit(failed.empty? ? "passed" : "failed", backend: "postgresql",
     server_version: (begin
       connection = PG.connect(dsn)
       connection.exec("SHOW server_version").first["server_version"]
     rescue StandardError
       nil
     ensure
       connection&.close
     end),
     scenarios: scenarios, derived: derived, failed: failed,
     cross_backend_inference: false,
     sqlite_note: "SQLite is not executed by this probe; SQLite lock/busy behavior is not used to infer PostgreSQL guarantees.")
exit(failed.empty? ? 0 : 1)
