# frozen_string_literal: true

require "minitest/autorun"
require "active_support"
require "active_support/notifications"
require_relative "../app/effects/leave_effects"

class LeaveEffectsTest < Minitest::Test
  def test_classifies_reads_by_the_table_read
    assert_equal ["employee_read", "employees", "select"], LeaveEffects.classify('SELECT * FROM "employees" WHERE id = 1')
    assert_equal ["request_read", "leave_requests", "select"], LeaveEffects.classify("SELECT id FROM leave_requests WHERE id = 2")
    assert_equal ["audit_read", "leave_audit_logs", "select"], LeaveEffects.classify("SELECT * FROM leave_audit_logs")
  end

  def test_effect_alphabet_and_closed_traces_match_the_lean_generated_contract
    assert_equal RailsEffectContract::ALPHABET, LeaveEffects::EFFECTS
    refute_includes LeaveEffects::EFFECTS, "transaction_rollback"

    RailsEffectContract::TRACES.each do |name, kinds|
      events = kinds.map { |kind| LeaveEffects::Event.new(kind, nil, nil, name) }
      assert LeaveEffects.validate!(events), "Lean effect trace #{name} must satisfy the Rails transaction contract"
    end
  end

  def test_classifies_supported_writes_and_transaction_boundaries
    assert_equal ["transaction_begin", nil, "begin"], LeaveEffects.classify("BEGIN")
    assert_equal ["transaction_begin", nil, "begin"], LeaveEffects.classify("BEGIN IMMEDIATE TRANSACTION")
    assert_equal ["transaction_begin", nil, "begin"], LeaveEffects.classify("BEGIN EXCLUSIVE")
    assert_equal ["transaction_commit", nil, "commit"], LeaveEffects.classify("COMMIT TRANSACTION")
    assert_equal ["transaction_rollback", nil, "rollback"], LeaveEffects.classify("ROLLBACK")
    assert_equal ["request_insert", "leave_requests", "insert"], LeaveEffects.classify("INSERT INTO leave_requests (employee_id) VALUES (1)")
    assert_equal ["employee_update", "employees", "update"], LeaveEffects.classify("UPDATE employees SET leave_used = 2")
    assert_equal ["audit_insert", "leave_audit_logs", "insert"], LeaveEffects.classify("INSERT INTO leave_audit_logs (event) VALUES ('approved')")
  end

  def test_ignores_only_internal_metadata_tables
    assert_nil LeaveEffects.classify("SELECT * FROM ar_internal_metadata")
    assert_nil LeaveEffects.classify("INSERT INTO schema_migrations (version) VALUES ('1')")
    assert_nil LeaveEffects.classify("  ")
  end

  def test_rejects_effects_outside_the_declared_boundary
    assert_raises(RuntimeError) { LeaveEffects.classify("DELETE FROM leave_requests") }
    assert_raises(RuntimeError) { LeaveEffects.classify("SELECT * FROM payroll_runs") }
    assert_raises(RuntimeError) { LeaveEffects.classify("UPDATE leave_audit_logs SET event = 'erased'") }
    assert_raises(RuntimeError) { LeaveEffects.classify("ROLLBACK TO SAVEPOINT active_record_1") }
    assert_raises(RuntimeError) { LeaveEffects.classify("BEGIN CONCURRENT TRANSACTION") }
    assert_raises(RuntimeError) { LeaveEffects.classify("SELECT * FROM employees JOIN leave_requests ON leave_requests.employee_id = employees.id") }
    assert_raises(RuntimeError) { LeaveEffects.classify("UPDATE employees SET leave_used = (SELECT COUNT(*) FROM leave_requests)") }
    assert_raises(RuntimeError) { LeaveEffects.classify("SELECT * FROM employees; DELETE FROM employees") }
  end

  def test_write_effects_must_be_inside_a_closed_transaction
    trace = [
      LeaveEffects::Event.new("request_read", "leave_requests", "select", "LeaveRequest Load"),
      LeaveEffects::Event.new("transaction_begin", nil, "begin", "TRANSACTION"),
      LeaveEffects::Event.new("employee_update", "employees", "update", "Employee Update"),
      LeaveEffects::Event.new("audit_insert", "leave_audit_logs", "insert", "LeaveAuditRecord Create"),
      LeaveEffects::Event.new("transaction_commit", nil, "commit", "TRANSACTION")
    ]
    assert LeaveEffects.validate!(trace)
    assert_raises(RuntimeError) do
      LeaveEffects.validate!([LeaveEffects::Event.new("employee_update", "employees", "update", "Employee Update")])
    end
    assert_raises(RuntimeError) do
      LeaveEffects.validate!([LeaveEffects::Event.new("transaction_begin", nil, "begin", "TRANSACTION")])
    end
    assert_raises(RuntimeError) do
      LeaveEffects.validate!([LeaveEffects::Event.new("transaction_rollback", nil, "rollback", "TRANSACTION")])
    end
  end

  def test_subscription_records_table_specific_application_effects
    result, events = LeaveEffects.subscribe do
      emit_sql("SELECT * FROM employees", "Employee Load")
      emit_sql("SELECT * FROM leave_requests", "LeaveRequest Load")
      # Rails 8's SQLite adapter defaults to `BEGIN IMMEDIATE TRANSACTION`.
      emit_sql("BEGIN IMMEDIATE TRANSACTION", "TRANSACTION")
      emit_sql("UPDATE employees SET leave_used = 2", "Employee Update")
      emit_sql("COMMIT", "TRANSACTION")
      emit_sql("INSERT INTO ar_internal_metadata (key) VALUES ('environment')", "InternalMetadata Create")
      :completed
    end

    assert_equal :completed, result
    assert_equal ["employee_read", "request_read", "transaction_begin", "employee_update", "transaction_commit"], events.map(&:kind)
    assert_equal ["employees", "leave_requests", nil, "employees", nil], events.map(&:table)
    assert_equal ["select", "select", "begin", "update", "commit"], events.map(&:operation)
  end

  private

  def emit_sql(sql, name)
    ActiveSupport::Notifications.instrument("sql.active_record", sql: sql, name: name)
  end
end
