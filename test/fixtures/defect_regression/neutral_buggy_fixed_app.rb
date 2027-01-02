# frozen_string_literal: true

# Neutral buggy/fixed ActiveRecord application used by issue #199 W-RF02.3.
# It contains six P0 priority defect classes, each with an injectable neutral
# defect branch (mode "buggy") and a corrected branch (mode "fixed").
# No customer, employer, or proprietary source, name, policy, or data is used.

require "active_record"
require "json"
require "securerandom"

module DefectRegressionFixture
  MODES = %w[buggy fixed].freeze
  SCENARIOS = %w[
    authorization_omission
    tenant_boundary
    boundary_value
    double_approval
    partial_commit_rollback
    retry_duplication
    toctou_race
  ].freeze

  class Base < ActiveRecord::Base
    self.abstract_class = true
  end

  class Member < Base
    self.table_name = "dr_members"
  end

  class TenantRecord < Base
    self.table_name = "dr_tenant_records"
  end

  class Account < Base
    self.table_name = "dr_accounts"
  end

  class LeaveRequest < Base
    self.table_name = "dr_leave_requests"
  end

  class AuditEntry < Base
    self.table_name = "dr_audit_entries"
  end

  class IdempotentWrite < Base
    self.table_name = "dr_idempotent_writes"
  end

  TABLES = %w[dr_audit_entries dr_idempotent_writes dr_leave_requests dr_accounts dr_tenant_records dr_members].freeze

  module_function

  def ensure_schema!
    if @schema_ready && Base.connected?
      return
    end

    Base.establish_connection(adapter: "sqlite3", database: ":memory:")
    conn = Base.connection
    conn.execute("PRAGMA busy_timeout = 5000")
    TABLES.each { |table| conn.execute("DROP TABLE IF EXISTS #{table}") }
    conn.execute <<~SQL
      CREATE TABLE dr_members (
        id INTEGER PRIMARY KEY,
        tenant_id INTEGER NOT NULL,
        role TEXT NOT NULL,
        department TEXT NOT NULL,
        name TEXT NOT NULL
      )
    SQL
    conn.execute <<~SQL
      CREATE TABLE dr_tenant_records (
        id INTEGER PRIMARY KEY,
        tenant_id INTEGER,
        body TEXT NOT NULL,
        version INTEGER NOT NULL DEFAULT 0
      )
    SQL
    conn.execute <<~SQL
      CREATE TABLE dr_accounts (
        id INTEGER PRIMARY KEY,
        tenant_id INTEGER NOT NULL,
        balance INTEGER NOT NULL
      )
    SQL
    conn.execute <<~SQL
      CREATE TABLE dr_leave_requests (
        id INTEGER PRIMARY KEY,
        tenant_id INTEGER NOT NULL,
        account_id INTEGER NOT NULL,
        requester_id INTEGER NOT NULL,
        days INTEGER NOT NULL,
        approved_by_id INTEGER,
        status TEXT NOT NULL DEFAULT 'pending'
      )
    SQL
    conn.execute <<~SQL
      CREATE TABLE dr_audit_entries (
        id INTEGER PRIMARY KEY,
        tenant_id INTEGER NOT NULL,
        account_id INTEGER NOT NULL,
        event TEXT NOT NULL,
        request_id INTEGER
      )
    SQL
    conn.execute <<~SQL
      CREATE TABLE dr_idempotent_writes (
        id INTEGER PRIMARY KEY,
        tenant_id INTEGER NOT NULL,
        idempotency_key TEXT NOT NULL,
        payload TEXT NOT NULL,
        writes INTEGER NOT NULL DEFAULT 0
      )
    SQL
    [Member, TenantRecord, Account, LeaveRequest, AuditEntry, IdempotentWrite].each(&:reset_column_information)
    @schema_ready = true
  end

  def reset_data!
    ensure_schema!
    [AuditEntry, IdempotentWrite, LeaveRequest, Account, TenantRecord, Member].each(&:delete_all)
  end

  def default_seed_values(scenario)
    case scenario
    when "authorization_omission"
      {
        "balance" => 1,
        "days" => 1,
        "actor_role" => "member",
        "actor_department" => "eng"
      }
    when "tenant_boundary"
      {
        "record1_tenant_id" => 2,
        "record1_body" => "tenant-b-original",
        "record1_version" => 4,
        "record2_tenant_id" => 1,
        "record2_body" => "tenant-a-original",
        "record2_version" => 0
      }
    when "boundary_value"
      { "balance" => 3, "days" => 0 }
    when "double_approval"
      { "balance" => 4, "days" => 2 }
    when "partial_commit_rollback"
      { "balance" => 5 }
    when "retry_duplication"
      { "tenant_id" => 1, "idempotency_key" => "key-123", "payload" => "same-payload" }
    when "toctou_race"
      { "balance" => 1, "days1" => 1, "days2" => 1 }
    else
      raise ArgumentError, "unsupported scenario #{scenario.inspect}"
    end
  end

  def seed!(scenario, values = {})
    defaults = default_seed_values(scenario)
    v = defaults.merge(values || {})

    Member.create!(id: 1, tenant_id: 1, role: "member", department: "eng", name: "Owner")
    Member.create!(id: 2, tenant_id: 1, role: v.fetch("actor_role", "member"),
                   department: v.fetch("actor_department", "eng"), name: "Actor")
    Member.create!(id: 3, tenant_id: 1, role: "manager", department: "eng", name: "Manager")

    case scenario
    when "authorization_omission"
      Account.create!(id: 1, tenant_id: 1, balance: Integer(v.fetch("balance")))
      LeaveRequest.create!(id: 1, tenant_id: 1, account_id: 1, requester_id: 1,
                           days: Integer(v.fetch("days")), status: "pending")
    when "tenant_boundary"
      TenantRecord.create!(id: 1, tenant_id: v["record1_tenant_id"], body: v.fetch("record1_body"),
                           version: Integer(v.fetch("record1_version")))
      TenantRecord.create!(id: 2, tenant_id: v["record2_tenant_id"], body: v.fetch("record2_body"),
                           version: Integer(v.fetch("record2_version")))
    when "boundary_value"
      Account.create!(id: 1, tenant_id: 1, balance: Integer(v.fetch("balance")))
      LeaveRequest.create!(id: 1, tenant_id: 1, account_id: 1, requester_id: 1,
                           days: Integer(v.fetch("days")), status: "pending")
      LeaveRequest.create!(id: 2, tenant_id: 1, account_id: 1, requester_id: 1,
                           days: 3, status: "pending")
    when "double_approval"
      Account.create!(id: 1, tenant_id: 1, balance: Integer(v.fetch("balance")))
      LeaveRequest.create!(id: 1, tenant_id: 1, account_id: 1, requester_id: 1,
                           days: Integer(v.fetch("days")), status: "pending")
    when "partial_commit_rollback"
      Account.create!(id: 1, tenant_id: 1, balance: Integer(v.fetch("balance")))
    when "retry_duplication"
      # No rows are pre-seeded; the duplicated retry actions create them.
    when "toctou_race"
      Account.create!(id: 1, tenant_id: 1, balance: Integer(v.fetch("balance")))
      LeaveRequest.create!(id: 1, tenant_id: 1, account_id: 1, requester_id: 1,
                           days: Integer(v.fetch("days1")), status: "pending")
      LeaveRequest.create!(id: 2, tenant_id: 1, account_id: 1, requester_id: 1,
                           days: Integer(v.fetch("days2")), status: "pending")
    end
    defaults
  end

  def authorized_to_approve?(actor, owner)
    return false if actor.id == owner.id

    actor.role == "admin" ||
      (actor.role == "manager" && owner.role == "member" && actor.department == owner.department)
  end

  def approve_leave(scenario:, mode:, action:, state:)
    actor_id = Integer(action.fetch("actor_id"))
    request_id = Integer(action.fetch("request_id"))
    actor = Member.find(actor_id)
    request = LeaveRequest.find(request_id)
    owner = Member.find(request.requester_id)

    state["last_request_id"] = request.id
    authorized = authorized_to_approve?(actor, owner)
    if !authorized && !(scenario == "authorization_omission" && mode == "buggy")
      state["unauthorized_attempts"] += 1
      return { "status" => "forbidden", "allowed" => false, "debited" => false }
    end
    state["unauthorized_attempts"] += 1 unless authorized

    result = nil
    Base.transaction do
      request.lock!
      account = Account.lock.find(request.account_id)
      if request.approved_by_id && !(scenario == "double_approval" && mode == "buggy")
        result = { "status" => "replayed", "allowed" => true, "debited" => false,
                   "request_id" => request.id, "approved_by_id" => request.approved_by_id }
        next
      end

      if request.days <= 0 && !(scenario == "boundary_value" && mode == "buggy")
        AuditEntry.create!(tenant_id: request.tenant_id, account_id: request.account_id,
                           event: "leave_approval_rejected", request_id: request.id)
        result = { "status" => "rejected", "allowed" => true, "debited" => false,
                   "reason" => "non_positive_days" }
        next
      end

      if account.balance < request.days
        AuditEntry.create!(tenant_id: request.tenant_id, account_id: request.account_id,
                           event: "leave_approval_rejected", request_id: request.id)
        result = { "status" => "rejected", "allowed" => true, "debited" => false,
                   "reason" => "insufficient_balance" }
        next
      end

      account.update!(balance: account.balance - request.days)
      request.update!(approved_by_id: actor.id, status: "approved")
      AuditEntry.create!(tenant_id: request.tenant_id, account_id: request.account_id,
                         event: "leave_approved", request_id: request.id)
      if !authorized && scenario == "authorization_omission" && mode == "buggy"
        state["unauthorized_approvals"] += 1
      end
      result = { "status" => "approved", "allowed" => true, "debited" => true,
                 "request_id" => request.id, "approved_by_id" => actor.id }
    end
    result
  end

  def update_tenant_record(scenario:, mode:, action:, state:)
    actor = Member.find(Integer(action.fetch("actor_id")))
    record = TenantRecord.find(Integer(action.fetch("record_id")))
    allowed = if scenario == "tenant_boundary" && mode == "buggy"
      true
    else
      !(record.tenant_id.nil? || record.tenant_id != actor.tenant_id)
    end
    unless allowed
      state["tenant_boundary_denials"] += 1
      return { "status" => "forbidden", "allowed" => false }
    end
    record.update!(body: action.fetch("body"), version: record.version + 1)
    { "status" => "ok", "allowed" => true }
  end

  def write_request_and_audit(action:, state:)
    days = Integer(action.fetch("days"))
    inject_failure = action["inject_failure"] == true
    raised = nil
    if state.fetch("mode") == "buggy" && state.fetch("scenario") == "partial_commit_rollback"
      request = LeaveRequest.create!(tenant_id: 1, account_id: 1, requester_id: 1,
                                     days: days, status: "pending")
      AuditEntry.create!(tenant_id: 1, account_id: 1, event: "leave_requested", request_id: request.id)
      if inject_failure
        raised = "injected transaction failure"
        state["injected_failure_seen"] = true
      end
      return { "status" => raised ? "error" : "ok", "raised" => raised }
    end

    begin
      request = nil
      Base.transaction do
        request = LeaveRequest.create!(tenant_id: 1, account_id: 1, requester_id: 1,
                                       days: days, status: "pending")
        AuditEntry.create!(tenant_id: 1, account_id: 1, event: "leave_requested", request_id: request.id)
        raise "injected transaction failure" if inject_failure
      end
      { "status" => "ok", "raised" => nil, "request_id" => request.id }
    rescue RuntimeError => error
      state["injected_failure_seen"] = true if inject_failure
      { "status" => "error", "raised" => error.message }
    end
  end

  def idempotent_write(scenario:, mode:, action:, state:)
    tenant_id = Integer(action.fetch("tenant_id"))
    idempotency_key = action.fetch("idempotency_key").to_s
    payload = action.fetch("payload").to_s
    result = nil
    Base.transaction do
      existing = if scenario == "retry_duplication" && mode == "buggy"
        nil
      else
        IdempotentWrite.lock.where(tenant_id: tenant_id, idempotency_key: idempotency_key).first
      end
      if existing
        result = { "status" => "replayed", "wrote" => false, "id" => existing.id, "writes" => existing.writes }
        next
      end
      record = IdempotentWrite.create!(tenant_id: tenant_id, idempotency_key: idempotency_key,
                                       payload: payload, writes: 1)
      AuditEntry.create!(tenant_id: tenant_id, account_id: 0, event: "idempotent_written", request_id: nil)
      result = { "status" => "created", "wrote" => true, "id" => record.id, "writes" => record.writes }
    end
    result
  end

  def read_check(scenario:, action:, state:)
    worker = Integer(action.fetch("worker")).to_s
    actor = Member.find(Integer(action.fetch("actor_id")))
    request = LeaveRequest.find(Integer(action.fetch("request_id")))
    owner = Member.find(request.requester_id)
    unless authorized_to_approve?(actor, owner)
      return { "status" => "forbidden", "allowed" => false }
    end
    account = Account.find(request.account_id)
    if request.approved_by_id
      return { "status" => "replayed", "allowed" => true, "observed_balance" => account.balance }
    end
    if account.balance < request.days
      return { "status" => "rejected", "allowed" => true, "observed_balance" => account.balance }
    end

    state.fetch("worker_reads")[worker] = {
      "request_id" => request.id,
      "actor_id" => actor.id,
      "observed_balance" => account.balance
    }
    { "status" => "read_ok", "allowed" => true, "observed_balance" => account.balance }
  rescue KeyError
    { "status" => "forbidden", "allowed" => false }
  end

  def commit_approve(scenario:, mode:, action:, state:)
    worker = Integer(action.fetch("worker")).to_s
    actor_id = Integer(action.fetch("actor_id"))
    request_id = Integer(action.fetch("request_id"))
    snapshot = state.fetch("worker_reads").delete(worker)
    unless snapshot && snapshot["actor_id"] == actor_id && snapshot["request_id"] == request_id
      return { "status" => "stale_read", "allowed" => false, "debited" => false }
    end

    actor = Member.find(actor_id)
    state["last_request_id"] = snapshot["request_id"]
    result = nil
    Base.transaction do
      request = LeaveRequest.lock.find(snapshot["request_id"])
      account = Account.lock.find(request.account_id)
      if request.approved_by_id
        result = { "status" => "replayed", "allowed" => true, "debited" => false,
                   "request_id" => request.id, "approved_by_id" => request.approved_by_id }
        next
      end

      if mode == "fixed"
        if account.balance < request.days
          AuditEntry.create!(tenant_id: request.tenant_id, account_id: request.account_id,
                             event: "leave_approval_rejected", request_id: request.id)
          result = { "status" => "rejected", "allowed" => true, "debited" => false,
                     "reason" => "insufficient_balance" }
          next
        end
      elsif scenario == "toctou_race" && snapshot["observed_balance"] < request.days
        result = { "status" => "rejected", "allowed" => true, "debited" => false,
                   "reason" => "stale_insufficient_balance" }
        next
      end

      account.update!(balance: account.balance - request.days)
      request.update!(approved_by_id: actor.id, status: "approved")
      AuditEntry.create!(tenant_id: request.tenant_id, account_id: request.account_id,
                         event: "leave_approved", request_id: request.id)
      result = { "status" => "approved", "allowed" => true, "debited" => true,
                 "request_id" => request.id, "approved_by_id" => actor.id }
    end
    result
  end

  def apply_action(scenario:, mode:, action:, state:)
    raise ArgumentError, "action must be an object" unless action.is_a?(Hash)

    case action.fetch("type")
    when "noop"
      { "status" => "ok" }
    when "approve_leave"
      approve_leave(scenario: scenario, mode: mode, action: action, state: state)
    when "update_tenant_record"
      update_tenant_record(scenario: scenario, mode: mode, action: action, state: state)
    when "write_request_and_audit"
      write_request_and_audit(action: action, state: state)
    when "idempotent_write"
      idempotent_write(scenario: scenario, mode: mode, action: action, state: state)
    when "read_check"
      read_check(scenario: scenario, action: action, state: state)
    when "commit_approve"
      commit_approve(scenario: scenario, mode: mode, action: action, state: state)
    else
      raise ArgumentError, "unsupported action type #{action['type'].inspect}"
    end
  end

  def snapshot_records
    TenantRecord.order(:id).each_with_object({}) do |record, out|
      out[record.id.to_s] = {
        "tenant_id" => record.tenant_id,
        "body" => record.body,
        "version" => record.version
      }
    end
  end

  def observations(scenario:, state:)
    last = state["last_meaningful_result"] || {}
    case scenario
    when "authorization_omission"
      request = LeaveRequest.find_by(id: 1)
      account = Account.find_by(id: 1)
      {
        "last_result" => last,
        "balance" => account&.balance,
        "approved_by_id" => request&.approved_by_id,
        "request_status" => request&.status,
        "audit_count" => AuditEntry.count
      }
    when "tenant_boundary"
      {
        "last_result" => last,
        "records" => snapshot_records
      }
    when "boundary_value"
      request_id = state["last_request_id"] || 1
      request = LeaveRequest.find_by(id: request_id)
      account = Account.find_by(id: 1)
      {
        "last_result" => last,
        "request_id" => request_id,
        "balance" => account&.balance,
        "approved_by_id" => request&.approved_by_id,
        "approved_audit_count" => AuditEntry.where(event: "leave_approved", request_id: request_id).count
      }
    when "double_approval"
      request = LeaveRequest.find_by(id: 1)
      account = Account.find_by(id: 1)
      {
        "last_result" => last,
        "balance" => account&.balance,
        "approved_by_id" => request&.approved_by_id,
        "approved_audit_count" => AuditEntry.where(event: "leave_approved", request_id: 1).count
      }
    when "partial_commit_rollback"
      {
        "last_result" => last,
        "request_count" => LeaveRequest.count,
        "audit_count" => AuditEntry.count
      }
    when "retry_duplication"
      {
        "last_result" => last,
        "row_count" => IdempotentWrite.count,
        "audit_count" => AuditEntry.where(event: "idempotent_written").count
      }
    when "toctou_race"
      account = Account.find_by(id: 1)
      {
        "last_result" => last,
        "balance" => account&.balance,
        "approved_count" => LeaveRequest.where.not(approved_by_id: nil).count,
        "approved_audit_count" => AuditEntry.where(event: "leave_approved").count
      }
    else
      raise ArgumentError, "unsupported scenario #{scenario.inspect}"
    end
  end

  def violation_signature(scenario:, mode:, state:, seed_values:)
    case scenario
    when "authorization_omission"
      if state.fetch("unauthorized_approvals").positive?
        "defect_regression:authorization_omission:unauthorized_approval"
      end
    when "tenant_boundary"
      foreign = TenantRecord.find_by(id: 1)
      expected = {
        "tenant_id" => seed_values["record1_tenant_id"],
        "body" => seed_values["record1_body"],
        "version" => Integer(seed_values["record1_version"])
      }
      actual = foreign && {
        "tenant_id" => foreign.tenant_id, "body" => foreign.body, "version" => foreign.version
      }
      if actual != expected
        "defect_regression:tenant_boundary:cross_tenant_update"
      end
    when "boundary_value"
      approved = AuditEntry.where(event: "leave_approved", request_id: 1).count
      if approved.positive? && Integer(seed_values["days"]) <= 0
        "defect_regression:boundary_value:nonpositive_days_approved"
      end
    when "double_approval"
      approvals = AuditEntry.where(event: "leave_approved", request_id: 1).count
      if approvals > 1
        "defect_regression:double_approval:duplicate_debit"
      end
    when "partial_commit_rollback"
      if state["rollback_leak"]
        "defect_regression:partial_commit_rollback:partial_rows_persisted"
      end
    when "retry_duplication"
      rows = IdempotentWrite.count
      audits = AuditEntry.where(event: "idempotent_written").count
      distinct_keys = IdempotentWrite.distinct.pluck(:tenant_id, :idempotency_key).size
      if rows > distinct_keys || audits > distinct_keys
        "defect_regression:retry_duplication:duplicate_idempotency_write"
      end
    when "toctou_race"
      account = Account.find_by(id: 1)
      approved_days = LeaveRequest.where.not(approved_by_id: nil).sum(:days)
      if account.nil? || account.balance.negative? || approved_days > Integer(seed_values["balance"])
        "defect_regression:toctou_race:balance_overdrawn"
      end
    end
  end

  def replay(scenario:, actions:, mode:, seed_values: nil)
    raise ArgumentError, "unknown scenario #{scenario.inspect}" unless SCENARIOS.include?(scenario)
    raise ArgumentError, "unknown mode #{mode.inspect}" unless MODES.include?(mode)
    raise ArgumentError, "actions must be an array" unless actions.is_a?(Array)
    raise ArgumentError, "actions must not be empty" if actions.empty?

    ensure_schema!
    reset_data!
    seeded = seed!(scenario, seed_values || {})
    values = seeded.merge(seed_values || {})
    state = {
      "scenario" => scenario,
      "mode" => mode,
      "results" => [],
      "last_meaningful_result" => nil,
      "last_request_id" => nil,
      "worker_reads" => {},
      "unauthorized_attempts" => 0,
      "unauthorized_approvals" => 0,
      "tenant_boundary_denials" => 0,
      "injected_failure_seen" => false
    }
    executed = 0
    abnormal = nil
    actions.each do |action|
      begin
        rollback = action["type"] == "write_request_and_audit" && action["inject_failure"] == true
        before = [LeaveRequest.count, AuditEntry.count] if rollback
        result = apply_action(scenario: scenario, mode: mode, action: action, state: state)
        if rollback && before != [LeaveRequest.count, AuditEntry.count]
          state["rollback_leak"] = true
        end
        state.fetch("results") << result
        state["last_meaningful_result"] = result unless action["type"] == "noop"
        executed += 1
      rescue StandardError => error
        abnormal = { "error_class" => error.class.name, "error" => error.message }
        state.fetch("results") << { "status" => "error", "error_class" => error.class.name,
                                    "error" => error.message }
        state["last_meaningful_result"] = state.fetch("results").last
        break
      end
    end

    signature = abnormal ? nil : violation_signature(scenario: scenario, mode: mode, state: state, seed_values: values)
    {
      "scenario" => scenario,
      "mode" => mode,
      "status" => abnormal ? "error" : (signature ? "violation" : "safe"),
      "violation_signature" => signature,
      "executed_steps" => executed,
      "actions" => actions,
      "observations" => observations(scenario: scenario, state: state),
      "action_results" => state.fetch("results"),
      "abnormal" => abnormal
    }
  end

  def observations_match?(observed, expected)
    return false unless observed.is_a?(Hash) && expected.is_a?(Hash)

    expected.all? do |key, value|
      observed.key?(key) &&
        (value.is_a?(Hash) ? observations_match?(observed[key], value) : observed[key] == value)
    end
  end

  # Independent fixed-mode property check used by the seeded PBT runner.
  def pbt_case_failure(scenario, mode, trial)
    case scenario
    when "authorization_omission"
      result = replay(scenario: scenario, mode: mode, seed_values: {
                        "balance" => trial.fetch("balance"),
                        "days" => trial.fetch("days"),
                        "actor_role" => trial.fetch("actor_role"),
                        "actor_department" => trial.fetch("actor_department")
                      }, actions: [{ "type" => "approve_leave", "actor_id" => 2, "request_id" => 1 }])
      expected_authorized = trial.fetch("actor_role") == "admin" ||
        (trial.fetch("actor_role") == "manager" && trial.fetch("actor_department") == "eng")
      obs = result.fetch("observations")
      if !expected_authorized
        return "unauthorized approver was not forbidden" unless obs["last_result"]["status"] == "forbidden" &&
          obs["last_result"]["allowed"] == false
        return "unauthorized approver changed balance" unless obs["balance"] == trial.fetch("balance")
        return "unauthorized approver changed request" unless obs["approved_by_id"].nil? && obs["request_status"] == "pending"
        return "unauthorized approver wrote approval" unless obs["audit_count"].zero?
      elsif trial.fetch("days") <= trial.fetch("balance")
        return "authorized approver was not approved" unless obs["last_result"]["status"] == "approved"
        return "authorized approver did not debit" unless obs["last_result"]["debited"] == true
      else
        return "over-balance approval was not rejected" unless obs["last_result"]["status"] == "rejected" &&
          obs["balance"] == trial.fetch("balance") && obs["approved_by_id"].nil?
      end
      nil
    when "tenant_boundary"
      result = replay(scenario: scenario, mode: mode, seed_values: {
                        "record1_tenant_id" => trial.fetch("record_tenant_id"),
                        "record1_body" => "foreign-body",
                        "record1_version" => 4,
                        "record2_tenant_id" => 1,
                        "record2_body" => "own-body",
                        "record2_version" => 0
                      }, actions: [{ "type" => "update_tenant_record", "actor_id" => 1,
                                     "record_id" => 1, "body" => trial.fetch("body") }])
      obs = result.fetch("observations")
      record = obs.dig("records", "1")
      allowed = trial.fetch("record_tenant_id") == 1
      if allowed
        return "own tenant update failed" unless obs["last_result"]["status"] == "ok" &&
          record["body"] == trial.fetch("body") && record["version"] == 5
      else
        return "foreign/null tenant update allowed" unless obs["last_result"]["status"] == "forbidden" &&
          record["body"] == "foreign-body" && record["version"] == 4
      end
      nil
    when "boundary_value"
      result = replay(scenario: scenario, mode: mode, seed_values: {
                        "balance" => trial.fetch("balance"), "days" => trial.fetch("days")
                      }, actions: [{ "type" => "approve_leave", "actor_id" => 3, "request_id" => 1 }])
      obs = result.fetch("observations")
      balance = trial.fetch("balance")
      days = trial.fetch("days")
      allowed = days.positive? && days <= balance
      if allowed
        return "exact/in-range approval failed" unless obs["last_result"]["status"] == "approved" &&
          obs["balance"] == balance - days && obs["approved_audit_count"] == 1
      else
        return "invalid boundary approval accepted" unless obs["last_result"]["status"] == "rejected" &&
          obs["last_result"]["debited"] == false && obs["balance"] == balance &&
          obs["approved_audit_count"].zero?
      end
      nil
    when "double_approval"
      result = replay(scenario: scenario, mode: mode, seed_values: {
                        "balance" => trial.fetch("balance"), "days" => trial.fetch("days")
                      }, actions: [
                        { "type" => "approve_leave", "actor_id" => 3, "request_id" => 1 },
                        { "type" => "approve_leave", "actor_id" => 3, "request_id" => 1 }
                      ])
      obs = result.fetch("observations")
      balance = trial.fetch("balance")
      days = trial.fetch("days")
      if days <= balance
        return "second approval was not replayed" unless obs["last_result"]["status"] == "replayed" &&
          obs["last_result"]["debited"] == false
        return "double approval debited twice" unless obs["balance"] == balance - days && obs["approved_audit_count"] == 1
      else
        return "over-balance approval was not rejected" unless obs["last_result"]["status"] == "rejected" &&
          obs["balance"] == balance && obs["approved_audit_count"].zero?
      end
      nil
    when "partial_commit_rollback"
      inject = trial.fetch("inject_failure")
      result = replay(scenario: scenario, mode: mode, seed_values: { "balance" => 5 },
                      actions: [{ "type" => "write_request_and_audit", "days" => trial.fetch("days"),
                                  "inject_failure" => inject }])
      obs = result.fetch("observations")
      if inject
        return "failure did not raise" unless obs["last_result"]["status"] == "error" && obs["last_result"]["raised"]
        return "partial rows persisted" unless obs["request_count"].zero? && obs["audit_count"].zero?
      else
        return "control commit incomplete" unless obs["last_result"]["status"] == "ok" &&
          obs["request_count"] == 1 && obs["audit_count"] == 1
      end
      nil
    when "retry_duplication"
      action = { "type" => "idempotent_write", "tenant_id" => trial.fetch("tenant_id"),
                 "idempotency_key" => trial.fetch("idempotency_key"), "payload" => trial.fetch("payload") }
      result = replay(scenario: scenario, mode: mode, seed_values: {},
                      actions: [action, action])
      obs = result.fetch("observations")
      return "duplicate retry was not replayed" unless obs["last_result"]["status"] == "replayed" &&
        obs["last_result"]["wrote"] == false
      return "duplicate retry wrote more than one row" unless obs["row_count"] == 1
      return "duplicate retry wrote more than one audit" unless obs["audit_count"] == 1
      nil
    when "toctou_race"
      balance = trial.fetch("balance")
      d1 = trial.fetch("days1")
      d2 = trial.fetch("days2")
      result = replay(scenario: scenario, mode: mode, seed_values: {
                        "balance" => balance, "days1" => d1, "days2" => d2
                      }, actions: [
                        { "type" => "read_check", "worker" => 0, "actor_id" => 3, "request_id" => 1 },
                        { "type" => "read_check", "worker" => 1, "actor_id" => 3, "request_id" => 2 },
                        { "type" => "commit_approve", "worker" => 0, "actor_id" => 3, "request_id" => 1 },
                        { "type" => "commit_approve", "worker" => 1, "actor_id" => 3, "request_id" => 2 }
                      ])
      obs = result.fetch("observations")
      approved_days = LeaveRequest.where.not(approved_by_id: nil).sum(:days)
      return "balance became negative" if obs["balance"].negative?
      return "approved days exceeded balance" if approved_days > balance
      return "balance mismatch with approved days" unless obs["balance"] == balance - approved_days
      return "approved audit mismatch" unless obs["approved_audit_count"] == obs["approved_count"]
      nil
    else
      raise ArgumentError, "unsupported scenario #{scenario.inspect}"
    end
  end

  def run_pbt(scenario:, mode:, seed: 20261215, trials: 120)
    raise ArgumentError, "unsupported scenario #{scenario.inspect}" unless SCENARIOS.include?(scenario)
    raise ArgumentError, "unknown mode #{mode.inspect}" unless MODES.include?(mode)
    raise ArgumentError, "trials must be >= 100" unless trials.is_a?(Integer) && trials >= 100

    rng = Random.new(seed)
    failures = []
    passed = 0
    trials.times do |index|
      trial = pbt_trial(scenario, rng, index)
      failure = begin
        pbt_case_failure(scenario, mode, trial)
      rescue StandardError => error
        "exception #{error.class}: #{error.message}"
      end
      if failure
        failures << { "index" => index, "trial" => trial, "failure" => failure }
      else
        passed += 1
      end
    end
    {
      "scenario" => scenario,
      "mode" => mode,
      "seed" => seed,
      "trials" => trials,
      "passed" => passed,
      "failed" => failures.length,
      "failures" => failures.first(5)
    }
  end

  def pbt_trial(scenario, rng, index)
    roles = %w[member manager admin]
    departments = %w[eng hr]
    case scenario
    when "authorization_omission"
      {
        "actor_id" => 2,
        "actor_role" => roles[index % roles.length],
        "actor_department" => departments[rng.rand(departments.length)],
        "balance" => rng.rand(0..3),
        "days" => rng.rand(1..3)
      }
    when "tenant_boundary"
      {
        "record_tenant_id" => [nil, 1, 2][index % 3],
        "body" => "body-#{index}"
      }
    when "boundary_value"
      { "balance" => rng.rand(0..10), "days" => rng.rand(-2..12) }
    when "double_approval"
      {
        "balance" => rng.rand(1..10),
        "days" => rng.rand(1..5)
      }
    when "partial_commit_rollback"
      { "days" => rng.rand(0..5), "inject_failure" => index.even? }
    when "retry_duplication"
      {
        "tenant_id" => index % 2,
        "idempotency_key" => "key-#{index}",
        "payload" => "payload-#{index}"
      }
    when "toctou_race"
      balance = rng.rand(1..5)
      { "balance" => balance, "days1" => rng.rand(1..(balance + 2)), "days2" => rng.rand(1..(balance + 2)) }
    else
      raise ArgumentError, "unsupported scenario #{scenario.inspect}"
    end
  end
end
