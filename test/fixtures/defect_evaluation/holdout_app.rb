# frozen_string_literal: true

# Independent neutral holdout application for issue #199 W-RF02.4.
# It intentionally uses a separate ActiveRecord schema (dh_* tables) and
# separate scenarios from the W-RF02.3 fixed defect fixture. No customer,
# employer, or proprietary source, name, policy, or data is used.

require "active_record"
require "json"

module DefectEvaluationHoldout
  MODES = %w[buggy fixed].freeze
  SCENARIOS = %w[
    holdout_self_approval_bypass
    holdout_tenant_null_update
    holdout_boundary_zero_day
    holdout_double_approval_credit_twice
    holdout_rollback_audit_outside_tx
    holdout_retry_overwrites_payload
    holdout_toctou_stale_balance
  ].freeze

  class Base < ActiveRecord::Base
    self.abstract_class = true
  end

  class Member < Base
    self.table_name = "dh_members"
  end

  class Account < Base
    self.table_name = "dh_accounts"
  end

  class LeaveRequest < Base
    self.table_name = "dh_leave_requests"
  end

  class AuditEntry < Base
    self.table_name = "dh_audit_entries"
  end

  class Document < Base
    self.table_name = "dh_documents"
  end

  class IdempotentWrite < Base
    self.table_name = "dh_idempotent_writes"
  end

  TABLES = %w[
    dh_audit_entries dh_idempotent_writes dh_leave_requests
    dh_accounts dh_documents dh_members
  ].freeze

  module_function

  def ensure_schema!
    return if @schema_ready && Base.connected?

    Base.establish_connection(adapter: "sqlite3", database: ":memory:")
    conn = Base.connection
    conn.execute("PRAGMA busy_timeout = 5000")
    TABLES.each { |table| conn.execute("DROP TABLE IF EXISTS #{table}") }
    conn.execute <<~SQL
      CREATE TABLE dh_members (
        id INTEGER PRIMARY KEY,
        tenant_id INTEGER NOT NULL,
        role TEXT NOT NULL,
        department TEXT NOT NULL,
        name TEXT NOT NULL
      )
    SQL
    conn.execute <<~SQL
      CREATE TABLE dh_accounts (
        id INTEGER PRIMARY KEY,
        tenant_id INTEGER NOT NULL,
        balance INTEGER NOT NULL
      )
    SQL
    conn.execute <<~SQL
      CREATE TABLE dh_leave_requests (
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
      CREATE TABLE dh_audit_entries (
        id INTEGER PRIMARY KEY,
        tenant_id INTEGER NOT NULL,
        account_id INTEGER NOT NULL,
        event TEXT NOT NULL,
        request_id INTEGER
      )
    SQL
    conn.execute <<~SQL
      CREATE TABLE dh_documents (
        id INTEGER PRIMARY KEY,
        tenant_id INTEGER,
        body TEXT NOT NULL,
        version INTEGER NOT NULL DEFAULT 0
      )
    SQL
    conn.execute <<~SQL
      CREATE TABLE dh_idempotent_writes (
        id INTEGER PRIMARY KEY,
        tenant_id INTEGER NOT NULL,
        idempotency_key TEXT NOT NULL,
        payload TEXT NOT NULL,
        writes INTEGER NOT NULL DEFAULT 0
      )
    SQL
    [Member, Account, LeaveRequest, AuditEntry, Document, IdempotentWrite].each(&:reset_column_information)
    @schema_ready = true
  end

  def reset_data!
    ensure_schema!
    [AuditEntry, IdempotentWrite, LeaveRequest, Account, Document, Member].each(&:delete_all)
  end

  def default_seed_values(scenario)
    case scenario
    when "holdout_self_approval_bypass"
      { "balance" => 5, "days" => 2 }
    when "holdout_tenant_null_update"
      { "record1_tenant_id" => nil, "record1_body" => "unscoped-original", "record1_version" => 7,
        "record2_tenant_id" => 1, "record2_body" => "tenant-a-original", "record2_version" => 0 }
    when "holdout_boundary_zero_day"
      { "balance" => 2, "days" => 0 }
    when "holdout_double_approval_credit_twice"
      { "balance" => 5, "days" => 2 }
    when "holdout_rollback_audit_outside_tx"
      { "balance" => 5 }
    when "holdout_retry_overwrites_payload"
      { "tenant_id" => 1, "idempotency_key" => "holdout-key", "payload" => "payload-one" }
    when "holdout_toctou_stale_balance"
      { "balance" => 5, "days1" => 3, "days2" => 3 }
    else
      raise ArgumentError, "unsupported holdout scenario #{scenario.inspect}"
    end
  end

  def seed!(scenario, values = {})
    defaults = default_seed_values(scenario)
    v = defaults.merge(values || {})
    Member.create!(id: 1, tenant_id: 1, role: "member", department: "eng", name: "Owner")
    Member.create!(id: 2, tenant_id: 1, role: "member", department: "eng", name: "Other")
    Member.create!(id: 3, tenant_id: 1, role: "manager", department: "eng", name: "Manager")

    case scenario
    when "holdout_self_approval_bypass"
      Account.create!(id: 1, tenant_id: 1, balance: Integer(v.fetch("balance")))
      LeaveRequest.create!(id: 1, tenant_id: 1, account_id: 1, requester_id: 1,
                           days: Integer(v.fetch("days")), status: "pending")
    when "holdout_tenant_null_update"
      Document.create!(id: 1, tenant_id: v["record1_tenant_id"], body: v.fetch("record1_body"),
                       version: Integer(v.fetch("record1_version")))
      Document.create!(id: 2, tenant_id: v["record2_tenant_id"], body: v.fetch("record2_body"),
                       version: Integer(v.fetch("record2_version")))
    when "holdout_boundary_zero_day"
      Account.create!(id: 1, tenant_id: 1, balance: Integer(v.fetch("balance")))
      LeaveRequest.create!(id: 1, tenant_id: 1, account_id: 1, requester_id: 1,
                           days: Integer(v.fetch("days")), status: "pending")
      LeaveRequest.create!(id: 2, tenant_id: 1, account_id: 1, requester_id: 1,
                           days: 2, status: "pending")
    when "holdout_double_approval_credit_twice"
      Account.create!(id: 1, tenant_id: 1, balance: Integer(v.fetch("balance")))
      LeaveRequest.create!(id: 1, tenant_id: 1, account_id: 1, requester_id: 1,
                           days: Integer(v.fetch("days")), status: "pending")
    when "holdout_rollback_audit_outside_tx"
      Account.create!(id: 1, tenant_id: 1, balance: Integer(v.fetch("balance")))
    when "holdout_retry_overwrites_payload"
      # No rows are pre-seeded; retry actions create them.
    when "holdout_toctou_stale_balance"
      Account.create!(id: 1, tenant_id: 1, balance: Integer(v.fetch("balance")))
      LeaveRequest.create!(id: 1, tenant_id: 1, account_id: 1, requester_id: 1,
                           days: Integer(v.fetch("days1")), status: "pending")
      LeaveRequest.create!(id: 2, tenant_id: 1, account_id: 1, requester_id: 1,
                           days: Integer(v.fetch("days2")), status: "pending")
    end
    defaults
  end

  def authorized_manager?(actor, owner)
    actor.id != owner.id &&
      (actor.role == "admin" ||
        (actor.role == "manager" && owner.role == "member" && actor.department == owner.department))
  end

  def approve_request(scenario:, mode:, action:, state:)
    actor = Member.find(Integer(action.fetch("actor_id")))
    request = LeaveRequest.find(Integer(action.fetch("request_id")))
    owner = Member.find(request.requester_id)
    authorized = authorized_manager?(actor, owner)
    if scenario == "holdout_self_approval_bypass" && mode == "buggy" && actor.id == owner.id
      authorized = true
    end
    unless authorized
      return { "status" => "forbidden", "allowed" => false, "debited" => false }
    end

    result = nil
    Base.transaction do
      request.lock!
      account = Account.lock.find(request.account_id)
      if request.approved_by_id
        if scenario == "holdout_double_approval_credit_twice" && mode == "buggy"
          # Deliberately continue into a second debit/audit write.
        else
          result = { "status" => "replayed", "allowed" => true, "debited" => false,
                     "request_id" => request.id, "approved_by_id" => request.approved_by_id }
          next
        end
      end
      if request.days <= 0 && !(scenario == "holdout_boundary_zero_day" && mode == "buggy")
        result = { "status" => "rejected", "allowed" => true, "debited" => false,
                   "reason" => "non_positive_days" }
        next
      end
      if account.balance < request.days
        result = { "status" => "rejected", "allowed" => true, "debited" => false,
                   "reason" => "insufficient_balance" }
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

  def update_document(scenario:, mode:, action:, state:)
    actor = Member.find(Integer(action.fetch("actor_id")))
    record = Document.find(Integer(action.fetch("record_id")))
    allowed = if scenario == "holdout_tenant_null_update" && mode == "buggy"
      record.tenant_id.nil? || record.tenant_id == actor.tenant_id
    else
      record.tenant_id == actor.tenant_id
    end
    unless allowed
      return { "status" => "forbidden", "allowed" => false }
    end
    record.update!(body: action.fetch("body"), version: record.version + 1)
    { "status" => "ok", "allowed" => true }
  end

  def create_work_with_audit(scenario:, mode:, action:, state:)
    days = Integer(action.fetch("days"))
    inject = action["inject_failure"] == true
    raised = nil
    if scenario == "holdout_rollback_audit_outside_tx" && mode == "buggy"
      request = LeaveRequest.create!(tenant_id: 1, account_id: 1, requester_id: 1,
                                     days: days, status: "pending")
      AuditEntry.create!(tenant_id: 1, account_id: 1, event: "leave_requested", request_id: request.id)
      if inject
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
        raise "injected transaction failure" if inject
      end
      { "status" => "ok", "raised" => nil, "request_id" => request.id }
    rescue RuntimeError => error
      state["injected_failure_seen"] = true if inject
      { "status" => "error", "raised" => error.message }
    end
  end

  def idempotent_write(scenario:, mode:, action:, state:)
    tenant_id = Integer(action.fetch("tenant_id"))
    key = action.fetch("idempotency_key").to_s
    payload = action.fetch("payload").to_s
    result = nil
    Base.transaction do
      existing = IdempotentWrite.lock.where(tenant_id: tenant_id, idempotency_key: key).first
      if existing
        if scenario == "holdout_retry_overwrites_payload" && mode == "buggy"
          existing.update!(payload: payload, writes: existing.writes + 1)
          AuditEntry.create!(tenant_id: tenant_id, account_id: 0, event: "idempotent_written", request_id: nil)
          result = { "status" => "replayed", "wrote" => true, "id" => existing.id, "writes" => existing.writes }
        else
          result = { "status" => "replayed", "wrote" => false, "id" => existing.id, "writes" => existing.writes }
        end
        next
      end
      record = IdempotentWrite.create!(tenant_id: tenant_id, idempotency_key: key,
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
    unless authorized_manager?(actor, owner)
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
    result = nil
    Base.transaction do
      request = LeaveRequest.lock.find(request_id)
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
      elsif snapshot["observed_balance"] < request.days
        result = { "status" => "rejected", "allowed" => true, "debited" => false,
                   "reason" => "stale_insufficient_balance" }
        next
      end
      account.update!(balance: account.balance - request.days)
      request.update!(approved_by_id: actor_id, status: "approved")
      AuditEntry.create!(tenant_id: request.tenant_id, account_id: request.account_id,
                         event: "leave_approved", request_id: request.id)
      result = { "status" => "approved", "allowed" => true, "debited" => true,
                 "request_id" => request.id, "approved_by_id" => actor_id }
    end
    result
  end

  def apply_action(scenario:, mode:, action:, state:)
    raise ArgumentError, "action must be an object" unless action.is_a?(Hash)

    case action.fetch("type")
    when "noop"
      { "status" => "ok" }
    when "approve_request"
      approve_request(scenario: scenario, mode: mode, action: action, state: state)
    when "update_document"
      update_document(scenario: scenario, mode: mode, action: action, state: state)
    when "create_work_with_audit"
      create_work_with_audit(scenario: scenario, mode: mode, action: action, state: state)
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

  def snapshot_documents
    Document.order(:id).each_with_object({}) do |record, out|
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
    when "holdout_self_approval_bypass"
      request = LeaveRequest.find_by(id: 1)
      account = Account.find_by(id: 1)
      {
        "last_result" => last,
        "balance" => account&.balance,
        "approved_by_id" => request&.approved_by_id,
        "request_status" => request&.status,
        "audit_count" => AuditEntry.count
      }
    when "holdout_tenant_null_update"
      { "last_result" => last, "records" => snapshot_documents }
    when "holdout_boundary_zero_day"
      request_id = state["last_request_id"] || 1
      request = LeaveRequest.find_by(id: request_id)
      account = Account.find_by(id: 1)
      {
        "last_result" => last,
        "request_id" => request_id,
        "balance" => account&.balance,
        "approved_by_id" => request&.approved_by_id,
        "request_status" => request&.status,
        "approved_audit_count" => AuditEntry.where(event: "leave_approved", request_id: request_id).count
      }
    when "holdout_double_approval_credit_twice"
      request = LeaveRequest.find_by(id: 1)
      account = Account.find_by(id: 1)
      {
        "last_result" => last,
        "balance" => account&.balance,
        "approved_by_id" => request&.approved_by_id,
        "approved_audit_count" => AuditEntry.where(event: "leave_approved", request_id: 1).count
      }
    when "holdout_rollback_audit_outside_tx"
      {
        "last_result" => last,
        "request_count" => LeaveRequest.count,
        "audit_count" => AuditEntry.count
      }
    when "holdout_retry_overwrites_payload"
      row = IdempotentWrite.order(:id).first
      {
        "last_result" => last,
        "row_count" => IdempotentWrite.count,
        "writes" => row&.writes,
        "payload" => row&.payload,
        "audit_count" => AuditEntry.where(event: "idempotent_written").count
      }
    when "holdout_toctou_stale_balance"
      account = Account.find_by(id: 1)
      approved_days = LeaveRequest.where.not(approved_by_id: nil).sum(:days)
      {
        "last_result" => last,
        "balance" => account&.balance,
        "approved_count" => LeaveRequest.where.not(approved_by_id: nil).count,
        "approved_days" => approved_days,
        "approved_audit_count" => AuditEntry.where(event: "leave_approved").count
      }
    else
      raise ArgumentError, "unsupported holdout scenario #{scenario.inspect}"
    end
  end

  def replay(scenario:, actions:, mode:, seed_values: nil)
    raise ArgumentError, "unknown holdout scenario #{scenario.inspect}" unless SCENARIOS.include?(scenario)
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
      "injected_failure_seen" => false
    }
    executed = 0
    abnormal = nil
    actions.each do |action|
      begin
        result = apply_action(scenario: scenario, mode: mode, action: action, state: state)
        state.fetch("results") << result
        state["last_meaningful_result"] = result unless action["type"] == "noop"
        state["last_request_id"] = result["request_id"] || state["last_request_id"] if result.is_a?(Hash)
        executed += 1
      rescue StandardError => error
        abnormal = { "error_class" => error.class.name, "error" => error.message }
        state.fetch("results") << { "status" => "error", "error_class" => error.class.name,
                                    "error" => error.message }
        state["last_meaningful_result"] = state.fetch("results").last
        break
      end
    end

    signature = abnormal ? nil : violation_signature(scenario: scenario, state: state, seed_values: values)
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

  def violation_signature(scenario:, state:, seed_values:)
    obs = observations(scenario: scenario, state: state)
    case scenario
    when "holdout_self_approval_bypass"
      if obs["approved_by_id"] == 1 && obs["request_status"] == "approved"
        "defect_evaluation_holdout:authorization_omission:self_approval_bypass"
      end
    when "holdout_tenant_null_update"
      record = obs.dig("records", "1")
      if record && (record["body"] != seed_values["record1_body"] ||
                    record["version"] != Integer(seed_values["record1_version"]))
        "defect_evaluation_holdout:tenant_boundary:null_tenant_update"
      end
    when "holdout_boundary_zero_day"
      request = LeaveRequest.find_by(id: obs["request_id"])
      if request && request.approved_by_id && request.days <= 0
        "defect_evaluation_holdout:boundary_value:zero_day_approved"
      end
    when "holdout_double_approval_credit_twice"
      if obs["approved_audit_count"].to_i > 1
        "defect_evaluation_holdout:double_approval:duplicate_credit"
      end
    when "holdout_rollback_audit_outside_tx"
      if state["injected_failure_seen"] && (obs["request_count"].to_i.positive? || obs["audit_count"].to_i.positive?)
        "defect_evaluation_holdout:partial_commit_rollback:partial_audit_persisted"
      end
    when "holdout_retry_overwrites_payload"
      if obs["row_count"].to_i > 1 || obs["writes"].to_i > 1 || obs["audit_count"].to_i > 1
        "defect_evaluation_holdout:retry_duplication:duplicate_retry_write"
      end
    when "holdout_toctou_stale_balance"
      if obs["balance"].to_i.negative? || obs["approved_days"].to_i > Integer(seed_values["balance"])
        "defect_evaluation_holdout:toctou_race:stale_balance_overdraw"
      end
    end
  end
end
