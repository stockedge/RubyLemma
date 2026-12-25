# frozen_string_literal: true

# Neutral ActiveRecord + SQLite application used by Issue #37 RF37.W3.
# It is a repository-only synthetic fixture with three independently injected
# defect branches (buggy) and corrected branches (fixed). It contains no
# customer, employer, tenant, or proprietary data. The same minimized action
# sequences from RF37.W2 are replayed against real SQLite tables, and the
# saved initial/final database state is asserted by the independent RSpec
# regression.

require "active_record"

module RF37W3DbApp
  MODES = %w[buggy fixed].freeze
  SCENARIOS = %w[two_tenant_authorization double_approval toctou].freeze
  TABLES = %w[
    rf37_pending_reads rf37_approval_logs rf37_leave_requests
    rf37_accounts rf37_employees
  ].freeze
  DEFAULT_EMPLOYEES = [
    { "id" => 1, "tenant" => 1, "role" => "member" },
    { "id" => 2, "tenant" => 1, "role" => "manager" },
    { "id" => 3, "tenant" => 2, "role" => "member" },
    { "id" => 4, "tenant" => 2, "role" => "manager" }
  ].freeze

  class Base < ActiveRecord::Base
    self.abstract_class = true
  end

  class Employee < Base
    self.table_name = "rf37_employees"
  end

  class Account < Base
    self.table_name = "rf37_accounts"
  end

  class LeaveRequest < Base
    self.table_name = "rf37_leave_requests"
  end

  class ApprovalLog < Base
    self.table_name = "rf37_approval_logs"
  end

  class PendingRead < Base
    self.table_name = "rf37_pending_reads"
  end

  module_function

  def ensure_connection!
    return if Base.connected? && Base.connection.adapter_name == "SQLite"

    Base.establish_connection(adapter: "sqlite3", database: ":memory:")
    Base.connection.execute("PRAGMA busy_timeout = 5000")
  end

  def reset_schema!
    ensure_connection!
    connection = Base.connection
    TABLES.each { |table| connection.execute("DROP TABLE IF EXISTS #{table}") }
    connection.execute <<~SQL
      CREATE TABLE rf37_employees (
        id INTEGER PRIMARY KEY,
        tenant INTEGER NOT NULL,
        role TEXT NOT NULL
      )
    SQL
    connection.execute <<~SQL
      CREATE TABLE rf37_accounts (
        id INTEGER PRIMARY KEY,
        total INTEGER NOT NULL,
        used INTEGER NOT NULL DEFAULT 0
      )
    SQL
    connection.execute <<~SQL
      CREATE TABLE rf37_leave_requests (
        id INTEGER PRIMARY KEY,
        owner_id INTEGER NOT NULL,
        tenant INTEGER NOT NULL,
        days INTEGER NOT NULL,
        approved INTEGER NOT NULL DEFAULT 0,
        approvals INTEGER NOT NULL DEFAULT 0
      )
    SQL
    connection.execute <<~SQL
      CREATE TABLE rf37_approval_logs (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        actor_id INTEGER NOT NULL,
        request_id INTEGER NOT NULL,
        actor_tenant INTEGER NOT NULL,
        owner_tenant INTEGER NOT NULL
      )
    SQL
    connection.execute <<~SQL
      CREATE TABLE rf37_pending_reads (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        worker INTEGER NOT NULL UNIQUE,
        actor_id INTEGER NOT NULL,
        request_id INTEGER NOT NULL,
        observed_used INTEGER NOT NULL
      )
    SQL
    [Employee, Account, LeaveRequest, ApprovalLog, PendingRead].each(&:reset_column_information)
  end

  def default_initial_database(total)
    {
      "employees" => DEFAULT_EMPLOYEES.map(&:dup),
      "accounts" => [{ "id" => 1, "total" => total, "used" => 0 }],
      "leave_requests" => [],
      "approval_logs" => [],
      "pending_reads" => []
    }
  end

  def seed!(initial_database)
    raise ArgumentError, "initial_database must be an object" unless initial_database.is_a?(Hash)

    employees = initial_database.fetch("employees")
    accounts = initial_database.fetch("accounts")
    raise ArgumentError, "initial_database.employees must be nonempty" unless employees.is_a?(Array) && !employees.empty?
    raise ArgumentError, "initial_database.accounts must be nonempty" unless accounts.is_a?(Array) && !accounts.empty?

    employees.each do |row|
      Employee.create!(id: Integer(row.fetch("id")), tenant: Integer(row.fetch("tenant")), role: row.fetch("role"))
    end
    accounts.each do |row|
      Account.create!(id: Integer(row.fetch("id")), total: Integer(row.fetch("total")), used: Integer(row.fetch("used")))
    end
    Array(initial_database["leave_requests"]).each do |row|
      LeaveRequest.create!(
        id: Integer(row.fetch("id")), owner_id: Integer(row.fetch("owner_id")),
        tenant: Integer(row.fetch("tenant")), days: Integer(row.fetch("days")),
        approved: row.fetch("approved") ? 1 : 0, approvals: Integer(row.fetch("approvals"))
      )
    end
    Array(initial_database["approval_logs"]).each do |row|
      ApprovalLog.create!(
        actor_id: Integer(row.fetch("actor_id")), request_id: Integer(row.fetch("request_id")),
        actor_tenant: Integer(row.fetch("actor_tenant")), owner_tenant: Integer(row.fetch("owner_tenant"))
      )
    end
    Array(initial_database["pending_reads"]).each do |row|
      PendingRead.create!(
        worker: Integer(row.fetch("worker")), actor_id: Integer(row.fetch("actor_id")),
        request_id: Integer(row.fetch("request_id")), observed_used: Integer(row.fetch("observed_used"))
      )
    end
  end

  def replay(scenario:, actions:, values:, mode:, initial_database: nil)
    raise ArgumentError, "unknown scenario #{scenario.inspect}" unless SCENARIOS.include?(scenario)
    raise ArgumentError, "unknown mode #{mode.inspect}" unless MODES.include?(mode)
    raise ArgumentError, "actions must be a nonempty array" unless actions.is_a?(Array) && !actions.empty?
    raise ArgumentError, "values must be an object" unless values.is_a?(Hash)

    reset_schema!
    database = initial_database || default_initial_database(Integer(values.fetch("total")))
    seed!(database)
    account = Account.find(1)
    requested_total = Integer(values.fetch("total"))
    raise ArgumentError, "values.total differs from seeded database account total" unless account.total == requested_total

    actions.each { |action| apply(action, scenario: scenario, mode: mode, total: account.total) }
    signature = violation_signature(scenario, mode: mode)
    {
      "status" => signature ? "violation" : "safe",
      "violation_signature" => signature,
      "state" => snapshot
    }
  end

  def apply(action, scenario:, mode:, total:)
    raise ArgumentError, "action must be an object" unless action.is_a?(Hash)

    case action.fetch("type")
    when "noop"
      raise ArgumentError, "unexpected noop fields" unless action.keys == ["type"]
    when "create_request"
      actor_id = Integer(action.fetch("actor_id"))
      request_id = Integer(action.fetch("request_id"))
      days = Integer(action.fetch("days"))
      actor = Employee.find(actor_id)
      raise ArgumentError, "invalid request days" unless days.positive?
      return if LeaveRequest.exists?(id: request_id)

      LeaveRequest.create!(
        id: request_id, owner_id: actor_id, tenant: actor.tenant,
        days: days, approved: 0, approvals: 0
      )
    when "approve"
      actor_id = Integer(action.fetch("actor_id"))
      request_id = Integer(action.fetch("request_id"))
      actor = Employee.find(actor_id)
      request = LeaveRequest.find_by(id: request_id)
      return unless request
      return unless actor.role == "manager"

      unless scenario == "two_tenant_authorization" && mode == "buggy"
        return unless actor.tenant == request.tenant
      end

      account = Account.find(1)
      if request.approved == 1
        if scenario == "double_approval" && mode == "buggy"
          account.update!(used: account.used + request.days)
          request.update!(approvals: request.approvals + 1)
          ApprovalLog.create!(
            actor_id: actor_id, request_id: request_id,
            actor_tenant: actor.tenant, owner_tenant: request.tenant
          )
        end
        return
      end
      return if account.used + request.days > total

      account.update!(used: account.used + request.days)
      request.update!(approved: 1, approvals: request.approvals + 1)
      ApprovalLog.create!(
        actor_id: actor_id, request_id: request_id,
        actor_tenant: actor.tenant, owner_tenant: request.tenant
      )
    when "read_check"
      worker = Integer(action.fetch("worker"))
      actor_id = Integer(action.fetch("actor_id"))
      request_id = Integer(action.fetch("request_id"))
      actor = Employee.find(actor_id)
      request = LeaveRequest.find_by(id: request_id)
      return unless request
      return unless actor.role == "manager" && actor.tenant == request.tenant
      return if request.approved == 1

      account = Account.find(1)
      return if account.used + request.days > total

      pending = PendingRead.find_by(worker: worker)
      attributes = { actor_id: actor_id, request_id: request_id, observed_used: account.used }
      if pending
        pending.update!(attributes)
      else
        PendingRead.create!(worker: worker, **attributes)
      end
    when "commit_approve"
      worker = Integer(action.fetch("worker"))
      actor_id = Integer(action.fetch("actor_id"))
      request_id = Integer(action.fetch("request_id"))
      actor = Employee.find(actor_id)
      pending = PendingRead.find_by(worker: worker)
      return unless pending && pending.actor_id == actor_id && pending.request_id == request_id

      pending.destroy!
      request = LeaveRequest.find_by(id: request_id)
      return unless request
      return if request.approved == 1

      account = Account.find(1)
      return if mode == "fixed" && account.used + request.days > total

      account.update!(used: account.used + request.days)
      request.update!(approved: 1, approvals: request.approvals + 1)
      ApprovalLog.create!(
        actor_id: actor_id, request_id: request_id,
        actor_tenant: actor.tenant, owner_tenant: request.tenant
      )
    else
      raise ArgumentError, "unsupported action #{action.fetch('type').inspect}"
    end
  end

  def violation_signature(scenario, mode:)
    return nil if mode == "fixed"

    case scenario
    when "two_tenant_authorization"
      cross = ApprovalLog.order(:id).any? { |entry| entry.actor_tenant != entry.owner_tenant }
      cross ? "two_tenant_authorization:cross_tenant_approval" : nil
    when "double_approval"
      duplicate = LeaveRequest.all.any? { |request| request.approvals > 1 }
      duplicate ? "double_approval:duplicate_approval_consumed_balance" : nil
    when "toctou"
      account = Account.find(1)
      account.used > account.total ? "toctou:stale_read_commit_exceeds_total" : nil
    end
  end

  def snapshot
    account = Account.find(1)
    requests = LeaveRequest.order(:id).to_a
    logs = ApprovalLog.order(:id).to_a
    reads = PendingRead.order(:worker).to_a
    {
      "used" => account.used,
      "remaining" => account.total - account.used,
      "requests" => requests.to_h do |request|
        [request.id.to_s, {
          "owner_id" => request.owner_id, "tenant" => request.tenant,
          "days" => request.days, "approved" => request.approved == 1,
          "approvals" => request.approvals
        }]
      end,
      "approval_log" => logs.map do |entry|
        {
          "actor_id" => entry.actor_id, "request_id" => entry.request_id,
          "actor_tenant" => entry.actor_tenant, "owner_tenant" => entry.owner_tenant
        }
      end,
      "pending_reads" => reads.to_h do |pending|
        [pending.worker.to_s, {
          "actor_id" => pending.actor_id, "request_id" => pending.request_id,
          "observed_used" => pending.observed_used
        }]
      end,
      "database" => {
        "employees" => Employee.order(:id).map do |employee|
          { "id" => employee.id, "tenant" => employee.tenant, "role" => employee.role }
        end,
        "accounts" => Account.order(:id).map do |row|
          { "id" => row.id, "total" => row.total, "used" => row.used }
        end,
        "leave_requests" => requests.map do |request|
          {
            "id" => request.id, "owner_id" => request.owner_id, "tenant" => request.tenant,
            "days" => request.days, "approved" => request.approved == 1,
            "approvals" => request.approvals
          }
        end,
        "approval_logs" => logs.map do |entry|
          {
            "actor_id" => entry.actor_id, "request_id" => entry.request_id,
            "actor_tenant" => entry.actor_tenant, "owner_tenant" => entry.owner_tenant
          }
        end,
        "pending_reads" => reads.map do |pending|
          {
            "worker" => pending.worker, "actor_id" => pending.actor_id,
            "request_id" => pending.request_id, "observed_used" => pending.observed_used
          }
        end
      }
    }
  end
end
