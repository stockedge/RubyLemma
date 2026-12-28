# frozen_string_literal: true

require "json"
require "rbconfig"
require "time"

real_rails = ARGV[2] == "--real-rails"
require_relative(real_rails ? "neutral_runtime_core" : "neutral_runtime")

kind = ARGV[0].to_s
output_path = ARGV[1].to_s
raise ArgumentError, "driver requires TARGET_KIND and OUTPUT_PATH" if kind.empty? || output_path.empty?

NeutralRuntime.install_network_denial!
database_path = ENV.fetch("NEUTRAL_DEMO_DB") { raise "NEUTRAL_DEMO_DB is required" }
NeutralRuntime.init_database!(database_path) unless real_rails

network_probe = begin
  TCPSocket.new("127.0.0.1", 9)
  { "attempted" => true, "blocked" => false, "error_class" => nil }
rescue NeutralRuntime::NetworkDisabledError => error
  { "attempted" => true, "blocked" => true, "error_class" => error.class.name }
end
NeutralRuntime::Network.reset_attempts!

Actor = Data.define(:id, :tenant_key, :role)

RAILS_EXAMPLE_SCENARIOS = {
  "rails_example_balance_authorized" => {
    action: :balance, actor_id: 6, params: { employee_id: 2 }, setup: []
  },
  "rails_example_balance_cross_department_denied" => {
    action: :balance, actor_id: 4, params: { employee_id: 2 }, setup: []
  },
  "rails_example_create_pending_side_effect" => {
    action: :create, actor_id: 2, params: { employee_id: 2, requested_days: 3 }, setup: []
  },
  "rails_example_create_over_balance_denied" => {
    action: :create, actor_id: 2, params: { employee_id: 2, requested_days: 6 }, setup: []
  },
  "rails_example_invalid_days_exception" => {
    action: :create, actor_id: 2, params: { employee_id: 2, requested_days: "12x" }, setup: []
  },
  "rails_example_create_idempotent_replay" => {
    action: :create, actor_id: 2,
    params: { employee_id: 2, requested_days: 3, idempotency_key: "retry-1" },
    setup: [:idempotent_request]
  },
  "rails_example_approve_side_effect" => {
    action: :approve, actor_id: 6, params: { request_id: 1 }, setup: [:pending_request]
  },
  "rails_example_approve_self_denied" => {
    action: :approve, actor_id: 2, params: { request_id: 1 }, setup: [:pending_request]
  },
  "rails_example_approve_cross_department_denied" => {
    action: :approve, actor_id: 4, params: { request_id: 1 }, setup: [:pending_request]
  },
  "rails_example_approve_replay_no_duplicate" => {
    action: :approve, actor_id: 6, params: { request_id: 1 }, setup: [:approved_request]
  }
}.freeze

CONSUMER_SCENARIOS = {
  "consumer_create_allow" => {
    controller: :requests, action: :create, actor_id: 1,
    params: { tenant_key: "tenant_a", amount: 2 }, setup: []
  },
  "consumer_amount_over_limit_deny" => {
    controller: :requests, action: :create, actor_id: 1,
    params: { tenant_key: "tenant_a", amount: 1001 }, setup: []
  },
  "consumer_cross_tenant_approve_deny" => {
    controller: :requests, action: :approve, actor_id: 4,
    params: { request_id: 100 }, setup: [:pending_request]
  },
  "consumer_self_approve_deny" => {
    controller: :requests, action: :approve, actor_id: 1,
    params: { request_id: 100 }, setup: [:pending_request]
  },
  "consumer_approve_side_effect" => {
    controller: :requests, action: :approve, actor_id: 2,
    params: { request_id: 100 }, setup: [:pending_request]
  },
  "consumer_approve_replay_no_duplicate" => {
    controller: :requests, action: :approve, actor_id: 2,
    params: { request_id: 100 }, setup: [:approved_request]
  },
  "consumer_sync_side_effect" => {
    controller: :syncs, action: :create, actor_id: 2,
    params: { request_id: 100 }, setup: [:approved_request]
  },
  "consumer_sync_replay_no_duplicate" => {
    controller: :syncs, action: :create, actor_id: 2,
    params: { request_id: 100 }, setup: [:approved_request_with_sync]
  },
  "consumer_sync_unapproved_exception" => {
    controller: :syncs, action: :create, actor_id: 2,
    params: { request_id: 100 }, setup: [:pending_request]
  },
  "consumer_invalid_amount_exception" => {
    controller: :requests, action: :create, actor_id: 1,
    params: { tenant_key: "tenant_a", amount: "not-a-number" }, setup: []
  },
  "consumer_tenant_b_create_allow" => {
    controller: :requests, action: :create, actor_id: 3,
    params: { tenant_key: "tenant_b", amount: 1 }, setup: []
  }
}.freeze

def deep_stringify(value)
  NeutralRuntime.deep_stringify(value)
end

def state_counts(state)
  state.to_h { |table, rows| [table, Array(rows).length] }
end

def derived_effects(delta)
  delta.flat_map do |table, counts|
    rows = []
    rows << "insert:#{table}" if counts.fetch("inserted", 0).positive?
    rows << "update:#{table}" if counts.fetch("updated", 0).positive?
    rows << "delete:#{table}" if counts.fetch("deleted", 0).positive?
    rows
  end
end

def observe_path(path_id, state_before, state_after, database, http_status, body, exception_class, rescued_exception_class)
  delta = NeutralRuntime.delta(state_before, state_after)
  effects = database ? database.effects : derived_effects(delta)
  {
    "path_id" => path_id,
    "executed" => true,
    "http_status" => http_status,
    "body" => deep_stringify(body),
    "exception_class" => exception_class,
    "rescued_exception_class" => rescued_exception_class,
    "network_attempted" => (NeutralRuntime::Network.attempts || 0).positive?,
    "db_delta" => delta,
    "effects" => effects,
    "state" => state_after,
    "state_counts" => state_counts(state_after)
  }
end

def rails_example_snapshot
  employees = Employee.instance_variable_get(:@store).values.map do |employee|
    {
      "id" => employee.id, "name" => employee.name, "role_kind" => employee.role_kind.to_s,
      "department" => employee.department, "tenure_months" => employee.tenure_months,
      "annual_leave_total" => employee.annual_leave_total, "leave_used" => employee.leave_used
    }
  end.sort_by { |row| row.fetch("id") }
  requests = LeaveRequest.instance_variable_get(:@store).values.map do |request|
    {
      "id" => request.id, "employee_id" => request.employee_id,
      "requested_days" => request.requested_days, "request_key" => request.request_key,
      "approved_by_id" => request.approved_by_id, "remaining_after" => request.remaining_after,
      "leave_used_after" => request.leave_used_after, "status" => request.status
    }
  end.sort_by { |row| row.fetch("id") }
  audits = LeaveAuditLog.entries.map do |entry|
    {
      "id" => entry.sequence, "event" => entry.event.to_s, "actor_id" => entry.actor_id,
      "employee_id" => entry.employee_id, "request_id" => entry.request_id, "detail" => entry.detail
    }
  end
  { "employees" => employees, "leave_requests" => requests, "audit_events" => audits }
end

def reset_rails_example!
  Employee.reset_store!
  LeaveRequest.reset_store!
  entries = LeaveAuditLog.instance_variable_get(:@entries)
  entries.clear if entries.respond_to?(:clear)
end

def seed_rails_example!
  Employee.new(id: 2, name: "Member", role_kind: :member, department: "eng",
               tenure_months: 12, annual_leave_total: 20, leave_used: 15)
  Employee.new(id: 6, name: "Manager", role_kind: :manager, department: "eng",
               tenure_months: 36, annual_leave_total: 20, leave_used: 0)
  Employee.new(id: 4, name: "Finance", role_kind: :manager, department: "finance",
               tenure_months: 24, annual_leave_total: 20, leave_used: 0)
end

def apply_rails_example_setups!(setups)
  setups.each { |setup| apply_rails_example_setup!(setup) }
end

def apply_rails_example_setup!(setup)
  case setup
  when :pending_request
    LeaveRequest.create_pending!(employee_id: 2, requested_days: 3, request_key: nil)
  when :idempotent_request
    LeaveRequest.create_pending!(employee_id: 2, requested_days: 3, request_key: "retry-1")
  when :approved_request
    request = LeaveRequest.create_pending!(employee_id: 2, requested_days: 3, request_key: nil)
    request.mark_approved!(approver_id: 6, remaining_after: 2, leave_used_after: 18)
    Employee.find(2).consume_leave_days!(3)
  else
    raise ArgumentError, "unknown rails_example setup: #{setup.inspect}"
  end
end

def load_rails_example!
  root = Dir.pwd
  require File.join(root, "test/support/action_controller_shim")
  %w[lean_runtime paid_leave authorization].each do |name|
    require File.join(root, "app/verified", name)
  end
  %w[strict_nat department_name employee document leave_request leave_audit_log].each do |name|
    require File.join(root, "app/models", name)
  end
  %w[application leave_requests].each do |name|
    require File.join(root, "app/controllers", "#{name}_controller")
  end
  ApplicationController.prepend(ActionControllerShim::InjectedCurrentUser)
  unless ActionController::API.ancestors.include?(NeutralRuntime::DispatchRecorder)
    ActionController::API.prepend(NeutralRuntime::DispatchRecorder)
  end
end

def run_rails_example_path(path_id, scenario)
  reset_rails_example!
  seed_rails_example!
  apply_rails_example_setups!(scenario.fetch(:setup))
  before = rails_example_snapshot
  NeutralRuntime::Network.reset_attempts!
  controller = LeaveRequestsController.new(
    params: scenario.fetch(:params), current_user: Employee.find(scenario.fetch(:actor_id))
  )
  response = controller.dispatch(scenario.fetch(:action))
  after = rails_example_snapshot
  observe_path(path_id, before, after, nil, response.status, response.body, nil,
               controller.last_rescued_exception_class)
rescue StandardError => error
  after = begin
    rails_example_snapshot
  rescue StandardError
    before || {}
  end
  observe_path(path_id, before || after, after, nil, nil, {}, error.class.name, nil)
end

def seed_consumer_tables
  {
    "tenants" => [
      { "id" => 1, "key" => "tenant_a" },
      { "id" => 2, "key" => "tenant_b" }
    ],
    "users" => [
      { "id" => 1, "tenant_key" => "tenant_a", "role" => "member", "name" => "Member A" },
      { "id" => 2, "tenant_key" => "tenant_a", "role" => "manager", "name" => "Manager A" },
      { "id" => 3, "tenant_key" => "tenant_b", "role" => "member", "name" => "Member B" },
      { "id" => 4, "tenant_key" => "tenant_b", "role" => "manager", "name" => "Manager B" }
    ],
    "approval_requests" => [],
    "audit_events" => [],
    "sync_records" => []
  }
end

def apply_consumer_setup!(tables, setups)
  pending = {
    "id" => 100, "tenant_key" => "tenant_a", "requester_id" => 1,
    "amount" => 3, "status" => "pending", "approved_by_id" => nil
  }
  approved = pending.merge("status" => "approved", "approved_by_id" => 2)
  if setups.include?(:pending_request) || setups.include?(:approved_request) ||
     setups.include?(:approved_request_with_sync)
    tables.fetch("approval_requests") << (setups.include?(:pending_request) ? pending : approved)
  end
  if setups.include?(:approved_request_with_sync)
    tables.fetch("sync_records") << {
      "id" => 1, "tenant_key" => "tenant_a", "request_id" => 100, "status" => "synced"
    }
  end
end

def load_consumer!
  root = Dir.pwd
  NeutralRuntime.install_action_controller_shim!
  %w[
    app/models/application_record.rb app/models/tenant.rb app/models/user.rb
    app/models/approval_request.rb app/models/audit_event.rb app/models/sync_record.rb
    app/verified/approval_authorization.rb
    app/policies/approval_policy.rb app/services/approval_service.rb
    app/services/sync_service.rb app/jobs/sync_job.rb
    app/controllers/application_controller.rb app/controllers/requests_controller.rb
    app/controllers/syncs_controller.rb
  ].each { |relative| require File.join(root, relative) }
  ApplicationController.prepend(NeutralRuntime::InjectedCurrentUser)
end

def run_consumer_path(path_id, scenario)
  tables = seed_consumer_tables
  apply_consumer_setup!(tables, scenario.fetch(:setup))
  database = NeutralRuntime.database
  database.reset!(tables)
  database.clear_effects!
  before = database.snapshot
  NeutralRuntime::Network.reset_attempts!
  actor_row = tables.fetch("users").find { |row| row.fetch("id") == scenario.fetch(:actor_id) }
  raise "unknown consumer actor #{scenario.fetch(:actor_id)}" unless actor_row

  actor = Actor.new(id: actor_row.fetch("id"), tenant_key: actor_row.fetch("tenant_key"),
                    role: actor_row.fetch("role"))
  controller_class = scenario.fetch(:controller) == :requests ? RequestsController : SyncsController
  controller = controller_class.new(params: scenario.fetch(:params), current_user: actor)
  response = controller.dispatch(scenario.fetch(:action))
  after = database.snapshot
  observe_path(path_id, before, after, database, response.status, response.body, nil,
               controller.last_rescued_exception_class)
rescue StandardError => error
  after = begin
    NeutralRuntime.database.snapshot
  rescue StandardError
    {}
  end
  observe_path(path_id, before || after, after, defined?(database) ? database : nil,
               nil, {}, error.class.name, nil)
end

scenarios = kind == "rails_example" ? RAILS_EXAMPLE_SCENARIOS : CONSUMER_SCENARIOS
if kind == "rails_example"
  load_rails_example!
elsif kind == "neutral_consumer"
  if real_rails
    require_relative "neutral_rack"
    NeutralRack.boot!(database_path)
  else
    load_consumer!
  end
else
  raise ArgumentError, "unknown target kind: #{kind.inspect}"
end

paths = scenarios.map do |path_id, scenario|
  if kind == "rails_example"
    run_rails_example_path(path_id, scenario)
  elsif real_rails
    tables = seed_consumer_tables
    apply_consumer_setup!(tables, scenario.fetch(:setup))
    result = NeutralRack.execute(scenario, tables)
    observe_path(path_id, *result)
  else
    run_consumer_path(path_id, scenario)
  end
end

observations = {
  "schema_version" => 1,
  "kind" => "rails_formal_neutral_demo_observations",
  "target_kind" => kind,
  "runtime" => {
    "ruby_version" => RUBY_VERSION,
    "ruby_description" => RUBY_DESCRIPTION,
    "ruby_platform" => RUBY_PLATFORM,
    "network" => "ruby_socket_monkeypatch_plus_environment_deny",
    "rails_version" => real_rails ? Rails.version : nil,
    "database_engine" => real_rails ? "isolated_sqlite" : kind == "neutral_consumer" ? "isolated_json_file_transactional_store" : "process_local_fixture_store_reset_per_path",
    "network_probe" => network_probe,
    "network_attempts_after_probe" => NeutralRuntime::Network.attempts || 0
  },
  "paths" => paths
}
File.write(output_path, JSON.pretty_generate(observations) + "\n")
