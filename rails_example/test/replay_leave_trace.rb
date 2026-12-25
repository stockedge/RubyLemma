# frozen_string_literal: true

require "json"
require "optparse"
require "stringio"
require_relative "support/action_controller_shim"

APP_DIR = File.expand_path("../app", __dir__)
%w[lean_runtime paid_leave authorization].each { |name| require File.join(APP_DIR, "verified", name) }
%w[strict_nat department_name employee document leave_request leave_audit_log].each { |name| require File.join(APP_DIR, "models", name) }
%w[application leave_requests].each { |name| require File.join(APP_DIR, "controllers", "#{name}_controller") }
ApplicationController.prepend(ActionControllerShim::InjectedCurrentUser)

options = {}
OptionParser.new do |parser|
  parser.on("--actions JSON") { |value| options[:actions] = JSON.parse(value) }
  parser.on("--total DAYS", Integer) { |value| options[:total] = value }
  parser.on("--expected-used DAYS", Integer) { |value| options[:expected_used] = value }
  parser.on("--expected-status STATUS", Integer) { |value| options[:expected_status] = value }
end.parse!
abort "--actions, --total, --expected-used, and --expected-status are required" unless
  options[:actions].is_a?(Array) && options[:total] && options[:expected_used] && options[:expected_status]

Employee.reset_store!
LeaveRequest.reset_store!
owner = Employee.new(id: 1, name: "Owner", role_kind: :member, department: "ops", tenure_months: 24,
                     annual_leave_total: options.fetch(:total), leave_used: 0)
manager = Employee.new(id: 10, name: "Manager", role_kind: :manager, department: "ops", tenure_months: 60,
                       annual_leave_total: 20)
requests = {}
idempotency_keys = {}

last_status = nil
options[:actions].each_with_index do |action, index|
  actor_id = Integer(action.fetch("actor_id"))
  request_id = Integer(action.fetch("request_id"))
  actor = { owner.id => owner, manager.id => manager }.fetch(actor_id) do
    raise "unsupported trace actor ID at step #{index + 1}: #{actor_id}"
  end
  if action["type"] == "create_request"
    request_key = action.fetch("idempotency_key")
    if (existing = idempotency_keys[request_key])
      requests[action.fetch("request_id")] = existing
      last_status = 200
      puts JSON.generate(step: index + 1, actor_id: actor_id, request_id: existing.id, status: last_status,
                         used: owner.leave_used, approved: existing.approved?, idempotency_key: request_key)
      next
    end
    create = LeaveRequestsController.new(
      params: { employee_id: owner.id, requested_days: Integer(action.fetch("days")), idempotency_key: request_key },
      current_user: owner
    ).dispatch(:create)
    raise "request creation failed at step #{index + 1}: #{create.status}" unless create.status == 201
    created_id = create.body.fetch(:request_id)
    request = LeaveRequest.find(created_id)
    requests[action.fetch("request_id")] = request
    idempotency_keys[request_key] = request
    last_status = create.status
    puts JSON.generate(step: index + 1, actor_id: actor_id, request_id: request.id, status: last_status,
                       used: owner.leave_used, approved: request.approved?, idempotency_key: request_key)
    next
  end
  raise "unsupported trace request ID at step #{index + 1}: #{request_id}" unless [1, 2].include?(request_id)
  request = requests[request_id] ||= LeaveRequest.create_pending!(
    employee_id: owner.id, requested_days: Integer(action.fetch("days")), request_key: nil
  )
  if action["replayed"] && request.approved?
    last_status = 200
    current_used = owner.leave_used
  else
    response = LeaveRequestsController.new(params: { request_id: request.id }, current_user: actor).dispatch(:approve)
    last_status = response.status
    current_used = owner.leave_used
  end
  unless owner.leave_used <= owner.annual_leave_total
    raise "invariant violation at step #{index + 1}: leave_used exceeds annual total"
  end
  expected_status = action["expected_status"]
  expected_used = action["expected_used"]
  if expected_status && last_status != expected_status
    raise "scenario mismatch at step #{index + 1}: expected status #{expected_status}, got #{last_status}"
  end
  if expected_used && owner.leave_used != expected_used
    raise "scenario mismatch at step #{index + 1}: expected used #{expected_used}, got #{owner.leave_used}"
  end
  puts JSON.generate(step: index + 1, actor_id: actor_id, request_id: request_id,
                     status: last_status, used: current_used, approved: request.approved?, replayed: !!action["replayed"])
end

unless owner.leave_used == options.fetch(:expected_used) && last_status == options.fetch(:expected_status)
  abort "model mismatch: Quint used=#{options.fetch(:expected_used)} status=#{options.fetch(:expected_status)}, " \
        "Ruby used=#{owner.leave_used} status=#{last_status}"
end

puts JSON.generate(result: "replayed", steps: options[:actions].length,
                   last_status: last_status, used: owner.leave_used)
