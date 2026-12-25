#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "action_controller"
require "rack/mock"

# A host Rails app autoloads these; the test loads them in dependency order instead.
APP_DIR = File.expand_path("../app", __dir__)
%w[lean_runtime paid_leave authorization].each { |name| require File.join(APP_DIR, "verified", name) }
%w[strict_nat department_name employee document leave_request leave_audit_log].each { |name| require File.join(APP_DIR, "models", name) }
%w[application leave_requests].each { |name| require File.join(APP_DIR, "controllers", "#{name}_controller") }

class LeaveRequestsController
  private

  def current_user
    request.env["example.current_user"]
  end
end

CHECKED_REQUESTS = []

def expect_response(action, method, query, user, status, body = nil)
  env = Rack::MockRequest.env_for("/leave?#{query}", method: method)
  env["example.current_user"] = user
  actual_status, _, response = LeaveRequestsController.action(action).call(env)
  chunks = []
  response.each { |chunk| chunks << chunk }
  parsed_body = JSON.parse(chunks.join)
  raise "expected #{status}, got #{actual_status}: #{parsed_body}" unless actual_status == status
  raise "unexpected response: #{parsed_body}" if body && parsed_body != body
  CHECKED_REQUESTS << [action, actual_status]

  parsed_body
ensure
  response.close if response.respond_to?(:close)
end

member = Employee.new(id: 1, name: "Member", role_kind: :member, department: "eng",
                      tenure_months: 12, annual_leave_total: 10, leave_used: 2)
manager = Employee.new(id: 2, name: "Manager", role_kind: :manager, department: "eng",
                       tenure_months: 12, annual_leave_total: 10, leave_used: 0)
# Written differently from "eng" on purpose: the models normalize it once, so Lean sees the same department.
noisy_manager = Employee.new(id: 3, name: "NoisyManager", role_kind: :manager, department: "  ENG\u3000",
                             tenure_months: 12, annual_leave_total: 10, leave_used: 0)

expect_response(:balance, "GET", "employee_id=1", nil, 401)
expect_response(:balance, "GET", "employee_id=1", manager, 200,
                {"employee_id" => 1, "remaining_days" => 8, "carryover_days" => 5})
expect_response(:balance, "GET", "employee_id=1", noisy_manager, 200,
                {"employee_id" => 1, "remaining_days" => 8, "carryover_days" => 5})
expect_response(:create, "POST", "employee_id=1&requested_days=1", manager, 403)
expect_response(:create, "POST", "employee_id=1", member, 400)
expect_response(:create, "POST", "employee_id=1&requested_days=9", member, 422)

pending = expect_response(:create, "POST", "employee_id=1&requested_days=3", member, 201)
raise "create must only record a pending request: #{pending}" unless pending["status"] == "pending"
raise "create must not consume leave" unless member.leave_used == 2

request_id = pending.fetch("request_id")
expect_response(:approve, "POST", "request_id=#{request_id}", member, 403)
approval = {"status" => "approved", "request_id" => request_id, "remaining_after" => 5, "leave_used" => 5}
2.times { expect_response(:approve, "POST", "request_id=#{request_id}", manager, 200, approval) }
raise "retry consumed leave twice" unless member.leave_used == 5
approvals = LeaveAuditLog.entries.count { |entry| entry.event == :leave_approved && entry.request_id == request_id }
raise "expected one approval audit event, got #{approvals}" unless approvals == 1

puts JSON.generate("checked_requests" => CHECKED_REQUESTS, "approval_events" => approvals)
puts "ACTION PACK REQUEST TESTS PASSED (#{CHECKED_REQUESTS.size} requests)."
