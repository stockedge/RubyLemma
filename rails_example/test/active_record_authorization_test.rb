# frozen_string_literal: true

require "rails"
require "action_controller"
require "active_record"
require_relative "../app/verified/lean_runtime"
require_relative "../app/verified/paid_leave"
require_relative "../app/verified/authorization"
require_relative "../app/models/department_name"
require_relative "../app/models/strict_nat"
require_relative "../app/models/leave_request"
require_relative "../app/models/employee_record"
require_relative "../app/models/leave_request_record"
require_relative "../app/models/leave_audit_record"
require_relative "../app/controllers/rails_leave_requests_controller"

def assert_equal(expected, actual, label)
  return if expected == actual

  raise "#{label}: expected #{expected.inspect}, got #{actual.inspect}"
end

def employee_record(id:, role:, department:)
  record = EmployeeRecord.allocate
  record.define_singleton_method(:id) { id }
  record.define_singleton_method(:role_kind) { role }
  record.define_singleton_method(:department) { department }
  record
end

manager = employee_record(id: 10, role: "manager", department: "  ENG\u3000")
same_department_member = employee_record(id: 11, role: "member", department: "eng")
other_department_member = employee_record(id: 12, role: "member", department: "finance")
admin = employee_record(id: 13, role: "admin", department: "exec")

assert_equal(Authorization::Role::Manager.new("eng"), manager.to_verified_role,
             "ActiveRecord role mapping uses Lean department normalization")
assert_equal(true,
             Authorization.authorize_leave(manager.to_verified_leave_party,
                                            Authorization::LeaveAction::Approve.new,
                                            same_department_member.to_verified_leave_party),
             "same-department manager may approve member")
assert_equal(false,
             Authorization.authorize_leave(manager.to_verified_leave_party,
                                            Authorization::LeaveAction::Approve.new,
                                            other_department_member.to_verified_leave_party),
             "manager may not approve another department")
assert_equal(false,
             Authorization.authorize_leave(same_department_member.to_verified_leave_party,
                                            Authorization::LeaveAction::Approve.new,
                                            other_department_member.to_verified_leave_party),
             "member may not approve")
assert_equal(false,
             Authorization.authorize_leave(manager.to_verified_leave_party,
                                            Authorization::LeaveAction::Approve.new,
                                            manager.to_verified_leave_party),
             "owner may not approve own request")
assert_equal(true,
             Authorization.authorize_leave(admin.to_verified_leave_party,
                                            Authorization::LeaveAction::Approve.new,
                                            other_department_member.to_verified_leave_party),
             "admin may approve across departments")

invalid_department = employee_record(id: 14, role: "manager", department: "  \u3000 ")
begin
  invalid_department.to_verified_leave_party
  raise "invalid department was accepted at the Lean authorization boundary"
rescue DepartmentName::InvalidError
  # EmployeeRecord's mapper rejects values outside the canonical role domain.
end

unknown_role = employee_record(id: 15, role: "auditor", department: "eng")
begin
  unknown_role.to_verified_leave_party
  raise "unknown role was accepted at the Lean authorization boundary"
rescue ArgumentError => error
  raise if error.message.include?("invalid department")
end

controller = RailsLeaveRequestsController.allocate
assert_equal(10, controller.send(:record_id, "10", "employee_id"), "record ID accepts a canonical decimal")
["+10", "1_0", "1000000000001"].each do |invalid_id|
  begin
    controller.send(:record_id, invalid_id, "employee_id")
    raise "invalid ActiveRecord ID was accepted: #{invalid_id.inspect}"
  rescue ActiveRecord::RecordNotFound
    # Invalid IDs use the same not-found boundary as absent rows.
  end
end

puts "ACTIVERECORD AUTHORIZATION AND ID BOUNDARY TESTS PASSED (unsaved records; no database required)."
