# frozen_string_literal: true

class EmployeeRecord < ActiveRecord::Base
  self.table_name = "employees"

  has_many :leave_request_records, class_name: "LeaveRequestRecord", foreign_key: :employee_id,
           inverse_of: :employee, dependent: :restrict_with_exception

  def to_verified_role
    case role_kind.to_sym
    when :admin then Authorization::Role::Admin.new
    when :manager then Authorization::Role::Manager.new(DepartmentName.normalize(department, "department"))
    when :member then Authorization::Role::Member.new(DepartmentName.normalize(department, "department"))
    else raise ArgumentError, "Unknown role_kind: #{role_kind.inspect}"
    end
  end

  def to_verified_leave_party
    Authorization::LeaveParty.new(id, to_verified_role)
  end
end
