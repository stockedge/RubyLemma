# frozen_string_literal: true

class LeaveRequestRecord < ActiveRecord::Base
  self.table_name = "leave_requests"

  belongs_to :employee, class_name: "EmployeeRecord", foreign_key: :employee_id

  REQUEST_KEY_PATTERN = /\A[A-Za-z0-9_-]{1,64}\z/

  def approved?
    approved_by_id.present?
  end

  def ensure_same_payload!(days)
    raise LeaveRequest::IdempotencyConflictError unless requested_days == days
  end
end
