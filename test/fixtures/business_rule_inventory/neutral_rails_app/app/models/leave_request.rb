# frozen_string_literal: true

# authorize_leave? is mentioned in this comment only as documentation.
class LeaveRequest < ApplicationRecord
  before_update :ensure_approval_state

  def approved?
    !approved_by_id.nil?
  end

  def ensure_approval_state
    self.status = approved? ? "approved" : "pending"
  end

  def balance_sufficient?(used, requested_days, total)
    used + requested_days <= total
  end
end
