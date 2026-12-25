# frozen_string_literal: true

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

  def fee_within_limit?(amount)
    amount <= 250
  end

  def approval_open?
    approved_by_id == 0
  end

  def authorized_actor?(actor, owner)
    actor.role == "manager" && actor.department == owner.department
  end
end
