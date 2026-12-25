# frozen_string_literal: true

class LeavePolicy
  def self.authorize_leave?(actor, owner)
    actor.role == "manager" && actor.department == owner.department
  end

  def self.balance_sufficient?(used, requested_days, total)
    used + requested_days <= total
  end

  def self.fee_tier?(amount)
    amount <= 250
  end
end
