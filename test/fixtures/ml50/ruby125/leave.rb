# frozen_string_literal: true

class Employee
  def approve?(amount)
    amount <= 500
  end
end

class Manager < Employee
  def approve?(amount)
    true
  end
end

module LeaveQuote
  def self.quote(policy, enabled, total, used, first, last, amount)
    days = (last - first).to_i + 1
    available = PaidLeave.remaining(total, used)
    eligible = PaidLeave.can_request?(available, days, !enabled)
    approved = eligible && policy.approve?(amount)
    fee = 5 + amount / 10
    fee -= 2 if amount >= 500
    balance = approved ? available - days : available
    [eligible ? 1 : 0, approved ? 1 : 0, days, balance, fee]
  end
end
