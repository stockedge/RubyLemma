# frozen_string_literal: true

# Pure leave-balance rules. This file is the source of truth; `lake exe lean_ruby import-ruby`
# derives Lean from it so the rules can be proved without rewriting them.
module PaidLeave
  def self.remaining(total, used)
    if used <= total
      total - used
    else
      0
    end
  end

  # Days that carry over into the next year, capped by the policy limit.
  def self.carryover(remaining_days, cap)
    return 0 if remaining_days <= 0

    [remaining_days, cap].min
  end

  def self.can_request?(remaining_days, requested_days, blocked)
    return false if blocked

    requested_days > 0 && requested_days <= remaining_days
  end

  def self.balance_after_request(total, used, requested)
    left = remaining(total, used)
    requested <= left ? left - requested : left
  end
end
