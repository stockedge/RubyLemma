# frozen_string_literal: true

# Neutral calculation fixture: integer proration with an explicit remainder
# rule. This is a fixture for the evaluation matrix, not a tax or payroll rule.
module NeutralCalculation
  def self.prorate(total_cents, used_days, period_days)
    raise ArgumentError, "period_days must be positive" unless period_days.positive?
    raise ArgumentError, "used_days must be within the period" if used_days.negative? || used_days > period_days
    raise ArgumentError, "total_cents must be non-negative" if total_cents.negative?

    (total_cents * used_days) / period_days
  end

  def self.remaining(total_cents, used_days, period_days)
    total_cents - prorate(total_cents, used_days, period_days)
  end
end
