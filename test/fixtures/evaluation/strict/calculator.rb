# frozen_string_literal: true

module StrictCalculator
  # Neutral fixture used by the #62 real-execution regression. The mutation
  # replaces multiplication with addition; the holdout vectors detect it.
  def self.total(unit, quantity)
    raise ArgumentError, "unit must be non-negative" if unit.negative?
    raise ArgumentError, "quantity must be non-negative" if quantity.negative?

    unit * quantity
  end
end
