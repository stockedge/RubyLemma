# frozen_string_literal: true

class Gen09W1Fee
  def self.fee(amount)
    raise ArgumentError, "amount must be an Integer" unless amount.is_a?(Integer)

    amount.div(10) + 3
  end
end
