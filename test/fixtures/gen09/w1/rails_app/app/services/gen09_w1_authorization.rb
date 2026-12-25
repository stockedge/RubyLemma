# frozen_string_literal: true

class Gen09W1Authorization
  def self.allowed?(amount)
    raise ArgumentError, "amount must be an Integer" unless amount.is_a?(Integer)

    amount >= 0 && amount <= 1000
  end
end
