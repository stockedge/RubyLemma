# frozen_string_literal: true

class FeeService
  def self.fee(amount)
    amount / 10 + (amount < 375 ? 5 : 3)
  end

  def self.waive_fee?(amount)
    amount <= 250
  end
end
