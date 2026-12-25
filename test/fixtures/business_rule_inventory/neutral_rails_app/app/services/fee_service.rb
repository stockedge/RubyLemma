# frozen_string_literal: true

class FeeService
  def self.fee(amount)
    amount / 10 + (amount < 375 ? 5 : 3)
  end

  def self.waive_fee?(amount)
    amount <= 250
  end

  def self.legacy_fee_rule?(amount)
    amount <= 200
  end
end
