# frozen_string_literal: true

class FeeService
  def self.fee_within_limit?(amount)
    amount <= 100
  end
end
