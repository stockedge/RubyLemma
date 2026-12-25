# frozen_string_literal: true

class NeutralRate
  def self.fee(amount)
    amount.div(10)
  end
end
