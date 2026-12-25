# frozen_string_literal: true

module RubyDogfood
  module Accounting
    def self.fee(amount)
      amount / 10 + (if amount < 375 then 5 else 3 end)
    end

    def self.net(amount, approved, fee)
      if approved then amount + fee else 0 end
    end
  end
end
