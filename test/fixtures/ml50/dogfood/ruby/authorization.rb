# frozen_string_literal: true

module RubyDogfood
  module Authorization
    def self.allowed?(role, amount)
      (role == 1 || role == 2) && amount >= 1 && amount <= 750
    end

    def self.approved?(role, amount, allowed)
      allowed && (role == 2 || amount <= 250)
    end
  end
end
