# frozen_string_literal: true

require "json"

def decision(role, amount)
  return [0, 0, 0, 0] unless [1, 2].include?(role) && amount.between?(1, 1000)

  fee = 5 + amount.div(10)
  fee -= 2 if amount >= 500
  approved = role == 2 || amount <= 500
  [1, fee, approved ? 1 : 0, approved ? amount + fee : 0]
end

(-1..3).each do |role|
  (-1..1001).each do |amount|
    puts JSON.generate([role, amount, *decision(role, amount)])
  end
end
