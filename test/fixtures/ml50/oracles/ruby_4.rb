# frozen_string_literal: true

require "json"

calls = 0
touch = -> { calls += 1; true }
zero = begin
  1 / 0
rescue ZeroDivisionError
  "div_by_zero"
end

puts JSON.generate({
  neg_lhs: -3 / 2,
  neg_rhs: 3 / -2,
  zero: zero,
  max_plus_one: (2**63 - 1) + 1,
  null: nil,
  short_circuit: [false && touch.call, calls],
  unicode: "猫" + "🙂"
}, ascii_only: true)
