# frozen_string_literal: true

require "json"
require_relative "authorization"
require_relative "accounting"

rows = JSON.parse($stdin.read)
abort "input must be an array" unless rows.is_a?(Array)

results = rows.map do |row|
  abort "input rows must contain two integers" unless row.is_a?(Array) && row.length == 2 &&
                                                       row.all? { |value| value.instance_of?(Integer) }

  role, amount = row
  allowed = RubyDogfood::Authorization.allowed?(role, amount)
  approved = RubyDogfood::Authorization.approved?(role, amount, allowed)
  fee = RubyDogfood::Accounting.fee(amount)
  net = RubyDogfood::Accounting.net(amount, approved, fee)
  [role, amount, allowed ? 1 : 0, approved ? 1 : 0, fee, net]
end

puts JSON.generate(results)
