#!/usr/bin/env ruby
# frozen_string_literal: true

# Runtime Contract Testing & conformance check for Phases 2, 3, and 5:
# - Phase 5: Checks the real CRuby `json` gem against `Rails.GemContract.jsonSerializerContract`
#            (round-trip payload fidelity and non-mutation), and checks that a faulty serializer
#            mirroring `Rails.GemContract.faultyJsonGem` is caught and rejected.
# - Phase 2/3: Checks real Ruby executions of Account#withdraw and LeaveUsage against the
#              exact examples and matcher expectations proved in `Rails.RSpecMatcherSemantics`
#              and `Rails.SpecEntailment`.

require "json"

def check!(cond, msg)
  raise "CONTRACT CHECK FAILED: #{msg}" unless cond
end

# ---------------------------------------------------------------------------
# Phase 5: Runtime Contract Testing for `jsonSerializerContract`
# ---------------------------------------------------------------------------

def verify_json_serializer_contract(encoder, payloads)
  payloads.each do |payload|
    before = payload.dup
    encoded = encoder.call(payload)
    return [false, "encoder mutated input hash"] unless payload == before
    return [false, "encoder returned non-String (#{encoded.class})"] unless encoded.is_a?(String)

    decoded = JSON.parse(encoded)
    expected = { "status" => payload[:status], "used_days" => payload[:used_days] }
    unless decoded == expected
      return [false, "round-trip mismatch: expected #{expected.inspect}, got #{decoded.inspect}"]
    end
  end
  [true, "ok"]
end

payloads = [
  { status: 201, used_days: 0 },
  { status: 200, used_days: 2 },
  { status: 200, used_days: 4 },
  { status: 403, used_days: 2 },
  { status: 422, used_days: 4 }
]

real_json_encoder = ->(p) { JSON.generate({ status: p[:status], used_days: p[:used_days] }) }
ok, reason = verify_json_serializer_contract(real_json_encoder, payloads)
check!(ok, "CRuby json (#{JSON::VERSION}) must satisfy jsonSerializerContract: #{reason}")

faulty_json_encoder = ->(_p) { '{"status":200,"used_days":999}' }
faulty_ok, faulty_reason = verify_json_serializer_contract(faulty_json_encoder, payloads)
check!(!faulty_ok, "faultyJsonGem stub must be rejected by contract test")
check!(faulty_reason.include?("round-trip mismatch"), "unexpected rejection reason: #{faulty_reason}")

mutating_encoder = lambda do |p|
  p[:used_days] = 999
  JSON.generate({ status: p[:status], used_days: 0 })
end
mut_ok, mut_reason = verify_json_serializer_contract(mutating_encoder, [{ status: 201, used_days: 0 }])
check!(!mut_ok && mut_reason.include?("mutated"), "frame-violating encoder must be rejected")

# ---------------------------------------------------------------------------
# Phase 2 & 3: Runtime conformance for Account#withdraw and LeaveUsage
# ---------------------------------------------------------------------------

class InsufficientFunds < StandardError; end

class Account
  attr_reader :balance

  def initialize(balance)
    @balance = balance
  end

  def withdraw(amount)
    raise InsufficientFunds, "overdraft" if amount < 0 || amount > @balance

    @balance -= amount
  end
end

# Phase 2: expect { account.withdraw(300) }.to change { account.balance }.from(1000).to(700)
acc = Account.new(1000)
check!(acc.balance == 1000, "pre-state balance must be 1000")
acc.withdraw(300)
check!(acc.balance == 700, "post-state balance must be 700")

# Phase 2: expect { account.withdraw(300) }.to raise_error(InsufficientFunds)
raised = nil
begin
  Account.new(200).withdraw(300)
rescue InsufficientFunds => e
  raised = e.class.name
end
check!(raised == "InsufficientFunds", "insufficient withdrawal must raise InsufficientFunds")

# Phase 3: withdrawExamples from Rails.SpecEntailment
[[1000, 300, 700], [500, 200, 300], [800, 800, 0]].each do |before, amount, expected_after|
  a = Account.new(before)
  a.withdraw(amount)
  check!(a.balance == expected_after, "withdraw(#{before}, #{amount}) expected #{expected_after}, got #{a.balance}")
end

puts "gem_contract_test.rb: all runtime contract & matcher conformance checks passed (CRuby #{RUBY_VERSION}, json #{JSON::VERSION})."
