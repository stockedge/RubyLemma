# frozen_string_literal: true

# Normal Minitest oracle for the RF36 neutral tenant-scoped leave policy.
# The expectations are fixed in independent_expectation.json; this file is not
# shared with the model, proof, IR, or Rails probe oracles.
require "minitest/autorun"
require_relative "neutral_policy"

class NeutralPolicyTest < Minitest::Test
  def call_policy(**overrides)
    args = {
      role: "manager",
      actor_tenant: "tenant-a",
      request_tenant: "tenant-a",
      actor_id: 2,
      requester_id: 1,
      total: 10,
      used: 4,
      requested: 6
    }.merge(overrides)
    Rf36NeutralPolicy.approve?(**args)
  end

  def test_other_tenant_manager_is_denied
    refute call_policy(actor_tenant: "tenant-b")
    refute call_policy(role: "member")
    refute call_policy(actor_id: 2, requester_id: 2)
  end

  def test_balance_boundary_exact_is_allowed_and_one_over_is_denied
    assert_equal true, call_policy(total: 10, used: 4, requested: 6)
    assert_equal false, call_policy(total: 10, used: 4, requested: 7)
  end

  def test_invalid_inputs_raise_argument_error
    [
      { requested: 0 },
      { requested: "6" },
      { total: -1 },
      { total: 10, used: 11 },
      { used: -1 }
    ].each do |invalid|
      error = assert_raises(ArgumentError) { call_policy(**invalid) }
      assert_equal "ArgumentError", error.class.name
    end
  end

  def test_ordered_effects_for_approved_and_rejected
    assert_equal %w[request_read employee_read request_update audit_insert transaction_commit],
                 Rf36NeutralPolicy.effects_for(approved: true)
    assert_equal %w[request_read employee_read audit_insert transaction_rollback],
                 Rf36NeutralPolicy.effects_for(approved: false)
  end

  def test_converter_preserves_argument_positions
    assert_equal({ actor: 11, request: 7 }, Rf36NeutralPolicy.convert(11, 7))
  end
end
