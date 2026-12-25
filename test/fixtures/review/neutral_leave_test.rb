# frozen_string_literal: true

require "minitest/autorun"
require_relative "neutral_leave"

class NeutralLeaveTest < Minitest::Test
  def test_authorization_requires_the_owner
    assert NeutralLeave.authorized?(7, 7)
    refute NeutralLeave.authorized?(8, 7)
  end

  def test_settlement_accepts_an_exact_fit_and_rejects_over_the_cap
    assert_equal({ accepted: true, used: 10, status: 200 }, NeutralLeave.settle(total: 10, used: 4, requested: 6))
    assert_equal({ accepted: false, used: 4, status: 422 }, NeutralLeave.settle(total: 10, used: 4, requested: 7))
  end

  def test_state_transition_only_approves_after_submission
    submitted = NeutralLeave.transition({ "submitted" => true }, { "type" => "approve" })
    assert_equal true, submitted["approved"]
    untouched = NeutralLeave.transition({ "submitted" => false }, { "type" => "approve" })
    refute untouched["approved"]
  end

  def test_transaction_effects_commit_after_update
    effects = NeutralLeave.effects_for(true)
    assert_equal %w[request_read employee_read request_update audit_insert transaction_commit], effects
    assert_equal "transaction_rollback", NeutralLeave.effects_for(false).last
  end

  def test_converter_preserves_argument_positions
    assert_equal({ actor: 7, request: 11 }, NeutralLeave.convert(7, 11))
  end
end
