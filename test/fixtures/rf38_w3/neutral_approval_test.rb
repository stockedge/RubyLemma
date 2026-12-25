# frozen_string_literal: true

require "minitest/autorun"
require_relative "../evaluation/neutral/approval"

# RF38.W3 baseline Minitest method. The expectations come from the neutral
# approval policy fixture, not from a mutant or converter.
class Rf38NeutralApprovalTest < Minitest::Test
  def test_blocked_requests_are_denied
    refute NeutralApproval.approve?(
      requester_id: 1, approver_id: 2, amount_cents: 5, limit_cents: 10, blocked: true
    )
  end

  def test_over_limit_is_denied
    refute NeutralApproval.approve?(
      requester_id: 1, approver_id: 2, amount_cents: 11, limit_cents: 10, blocked: false
    )
  end

  def test_equal_limit_is_approved
    assert NeutralApproval.approve?(
      requester_id: 1, approver_id: 2, amount_cents: 10, limit_cents: 10, blocked: false
    )
  end

  def test_negative_amount_is_denied
    refute NeutralApproval.approve?(
      requester_id: 1, approver_id: 2, amount_cents: -1, limit_cents: 10, blocked: false
    )
  end
end
