# frozen_string_literal: true

# Neutral approval fixture. A request is approved only when it is not blocked,
# the approver is not the requester, and the amount is within the approver's
# limit. The matrix uses it to compare approval-policy verification methods.
module NeutralApproval
  def self.approve?(requester_id:, approver_id:, amount_cents:, limit_cents:, blocked:)
    return false if blocked
    return false if requester_id == approver_id
    return false if amount_cents.negative?

    amount_cents <= limit_cents
  end
end
