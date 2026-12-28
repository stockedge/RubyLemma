# frozen_string_literal: true

# Neutral leave policy fixture for Issue #36 RF36.W1-W3 / RF.36.C1.
# The independent expectations live in independent_expectation.json and are
# never generated from this implementation.
module Rf36NeutralPolicy
  module_function

  def approve?(role:, actor_tenant:, request_tenant:, actor_id:, requester_id:,
               total:, used:, requested:)
    [total, used, requested, actor_id, requester_id].each do |value|
      raise ArgumentError, "expected integer input" unless value.is_a?(Integer)
    end
    raise ArgumentError, "total must be non-negative" if total.negative?
    raise ArgumentError, "used must be non-negative" if used.negative?
    raise ArgumentError, "used must not exceed total" if used > total
    raise ArgumentError, "requested must be positive" unless requested.positive?

    return false unless role == "manager"
    return false unless actor_tenant == request_tenant
    return false if actor_id == requester_id

    requested <= total - used
  end

  def effects_for(approved:)
    effects = ["request_read", "employee_read"]
    effects << "request_update" if approved
    effects << "audit_insert"
    effects << (approved ? "transaction_commit" : "transaction_rollback")
    effects
  end

  def convert(actor_id, request_id)
    { actor: actor_id, request: request_id }
  end
end
