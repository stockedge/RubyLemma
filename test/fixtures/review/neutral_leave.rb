# frozen_string_literal: true

# Neutral leave-approval fixture used by the independent-oracle and mutation
# regression tests. It contains no customer or internal policy data.
module NeutralLeave
  module_function

  def authorized?(actor_id, owner_id)
    actor_id == owner_id
  end

  def settle(total:, used:, requested:)
    return { accepted: false, used: used, status: 422 } if requested <= 0
    return { accepted: false, used: used, status: 422 } if used + requested > total

    { accepted: true, used: used + requested, status: 200 }
  end

  def transition(state, action)
    case action.fetch("type")
    when "submit"
      state.merge("submitted" => true)
    when "approve"
      return state unless state["submitted"] && !state["approved"]

      state.merge("approved" => true)
    when "reject"
      return state unless state["submitted"]

      state.merge("rejected" => true)
    else
      raise ArgumentError, "unknown action"
    end
  end

  def effects_for(approved)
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
