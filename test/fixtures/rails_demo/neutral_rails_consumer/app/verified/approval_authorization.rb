# frozen_string_literal: true

# Pure authorization predicate mirrored by Rails/ApprovalAuthorization.lean.
module ApprovalAuthorization
  module_function

  def can_approve?(actor, request)
    !actor.nil? && actor.role == "manager" &&
      actor.tenant_key == request.tenant_key &&
      actor.id != request.requester_id
  end
end
