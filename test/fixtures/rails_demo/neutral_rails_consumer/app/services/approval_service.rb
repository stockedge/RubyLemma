# frozen_string_literal: true

class ApprovalService
  class ValidationError < StandardError; end

  def self.create!(actor:, tenant_key:, amount:)
    raise ValidationError, "tenant mismatch" unless actor.tenant_key == tenant_key

    numeric_amount = Integer(amount)
    raise ValidationError, "amount must be positive" unless numeric_amount.positive?
    raise ValidationError, "amount exceeds limit" if numeric_amount > 1000

    ApprovalRequest.transaction do
      request = ApprovalRequest.create!(
        tenant_key: tenant_key,
        requester_id: actor.id,
        amount: numeric_amount,
        status: "pending",
        approved_by_id: nil
      )
      AuditEvent.create!(
        tenant_key: tenant_key,
        actor_id: actor.id,
        request_id: request.id,
        event: "requested"
      )
      request
    end
  end

  def self.approve!(actor:, request:)
    raise ApprovalPolicy::Denied, "forbidden" unless ApprovalPolicy.can_approve?(actor, request)
    return [request, true] if request.approved?

    ApprovalRequest.transaction do
      request.update!(status: "approved", approved_by_id: actor.id)
      AuditEvent.create!(
        tenant_key: request.tenant_key,
        actor_id: actor.id,
        request_id: request.id,
        event: "approved"
      )
      [request, false]
    end
  end
end
