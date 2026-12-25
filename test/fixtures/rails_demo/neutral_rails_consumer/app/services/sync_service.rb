# frozen_string_literal: true

class SyncService
  class NotApprovedError < StandardError; end

  def self.sync!(actor:, request:)
    raise ApprovalPolicy::Denied, "forbidden" unless ApprovalPolicy.can_sync?(actor, request)
    raise NotApprovedError, "request must be approved before sync" unless request.approved?

    existing = SyncRecord.find_by(tenant_key: request.tenant_key, request_id: request.id)
    return [existing, true] if existing

    ApprovalRequest.transaction do
      record = SyncRecord.create!(
        tenant_key: request.tenant_key,
        request_id: request.id,
        status: "synced"
      )
      AuditEvent.create!(
        tenant_key: request.tenant_key,
        actor_id: actor.id,
        request_id: request.id,
        event: "synced"
      )
      [record, false]
    end
  end
end
