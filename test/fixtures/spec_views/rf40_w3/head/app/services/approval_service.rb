# frozen_string_literal: true

class ApprovalService
  class Denied < StandardError; end

  def self.approve!(role:, tenant_id:, used:, actor_id:, request_id:)
    raise Denied, "forbidden" unless ApprovalPolicy.can_approve?(role: role, tenant_id: tenant_id)

    ApprovalRequest.transaction do
      request = ApprovalRequest.find(request_id)
      request.update!(status: "approved", used: used + 1, approved_by: actor_id)
      request
    end
  end
end
