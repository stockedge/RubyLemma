# frozen_string_literal: true

class SyncJob
  def self.perform(actor:, request_id:)
    request = ApprovalRequest.find(request_id)
    SyncService.sync!(actor: actor, request: request)
  end
end
