# frozen_string_literal: true

class SyncsController < ApplicationController
  def create
    request = ApprovalRequest.find(params[:request_id])
    return head :forbidden unless ApprovalPolicy.can_sync?(current_user, request)

    record, replayed = SyncService.sync!(actor: current_user, request: request)
    render json: {
      sync_id: record.id,
      request_id: request.id,
      tenant_key: request.tenant_key,
      status: record.status,
      replayed: replayed
    }, status: :ok
  end
end
