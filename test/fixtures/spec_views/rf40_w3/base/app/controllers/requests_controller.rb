# frozen_string_literal: true

class RequestsController < ApplicationController
  def create
    amount = params.fetch(:amount, 0)
    return head :bad_request unless amount <= 100

    render json: { within_limit: true, amount: amount }, status: :ok
  end

  def approve
    request = ApprovalService.approve!(
      role: params[:role],
      tenant_id: params[:tenant_id],
      used: params[:used],
      actor_id: params[:actor_id],
      request_id: params[:request_id]
    )
    render json: {
      request_id: request.id,
      status: request.status,
      used: request.used,
      approved_by: request.approved_by
    }, status: :ok
  end
end
