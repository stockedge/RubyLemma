# frozen_string_literal: true

class RequestsController < ApplicationController
  def create
    return head :forbidden unless ApprovalPolicy.can_request?(current_user, params[:tenant_key])

    request = ApprovalService.create!(
      actor: current_user,
      tenant_key: params[:tenant_key],
      amount: params.fetch(:amount)
    )
    render json: {
      request_id: request.id,
      tenant_key: request.tenant_key,
      amount: request.amount,
      status: request.status
    }, status: :created
  end

  def approve
    request = ApprovalRequest.find(params[:request_id])
    return head :forbidden unless ApprovalPolicy.can_approve?(current_user, request)

    approved, replayed = ApprovalService.approve!(actor: current_user, request: request)
    render json: {
      request_id: approved.id,
      tenant_key: approved.tenant_key,
      status: approved.status,
      replayed: replayed
    }, status: :ok
  end
end
