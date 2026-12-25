# frozen_string_literal: true

class RequestsController < ApplicationController
  include RequestsHelper

  def create
    return head :forbidden unless ApprovalPolicy.can_request?(current_user, params[:tenant_key])

    request = ApprovalRequest.create!(
      tenant_key: params[:tenant_key],
      amount: params[:amount],
      status: request_status
    )
    render json: { request_id: request.id, status: request_status }, status: :created
  end
end
