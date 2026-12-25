# frozen_string_literal: true

class LeaveRequestsController < ApplicationController
  before_action :authenticate_user!

  def balance
    owner = Employee.find(params[:employee_id])
    actor = current_user
    return head :forbidden unless actor.role == "manager" && actor.department == owner.department

    render json: { remaining: owner.annual_leave_total - owner.leave_used }, status: :ok
  end

  def create
    owner = Employee.find(params[:employee_id])
    actor = current_user
    return head :forbidden unless actor.role == "manager" && actor.department == owner.department

    amount = params.fetch(:amount, 0)
    return head :bad_request unless amount <= 250

    fee = FeeService.fee(amount)
    request_time = Time.now
    request_key = SecureRandom.hex(8)
    quote = ExternalGateway.quote(amount)
    render json: { fee: fee, request_key: request_key, quote: quote, at: request_time.to_i }, status: :ok
  end

  def approve
    request = LeaveRequest.find(params[:request_id])
    owner = request.owner
    actor = current_user
    return head :forbidden unless actor.role == "manager" && actor.department == owner.department

    approved_by_id = request.approved_by_id
    return head :conflict unless approved_by_id == 0

    LeaveRequest.transaction do
      AuditCallback.before_approval(request)
      mark_approved!(request)
    end
    render json: { status: request.approved? ? "approved" : "pending" }, status: :ok
  end

  private

  def mark_approved!(request)
    request.update!(approved_by_id: current_user.id, request_key: params[:idempotency_key])
  end

  def authenticate_user!
    head :unauthorized unless current_user
  end
end
