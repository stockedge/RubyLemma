# frozen_string_literal: true

class LeaveRequestsController < ApplicationController
  before_action :authenticate_user!

  def balance
    owner = Employee.find(params[:employee_id])
    return head :forbidden unless LeavePolicy.authorize_leave?(current_user, owner)

    render json: { remaining: PaidLeave.remaining_leave(owner.annual_leave_total, owner.leave_used) }, status: :ok
  end

  def create
    owner = Employee.find(params[:employee_id])
    return head :forbidden unless LeavePolicy.authorize_leave?(current_user, owner)

    amount = params.fetch(:amount, 0)
    return head :bad_request unless amount <= 250

    fee = FeeService.fee(amount)
    note = "approval is documented only in this note"
    render json: { fee: fee, note: note }, status: :ok
  end

  def approve
    request = LeaveRequest.find(params[:request_id])
    return head :forbidden unless legacy_authorized?(current_user)
    return head :forbidden unless LeavePolicy.authorize_leave?(current_user, request.owner)

    mark_approved!(request)
    render json: { status: request.approved? ? "approved" : "pending" }, status: :ok
  end

  def dynamic_authorize!(user, action)
    public_send(action, user)
  end

  private

  def legacy_authorized?(_user)
    true
  end

  def mark_approved!(request)
    request.update!(approved_by_id: current_user.id, request_key: params[:idempotency_key])
  end

  def authenticate_user!
    head :unauthorized unless current_user
  end
end
