class LeaveRequestsController < ApplicationController
  def index
    render plain: LeaveRequest.count.to_s
  end

  def approve
    request_record = LeaveRequest.find(params[:id])
    return head :forbidden unless LeavePolicy.approve?(request_record.days, request_record.employee.leave_balance)

    request_record.approve!
    render plain: "approved"
  end
end
