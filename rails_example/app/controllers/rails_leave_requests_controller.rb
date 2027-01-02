# frozen_string_literal: true

class RailsLeaveRequestsController < ActionController::API
  before_action :authenticate_example_user!
  rescue_from ActiveRecord::RecordNotFound, with: -> { render json: { error: "resource not found" }, status: :not_found }
  rescue_from LeaveRequest::IdempotencyConflictError, with: -> { render json: { error: "idempotency key payload conflict" }, status: :conflict }

  SERVER_LEAVE_POLICY = PaidLeave::LeavePolicy.new(5, 6, false)

  def create
    owner = EmployeeRecord.find(record_id(params.require(:employee_id), "employee_id"))
    return head :forbidden unless leave_authorized?(Authorization::LeaveAction::Request.new, owner)

    days = StrictNat.parse(params.require(:requested_days), "requested_days")
    key = params[:idempotency_key]
    return render(json: { error: "invalid idempotency key" }, status: :bad_request) if
      !key.nil? && (!key.instance_of?(String) || !LeaveRequestRecord::REQUEST_KEY_PATTERN.match?(key))

    request = nil
    response_status = nil
    EmployeeRecord.transaction do
      owner.lock!
      if key && (request = owner.leave_request_records.find_by(request_key: key))
        request.ensure_same_payload!(days)
        response_status = :ok
      else
        decision = PaidLeave.evaluate_leave_request(
          owner.annual_leave_total, owner.leave_used, days, owner.tenure_months, SERVER_LEAVE_POLICY
        )
        unless decision.instance_of?(PaidLeave::LeaveDecision::Approved)
          response_status = :unprocessable_entity
          next
        end
        request = owner.leave_request_records.create!(requested_days: days, request_key: key)
        audit!(:leave_requested, owner, request)
        response_status = :created
      end
    end
    if response_status == :unprocessable_entity
      return render json: { status: "rejected" }, status: response_status
    end
    render json: { request_id: request.id, status: request.approved? ? "approved" : "pending",
                   requested_days: request.requested_days }, status: response_status
  rescue ArgumentError, StrictNat::InvalidError => error
    Rails.logger.error("leave create rejected input: #{error.class}: #{error.message}")
    render json: { error: "invalid requested_days" }, status: :bad_request
  end

  def approve
    request = LeaveRequestRecord.find(record_id(params.require(:request_id), "request_id"))
    owner = request.employee
    return head :forbidden unless leave_authorized?(Authorization::LeaveAction::Approve.new, owner)

    result = nil
    EmployeeRecord.transaction do
      owner.lock!
      request.lock!
      if request.approved?
        result = :retry
        next
      end
      decision = PaidLeave.evaluate_leave_request(
        owner.annual_leave_total, owner.leave_used, request.requested_days, owner.tenure_months, SERVER_LEAVE_POLICY
      )
      unless decision.instance_of?(PaidLeave::LeaveDecision::Approved)
        audit!(:leave_approval_rejected, owner, request)
        result = :rejected
        next
      end
      owner.update!(leave_used: owner.leave_used + request.requested_days)
      request.update!(approved_by_id: current_user.id,
                      remaining_after: owner.annual_leave_total - owner.leave_used,
                      leave_used_after: owner.leave_used)
      audit!(:leave_approved, owner, request)
      result = :approved
    end
    return render(json: { status: "rejected" }, status: :unprocessable_entity) if result == :rejected

    render json: { status: "approved", request_id: request.id,
                   remaining_after: request.remaining_after, leave_used: request.leave_used_after,
                   replayed: result == :retry }, status: :ok
  end

  private

  def current_user
    request.env["example.current_user"]
  end

  def record_id(raw, field)
    StrictNat.parse(raw, field)
  rescue StrictNat::InvalidError
    raise ActiveRecord::RecordNotFound
  end

  def authenticate_example_user!
    head :unauthorized unless current_user
  end

  def leave_authorized?(action, owner)
    Authorization.authorize_leave(
      current_user.to_verified_leave_party, action, owner.to_verified_leave_party
    )
  rescue ArgumentError, DepartmentName::InvalidError
    false
  end

  def audit!(event, owner, request)
    LeaveAuditRecord.create!(event: event, actor_id: current_user.id, employee_id: owner.id, request_id: request.id)
  end
end
