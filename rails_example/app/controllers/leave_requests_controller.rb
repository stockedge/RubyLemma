# frozen_string_literal: true

# Leave is requested by its owner and approved by someone else. `create` only records a pending
# request; the balance changes in `approve`, so nobody can both ask for and grant the same leave.
# Who may do what is decided by Authorization.authorize_leave (Lean), never by role checks here.
class LeaveRequestsController < ApplicationController
  SERVER_LEAVE_POLICY = PaidLeave::LeavePolicy.new(5, 6, false)

  LEAVE_ACTIONS = {
    view: Authorization::LeaveAction::View.new,
    request: Authorization::LeaveAction::Request.new,
    approve: Authorization::LeaveAction::Approve.new
  }.freeze

  def balance
    owner = Employee.find(required_param(:employee_id))
    return render_leave_denied(:view, owner) unless leave_allowed?(:view, owner)

    remaining = PaidLeave.remaining_leave(owner.annual_leave_total, owner.leave_used)
    render(
      json: {
        employee_id: owner.id,
        remaining_days: remaining,
        carryover_days: PaidLeave.carryover_days(remaining, SERVER_LEAVE_POLICY)
      },
      status: :ok
    )
  end

  def create
    owner = Employee.find(required_param(:employee_id))
    return render_leave_denied(:request, owner) unless leave_allowed?(:request, owner)

    requested_days = parse_strict_nat(required_param(:requested_days), "requested_days")
    request_key = parse_request_key(params.fetch(:idempotency_key, nil))

    # The retry lookup and the write share the owner's lock, so two concurrent sends of the same
    # idempotency_key cannot both miss the lookup and each create a request.
    owner.with_leave_lock do
      existing = request_key && LeaveRequest.find_by_request_key(owner.id, request_key)
      if existing
        existing.ensure_same_payload!(requested_days)
        return render(json: pending_body(existing), status: :ok)
      end

      # Early feedback only; the decisive evaluation happens again at approval time.
      case evaluate_leave(owner, requested_days)
      in PaidLeave::LeaveDecision::Approved[_]
        request = LeaveRequest.create_pending!(employee_id: owner.id, requested_days: requested_days, request_key: request_key)
        LeaveAuditLog.append(event: :leave_requested, actor_id: current_user.id, employee_id: owner.id, request_id: request.id)
        render(json: pending_body(request), status: :created)
      in PaidLeave::LeaveDecision::Rejected[reason]
        render(json: { status: "rejected", reason: reason, remaining_days: owner.remaining_leave }, status: :unprocessable_content)
      end
    end
  end

  def approve
    request = LeaveRequest.find(required_param(:request_id))
    owner = Employee.find(request.employee_id)
    # Roles and departments are never mutated after construction, so deciding outside the lock
    # sees the same facts as deciding inside it, and a denied caller cannot hold the owner's lock.
    return render_leave_denied(:approve, owner, request) unless leave_allowed?(:approve, owner)

    owner.with_leave_lock do
      # A retry of an already-approved request returns the recorded result without consuming again.
      return render(json: approval_body(request), status: :ok) if request.approved?

      case evaluate_leave(owner, request.requested_days)
      in PaidLeave::LeaveDecision::Approved[remaining_after]
        owner.consume_leave_days!(request.requested_days)
        request.mark_approved!(approver_id: current_user.id, remaining_after: remaining_after, leave_used_after: owner.leave_used)
        LeaveAuditLog.append(event: :leave_approved, actor_id: current_user.id, employee_id: owner.id, request_id: request.id)
        render(json: approval_body(request), status: :ok)
      in PaidLeave::LeaveDecision::Rejected[reason]
        LeaveAuditLog.append(
          event: :leave_approval_rejected, actor_id: current_user.id, employee_id: owner.id,
          request_id: request.id, detail: reason
        )
        render(json: { status: "rejected", reason: reason, remaining_days: owner.remaining_leave }, status: :unprocessable_content)
      end
    end
  end

  private

  def leave_allowed?(action_name, owner)
    Authorization.authorize_leave(
      current_user.to_verified_leave_party,
      LEAVE_ACTIONS.fetch(action_name),
      owner.to_verified_leave_party
    )
  end

  # A caller who may not even view the owner's leave gets the same 404 as for a missing id.
  def render_leave_denied(action_name, owner, request = nil)
    LeaveAuditLog.append(
      event: :leave_access_denied, actor_id: current_user.id, employee_id: owner.id,
      request_id: request&.id, detail: action_name.to_s
    )
    return render_not_found unless leave_allowed?(:view, owner)

    render(json: { error: "forbidden" }, status: :forbidden)
  end

  def evaluate_leave(owner, requested_days)
    PaidLeave.evaluate_leave_request(
      owner.annual_leave_total, owner.leave_used, requested_days, owner.tenure_months, SERVER_LEAVE_POLICY
    )
  end

  def parse_request_key(raw)
    return nil if raw.nil?
    unless LeanRuntime::INSTANCE_OF.bind_call(raw, String) && LeaveRequest::REQUEST_KEY_PATTERN.match?(raw)
      raise BadInputError, "idempotency_key must be 1-64 characters of A-Z a-z 0-9 _ -"
    end

    raw
  end

  def pending_body(request)
    { request_id: request.id, status: request.status, requested_days: request.requested_days }
  end

  def approval_body(request)
    {
      status: "approved",
      request_id: request.id,
      remaining_after: request.remaining_after,
      leave_used: request.leave_used_after
    }
  end
end
