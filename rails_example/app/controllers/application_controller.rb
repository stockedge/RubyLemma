# frozen_string_literal: true

# Security notes for the host app:
# - ActionController::API has no CSRF protection and no rate limiting. If you authenticate with a
#   cookie session, add CSRF protection (or SameSite=Strict plus an Origin check); header-token
#   auth does not need it. Put a rate limiter (Rack::Attack, a gateway) in front of these
#   endpoints either way: approvals and payroll are cheap to hammer and expensive to undo.
# - Authentication is on by default for every action (fail-closed). A forgotten check cannot
#   leave an endpoint open; a public action has to opt out explicitly with
#   `skip_before_action :require_authenticated_user!, only: [...]`.
class ApplicationController < ActionController::API
  class BadInputError < StandardError; end

  before_action :require_authenticated_user!

  rescue_from BadInputError, with: :render_bad_request
  rescue_from Employee::NotFoundError, Document::NotFoundError, LeaveRequest::NotFoundError, with: :render_not_found
  rescue_from LeaveRequest::IdempotencyConflictError, with: :render_conflict

  private

  # Contract with the host app: returns the signed-in user, or nil when nobody is signed in.
  # The user must respond to `id` (Integer), `to_verified_role` and `to_verified_leave_party`
  # (see Employee). Raising here instead of returning nil keeps a host that forgot to implement
  # it from silently treating every request as anonymous-but-fine.
  def current_user
    raise NotImplementedError, "#{self.class.name} must implement #current_user"
  end

  def require_authenticated_user!
    return unless current_user.nil?

    render(json: { error: "authentication required" }, status: :unauthorized)
  end

  def render_bad_request(err)
    render(json: { error: err.message }, status: :bad_request)
  end

  # One response for "missing" and "not allowed to see", so ids cannot be enumerated.
  def render_not_found(_err = nil)
    render(json: { error: "resource not found" }, status: :not_found)
  end

  def render_conflict(err)
    render(json: { error: err.message }, status: :conflict)
  end

  def parse_strict_nat(raw, field_name)
    StrictNat.parse(raw, field_name)
  rescue StrictNat::InvalidError => e
    raise BadInputError, e.message
  end

  def required_param(key)
    params.fetch(key) { raise BadInputError, "missing parameter: #{key}" }
  end
end
