# frozen_string_literal: true

require_relative "../../../rails_example/app/verified/authorization"

# Adapts the generated Lean->Ruby authorization function to a keyword-only
# interface for the property generator. The adapter only constructs the public
# generated types; the decision remains in the generated implementation.
module PbtLeaveAuthorization
  module_function

  def authorize(actor_id:, actor_role:, actor_dept:, owner_id:, owner_role:, owner_dept:)
    actor = Authorization::LeaveParty.new(actor_id, role(actor_role, actor_dept))
    owner = Authorization::LeaveParty.new(owner_id, role(owner_role, owner_dept))
    Authorization.authorize_leave(actor, Authorization::LeaveAction::Approve.new, owner)
  end

  def role(kind, department)
    case kind
    when "admin" then Authorization::Role::Admin.new
    when "manager" then Authorization::Role::Manager.new(department)
    when "member" then Authorization::Role::Member.new(department)
    else raise ArgumentError, "unknown role #{kind.inspect}"
    end
  end
end
