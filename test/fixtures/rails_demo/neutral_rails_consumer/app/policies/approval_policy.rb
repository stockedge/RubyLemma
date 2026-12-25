# frozen_string_literal: true

require_relative "../verified/approval_authorization"

class ApprovalPolicy
  class Denied < StandardError; end

  def self.can_request?(actor, tenant_key)
    !actor.nil? && actor.role == "member" && actor.tenant_key == tenant_key
  end

  def self.can_approve?(actor, request)
    ApprovalAuthorization.can_approve?(actor, request)
  end

  def self.can_sync?(actor, request)
    !actor.nil? && actor.role == "manager" && actor.tenant_key == request.tenant_key
  end
end
