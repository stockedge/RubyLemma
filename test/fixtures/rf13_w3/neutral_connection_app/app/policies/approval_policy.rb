# frozen_string_literal: true

class ApprovalPolicy
  def self.can_request?(actor, tenant_key)
    !actor.nil? && actor.role == "member" && actor.tenant_key == tenant_key &&
      ApprovalRequest.table_name == "approval_requests"
  end
end
