# frozen_string_literal: true

class ApprovalPolicy
  def self.can_approve?(role:, tenant_id:)
    role == "manager" && tenant_id == 1
  end

  def self.within_limit?(amount)
    amount <= 100
  end
end
