# frozen_string_literal: true

# Neutral Rails-shaped tenant authorization policy fixture for AXON-03.
module Axon03Neutral
  module TenantAuthorizationPolicy
    def self.allowed?(role:, actor_tenant_id:, resource_tenant_id:)
      role_is_admin = role.to_s == "admin"
      eval_expression(role_is_admin, actor_tenant_id, resource_tenant_id)
    end

    def self.eval_expression(role_is_admin, actor_tenant_id, resource_tenant_id)
      role_is_admin && actor_tenant_id == resource_tenant_id
    end
  end
end
