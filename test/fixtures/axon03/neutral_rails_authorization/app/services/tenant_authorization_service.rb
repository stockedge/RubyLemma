# frozen_string_literal: true

require_relative "../policies/tenant_authorization_policy"

# Neutral Rails-shaped service around the authorization policy and a small
# in-memory database store. The store records every update attempt.
module Axon03Neutral
  class DecisionStore
    attr_reader :writes

    def initialize
      @writes = []
    end

    def update!(entry)
      @writes << entry
    end
  end

  module TenantAuthorizationService
    def self.call(role:, actor_tenant_id:, resource_tenant_id:, resource_id: "resource-1", store:)
      allowed = TenantAuthorizationPolicy.allowed?(
        role: role,
        actor_tenant_id: actor_tenant_id,
        resource_tenant_id: resource_tenant_id
      )
      if allowed
        store.update!({ "resource_id" => resource_id, "decision" => "approved" })
      end
      { "allowed" => allowed, "db_writes" => store.writes.length }
    end
  end
end
