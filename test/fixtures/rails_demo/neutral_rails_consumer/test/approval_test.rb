# frozen_string_literal: true

require "minitest/autorun"
require_relative "../app/policies/approval_policy"

class ApprovalTest < Minitest::Test
  Actor = Data.define(:id, :role, :tenant_key)
  Request = Data.define(:id, :tenant_key, :requester_id)

  def test_manager_approval_and_sync_are_tenant_scoped
    member = Actor.new(1, "member", "tenant_a")
    manager = Actor.new(2, "manager", "tenant_a")
    foreign = Actor.new(4, "manager", "tenant_b")
    pending = Request.new(100, "tenant_a", 1)
    own = Request.new(101, "tenant_a", 2)

    assert_equal true, ApprovalPolicy.can_approve?(manager, pending)
    assert_equal false, ApprovalPolicy.can_approve?(member, pending)
    assert_equal false, ApprovalPolicy.can_approve?(foreign, pending)
    assert_equal false, ApprovalPolicy.can_approve?(manager, own)
    assert_equal false, ApprovalPolicy.can_approve?(nil, pending)

    assert_equal true, ApprovalPolicy.can_sync?(manager, pending)
    assert_equal false, ApprovalPolicy.can_sync?(member, pending)
    assert_equal false, ApprovalPolicy.can_sync?(foreign, pending)
    assert_equal false, ApprovalPolicy.can_sync?(nil, pending)
  end

  def test_extracted_approval_authorization_matches_independent_oracle
    roles = [nil, "member", "manager", "auditor"]
    tenants = [nil, "tenant_a", "tenant_b"]
    ids = [nil, 1, 2, 4]
    requests = tenants.product(ids).map do |tenant, requester_id|
      Struct.new(:tenant_key, :requester_id).new(tenant, requester_id)
    end
    actors = roles.product(tenants, ids).map do |role, tenant, id|
      Struct.new(:role, :tenant_key, :id).new(role, tenant, id)
    end
    actors.unshift(nil)

    actors.product(requests).each do |actor, request|
      expected = !actor.nil? && actor.role == "manager" &&
        actor.tenant_key == request.tenant_key && actor.id != request.requester_id
      assert_equal expected, ApprovalAuthorization.can_approve?(actor, request),
                   [actor&.to_h, request.to_h].inspect
    end
  end
end
