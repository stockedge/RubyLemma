# frozen_string_literal: true

require_relative "../app/policies/approval_policy"

Actor = Data.define(:id, :role, :tenant_key)
Request = Data.define(:id, :tenant_key, :requester_id)

RSpec.describe ApprovalPolicy do
  it "allows only a same-tenant member to request" do
    member = Actor.new(1, "member", "tenant_a")
    manager = Actor.new(2, "manager", "tenant_a")
    expect(ApprovalPolicy.can_request?(member, "tenant_a")).to eq(true)
    expect(ApprovalPolicy.can_request?(manager, "tenant_a")).to eq(false)
    expect(ApprovalPolicy.can_request?(member, "tenant_b")).to eq(false)
    expect(ApprovalPolicy.can_request?(nil, "tenant_a")).to eq(false)
  end
end
