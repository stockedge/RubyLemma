# frozen_string_literal: true

require_relative "amount_approval_rule"

RSpec.describe NeutralAmountApprovalRule do
  it "approves non-negative integer amounts up to 100_000 JPY" do
    expect(NeutralAmountApprovalRule.approvable?(0)).to eq(true)
    expect(NeutralAmountApprovalRule.approvable?(50_000)).to eq(true)
    expect(NeutralAmountApprovalRule.approvable?(100_000)).to eq(true)
  end

  it "rejects amounts exceeding 100_000 JPY and negative amounts" do
    expect(NeutralAmountApprovalRule.approvable?(100_001)).to eq(false)
    expect(NeutralAmountApprovalRule.approvable?(-1)).not_to eq(true)
  end

  it "handles pending future currency rule" do
    pending "multi-currency conversion not specified yet"
    expect(NeutralAmountApprovalRule.approvable?(200_000)).to eq(true)
  end

  it "contains an unsupported matcher outside initial equality scope" do
    expect(NeutralAmountApprovalRule.approvable?(1_000)).to satisfy { |value| value == true }
  end
end
