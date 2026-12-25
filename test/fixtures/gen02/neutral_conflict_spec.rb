# frozen_string_literal: true

require_relative "neutral_rules"

RSpec.describe "neutral GEN-02 conflict fixture" do
  it "asserts opposing outcomes for the same condition" do
    expect(NeutralAmountRule.approve?(500)).to eq(true)
    expect(NeutralAmountRule.approve?(500)).to eq(false)
  end

  it "asserts a polarity contradiction for the same condition" do
    expect(NeutralLeaveRule.approve?(3)).not_to eq(true)
    expect(NeutralLeaveRule.approve?(3)).to eq(true)
  end

  it "asserts both boolean exclusions for the same condition" do
    expect(NeutralTypeRule.sign?(true)).not_to eq(true)
    expect(NeutralTypeRule.sign?(true)).not_to eq(false)
  end
end
