# frozen_string_literal: true

require_relative "neutral_rules"

RSpec.describe "neutral GEN-02 grouping fixture" do
  it "keeps duplicate integer-to-boolean expectations" do
    expect(NeutralAmountRule.approve?(100)).to eq(true)
    expect(NeutralAmountRule.approve?(100)).to eq(true)
    expect(NeutralAmountRule.approve?(-1)).to eq(false)
    expect(NeutralAmountRule.approve?(3)).to eq(true)
  end

  it "keeps integer-to-integer and negative expectations" do
    expect(NeutralAmountRule.fee?(250)).to eq(25)
    expect(NeutralAmountRule.fee?(250)).not_to eq(0)
  end

  it "keeps same method name on a different class separate" do
    expect(NeutralLeaveRule.approve?(3)).to eq(true)
  end

  it "keeps different pre-states in receiver expressions separate" do
    expect(NeutralStateRule.new(:submitted).approve?(400)).to eq(true)
    expect(NeutralStateRule.new(:draft).approve?(400)).to eq(false)
  end

  it "keeps boolean input and integer input separate" do
    expect(NeutralTypeRule.sign?(1)).to eq(true)
    expect(NeutralTypeRule.sign?(true)).to eq(true)
    expect(NeutralTypeRule.sign?(false)).to eq(false)
  end

  it "keeps multi-argument expectations available for exclusion" do
    expect(NeutralAmountRule.pair?(1, 2)).to eq(3)
  end

  it "excludes skipped assertions" do
    skip "not evaluated"
    expect(NeutralAmountRule.approve?(999)).to eq(true)
  end
end
