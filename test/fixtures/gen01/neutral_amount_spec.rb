# frozen_string_literal: true

RSpec.describe "Neutral amount approval rule" do
  it "keeps integer eq expectations positive and negative" do
    expect(NeutralRule.approvable?(0)).to eq(true)
    expect(NeutralRule.approvable?(100_000)).to eq(true)
    expect(NeutralRule.count(1)).not_to eq(0)
  end

  it "keeps boolean eq expectations and same-line IDs distinct" do
    expect(NeutralRule.ok?(true)).to eq(true); expect(NeutralRule.ok?(false)).not_to eq(true)
    expect(NeutralRule.ok?(true)).to eq(true)
  end

  it "records an unsupported matcher separately" do
    expect(NeutralRule.approvable?(1)).to satisfy { |value| value == true }
  end

  it "records a nonliteral input separately" do
    amount = 1
    expect(NeutralRule.approvable?(amount)).to eq(true)
  end

  it "records a pending example as not executed" do
    pending "future currency rule"
    expect(NeutralRule.approvable?(200_000)).to eq(true)
  end
end
