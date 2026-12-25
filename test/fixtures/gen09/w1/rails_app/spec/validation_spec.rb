# frozen_string_literal: true

require_relative "../config/environment"
require_relative "../app/services/gen09_w1_validation"

RSpec.describe Gen09W1Validation do
  it "accepts the minimum training quantity" do
    expect(Gen09W1Validation.valid_quantity?(1)).to eq(true)
  end

  it "accepts the maximum training quantity" do
    expect(Gen09W1Validation.valid_quantity?(50)).to eq(true)
  end

  it "rejects the held out zero quantity" do
    expect(Gen09W1Validation.valid_quantity?(0)).not_to eq(true)
  end

  it "rejects the held out quantity above the limit" do
    expect(Gen09W1Validation.valid_quantity?(51)).to eq(false)
  end
end
