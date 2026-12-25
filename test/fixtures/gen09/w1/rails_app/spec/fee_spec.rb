# frozen_string_literal: true

require_relative "../config/environment"
require_relative "../app/services/gen09_w1_fee"

RSpec.describe Gen09W1Fee do
  it "charges the base formula for the first training amount" do
    expect(Gen09W1Fee.fee(100)).to eq(13)
  end

  it "charges the base formula for the second training amount" do
    expect(Gen09W1Fee.fee(250)).to eq(28)
  end

  it "charges the held out evaluation amount" do
    expect(Gen09W1Fee.fee(500)).to eq(53)
  end

  it "does not overcharge the held out evaluation amount" do
    expect(Gen09W1Fee.fee(500)).not_to eq(54)
  end
end
