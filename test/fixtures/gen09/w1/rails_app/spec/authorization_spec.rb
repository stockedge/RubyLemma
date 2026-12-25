# frozen_string_literal: true

require_relative "../config/environment"
require_relative "../app/services/gen09_w1_authorization"

RSpec.describe Gen09W1Authorization do
  it "allows the minimum training amount" do
    expect(Gen09W1Authorization.allowed?(0)).to eq(true)
  end

  it "allows a training amount below the limit" do
    expect(Gen09W1Authorization.allowed?(500)).to eq(true)
  end

  it "allows the held out boundary amount" do
    expect(Gen09W1Authorization.allowed?(1000)).to eq(true)
  end

  it "denies the held out amount above the limit" do
    expect(Gen09W1Authorization.allowed?(1001)).not_to eq(true)
  end
end
