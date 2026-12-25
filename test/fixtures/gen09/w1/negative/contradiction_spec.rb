# frozen_string_literal: true

require_relative "../rails_app/config/environment"
require_relative "../rails_app/app/services/gen09_w1_fee"

RSpec.describe Gen09W1Fee do
  it "states contradictory expectations for the same input" do
    expect(Gen09W1Fee.fee(100)).to eq(13)
    expect(Gen09W1Fee.fee(100)).to eq(14)
  end
end
