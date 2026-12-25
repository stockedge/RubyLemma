# frozen_string_literal: true

require_relative "discount_pricing"

RSpec.describe DiscountPricing do
  it "gives 90 JPY for 100 JPY at 10 percent off" do
    expect(DiscountPricing.discounted_price(100, 10)).to eq(90)
  end
end
