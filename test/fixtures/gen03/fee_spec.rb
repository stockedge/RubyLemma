# frozen_string_literal: true
class ExampleRate
  def self.fee(x)
    x.div(10)
  end
end

RSpec.describe ExampleRate do
  it("100") { expect(ExampleRate.fee(100)).to eq(10) }
  it("200") { expect(ExampleRate.fee(200)).to eq(20) }
  it("500") { expect(ExampleRate.fee(500)).to eq(50) }
end
