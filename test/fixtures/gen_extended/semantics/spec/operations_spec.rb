require_relative "../operations"
RSpec.describe Operations do
  it { expect(Operations.public_send(:double, 2)).to inside_band(3, 5) }
  it { expect(Operations.double(-3)).to eq(-6) }
  it { expect(Operations.double(4)).to eq(8) }
  it { expect(Operations.twice(3)).to eq(6) }
  it { expect(Operations.twice(-1)).to eq(-2) }
  it { expect(Operations.total(2)).to eq(4) }
  it { expect(Operations.total(-4)).to eq(-8) }
end
