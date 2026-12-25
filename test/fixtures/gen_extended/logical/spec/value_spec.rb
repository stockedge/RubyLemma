require_relative "../value"
RSpec.describe Scale do
  it { expect(Scale.call(0)).to eq(0).or(be_negative) }
  it { expect(Scale.call(2)).to (be > 3).and(be_between(2, 6).exclusive) }
  it { expect(Scale.call(-2)).to be_even & (be_negative | eq(0)) }
  it { expect(Scale.call(1)).not_to be_odd }
end
