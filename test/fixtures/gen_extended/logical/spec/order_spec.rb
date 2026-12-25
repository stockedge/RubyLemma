require_relative "../order"
RSpec.describe Stream do
  it do
    expect(Stream).to receive(:step).twice.ordered
    expect(Stream).to receive(:audit)
    expect(Stream).to receive(:finish).ordered
    Stream.run(2)
  end
  it do
    expect(Stream).to receive(:step).ordered
    expect(Stream).to receive(:step).ordered
    expect(Stream).to receive(:finish).ordered
    expect(Stream).to receive(:audit)
    Stream.run(2)
  end
end
