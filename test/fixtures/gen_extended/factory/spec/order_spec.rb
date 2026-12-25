require_relative "../setup"
RSpec.describe Order do
  let(:record) { FactoryBot.create(:order, :large) }
  it { expect(record.remaining(used: 8)).to eq(22) }
  it { expect(record.remaining(used: 3)).to eq(27) }
  it { expect(record.remaining(used: 4)).to satisfy { |n| n.even? && n.positive? } }
  it { expect { Order.generate(2) }.to change { Order.count }.by(2) }
  it { expect { Order.generate(3) }.to change { Order.count }.by_at_least(2) }
end
