require_relative "../setup"
RSpec.describe Submit do
  it { expect { perform_enqueued_jobs { Submit.run(1) } }.to change { Receipt.count }.by(1).and change { Entry.count }.by(1) }
  it { expect { perform_enqueued_jobs { Submit.run(2) } }.to change { Receipt.count }.by(2).and change { Entry.count }.by(2) }
  it do
    expect(Sink).to receive(:first).with(1).ordered
    expect(Sink).to receive(:last).ordered
    Sink.publish(1)
  end
end
