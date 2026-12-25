RSpec.describe "matcher audit fixture" do
  it "uses supported value and block matchers" do
    expect(status).to eq(200)
    expect(used).to be_truthy
    expect { approve 10, 1 }.to change { used }.from(0).to(1)
    expect { approve 10, 1 }.to raise_error(ActiveRecord::RecordInvalid)
  end

  it "uses unsupported hooks and matchers" do
    let(:used) { 0 }
    allow(service).to receive(:call)
    expect(status).to match(/ok/)
  end
end
