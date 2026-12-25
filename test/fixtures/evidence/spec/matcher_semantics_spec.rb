# frozen_string_literal: true

RSpec::Matchers.define :be_approved do
  match { |actual| actual.approved? }
end

RSpec.describe "matcher semantics fixture" do
  it "extracts pre-state, in-flight, post-state, and expectation phases" do
    expect(status).to eq(200)
    expect { approve 10, 1 }.to change { used }.from(0).to(2)
    expect { approve 11, 1 }.to change { used }.by(0)
    expect { approve 10, 0 }.to raise_error(ActiveRecord::RecordInvalid)
  end

  it "classifies unsupported setup and custom matchers" do
    let(:used) { 0 }
    before { allow(service).to receive(:call) }
    shared_examples "a failing case" do
      expect(status).to match(/ok/)
    end

    it_behaves_like "a failing case"
    expect(status).to be_even
  end
end
