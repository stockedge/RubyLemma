# frozen_string_literal: true

require_relative "../lib/rails_formal/evidence_audit"

RSpec.describe "RSpec matcher semantics for immutable integers" do
  it "compares Prism literal extraction with RSpec's actual Ruby arguments" do
    observed_literals = [16, 1000, "a\nb", :ok, "ok", nil]
    expect(observed_literals[0]).to eq(0x10)
    expect(observed_literals[1]).to eq(1_000)
    expect(observed_literals[2]).to eq("a\nb")
    expect(observed_literals[3]).to eq(:ok)
    expect(observed_literals[4]).to eq("ok")
    expect(observed_literals[5]).to eq(nil)

    records = RailsFormal::EvidenceAudit.matcher_audit(__FILE__).fetch("expectations")
    operands = records.select { |r| r.dig("actual", "source")&.start_with?("observed_literals[") }
    extracted = operands.map do |r|
      operand = r.fetch("expected")
      value = operand.fetch("value")
      operand.fetch("literal_type") == "symbol" ? value.to_sym : value
    end
    expect(extracted).to eq(observed_literals)
  end

  it "keeps the expected literal separate from a failing observation" do
    observed_status = 409
    expect do
      expect(observed_status).to eq(201)
    end.to raise_error(RSpec::Expectations::ExpectationNotMetError, /expected: 201.*got: 409/m)

    records = RailsFormal::EvidenceAudit.matcher_audit(__FILE__).fetch("expectations")
    matches = records.select do |record|
      record["matcher"] == "eq" && record.dig("actual", "source") == "observed_status"
    end
    expect(matches.size).to eq(1)
    expect(matches.first.dig("expected", "value")).to eq(201)
    expect(matches.first.fetch("preserved_on_failure")).to be(true)
  end

  it "requires a change even when both endpoints match" do
    x = 1
    expect do
      expect { x = 1 }.to change { x }.from(1).to(1)
    end.to raise_error(RSpec::Expectations::ExpectationNotMetError, /did not change/)
    expect { x = 1 }.to change { x }.by(0)
    expect { x = 1 }.not_to change { x }
  end

  it "reads the observation before and after one successful action" do
    trace = []
    x = 1
    expect { trace << :run; x = 2 }.to change { trace << x; x }.from(1).to(2)
    expect(trace).to eq([1, :run, 2])
  end

  it "propagates an action exception without reading the post-state" do
    trace = []
    expect do
      expect { trace << :run; raise ArgumentError }.to change { trace << :read; 1 }.by(0)
    end.to raise_error(ArgumentError)
    expect(trace).to eq([:read, :run])
  end

  it "retains the failed endpoints and distinguishes negation in extracted records" do
    records = RailsFormal::EvidenceAudit.matcher_audit(__FILE__).fetch("expectations")
    changes = records.select { |record| record["matcher"] == "change" }
    expect(changes.map { |record| record["positive"] }).to eq([true, true, false, true, true])
    expect(changes.first.fetch("expected")).to include("from" => 1, "to" => 1)
    expect(changes[1].dig("expected", "by")).to eq(0)
  end
end
