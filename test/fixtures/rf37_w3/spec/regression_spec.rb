# frozen_string_literal: true

# Independent RSpec regression replay for Issue #37 RF37.W3.
# The expected initial/final DB state and violation signatures come from the
# versioned catalog stored under the Issue #199 defect portfolio; this spec
# never derives expectations from the fixture implementation.

require "digest"
require "json"
require_relative "../neutral_db_app"

RF37_W3_ROOT = File.expand_path("../../../..", __dir__)
RF37_W3_CATALOG_PATH = ENV["RF37_W3_CATALOG"] ||
                       File.join(RF37_W3_ROOT, "rails_formal/defects/rf37_w3_regressions.json")
RF37_W3_CATALOG = JSON.parse(File.read(RF37_W3_CATALOG_PATH, encoding: "utf-8"))

RSpec.describe "RF37.W3 independent counterexample regressions" do
  RF37_W3_CATALOG.fetch("regressions").each do |record|
    record_id = record.fetch("id")
    scenario = record.fetch("scenario")
    actions = record.fetch("actions")
    values = record.fetch("values")
    initial_database = record.fetch("initial_database")
    expected = record.fetch("expected_actual")

    context "#{record_id} (#{scenario})" do
      it "#{record_id} buggy replay reproduces the recorded violation and database state" do
        expect(record.fetch("seed")).to be_a(Integer)
        expect(Digest::SHA256.hexdigest(JSON.generate(actions))).to eq(record.fetch("actions_sha256"))
        expect(record.fetch("initial_database")).not_to be_empty

        result = RF37W3DbApp.replay(
          scenario: scenario, actions: actions, values: values,
          mode: "buggy", initial_database: initial_database
        )
        expect(result.fetch("status")).to eq("violation")
        expect(result.fetch("violation_signature")).to eq(record.fetch("violation_signature"))
        expect(result.fetch("state")).to eq(expected.fetch("buggy").fetch("state"))
      end

      it "#{record_id} fixed replay prevents the violation and matches the independent database state" do
        result = RF37W3DbApp.replay(
          scenario: scenario, actions: actions, values: values,
          mode: "fixed", initial_database: initial_database
        )
        expect(result.fetch("status")).to eq("safe")
        expect(result.fetch("violation_signature")).to be_nil
        expect(result.fetch("state")).to eq(expected.fetch("fixed").fetch("state"))
      end
    end
  end
end
