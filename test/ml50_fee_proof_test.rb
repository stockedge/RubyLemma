# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_fee_proof"

class ML50FeeProofTest < Minitest::Test
  Proof = ML50::FeeProof

  def report
    JSON.parse(File.binread(File.expand_path("../audit/ml50-conformance-91.json", __dir__)))
  end

  def test_each_direction_is_checked_and_mutations_fail_in_lean
    rows = Proof.contracts(report)
    assert_equal 34, rows.map { |r| r.fetch("theorem") }.uniq.size
    signed = rows.select { |r| r["signed_zero"] }
    assert_equal %w[javascript javascript typescript typescript], signed.map { |r| r["language"] }.sort
    assert_equal 15, rows.group_by { |r| r.fetch("profile") }.size
    Proof.verify(rows)
    rows.each { |row| assert_empty row.fetch("axioms") - ML50::ProfileReplay::STANDARD_AXIOMS }
    lost_sign = signed.first.dup
    lost_sign["type"] = lost_sign.fetch("type").sub("ConformanceFee.signedCharge u q",
                                                  "(.ok (.int (ConformanceFee.charge u q)), some false)")
    assert_match(/type mismatch/i, assert_raises(RuntimeError) { Proof.verify([lost_sign]) }.message)
    { ".mul" => ".add", ".le" => ".lt" }.each do |old, replacement|
      row = rows.first.dup
      row["type"] = row.fetch("type").sub(old, replacement)
      error = assert_raises(RuntimeError) { Proof.verify([row]) }
      assert_match(/type mismatch/i, error.message)
    end
  end

  def test_stale_input_and_unsupported_nodes_are_rejected
    data = report
    data["reports"].first.fetch("expressions")["emitted"] = "0"
    assert_raises(RuntimeError) { Proof.contracts(data) }
    data["reports"].pop
    assert_raises(RuntimeError) { Proof.contracts(data) }
    assert_raises(RuntimeError) { Proof.term("kind" => "lit", "value" => 1.0) }
    assert_raises(RuntimeError) { Proof.term("kind" => "var", "name" => "other") }
    assert_raises(RuntimeError) { Proof.term("kind" => "var", "name" => "qty", "extra" => true) }
  end

  def test_incomplete_or_stale_runs_cannot_supply_proof_inputs
    [
      ->(s) { s["registered_suite_passed"] = false },
      ->(s) { s["sha256"]["lib/ml50/native_batch.rb"] = "0" * 64 },
      ->(s) { s["reports"].first["runs"].clear },
      ->(s) { s["reports"].first["runs"].first["commands"].clear },
      ->(s) { s["reports"].first["runs"].first["commands"].first["timeout"] = true },
      ->(s) { s["reports"].first["runs"].last["inputs_sha256"] = "0" * 64 },
      ->(s) { s["reports"].first["pbt"]["valid_passed"] = 99 },
      ->(s) { s["reports"].first["differential"]["checked_rows"] = 0 },
      ->(s) { s["reports"].first["probe_status"] = "unavailable" },
      ->(s) { s["reports"].first["counterexamples"]["operator"]["observation"]["operator"] = 999 }
    ].each do |mutate|
      data = report
      mutate.call(data)
      assert_raises(RuntimeError) { Proof.contracts(data) }
    end
  end

  def test_real_ruby_replay_detects_a_well_formed_but_false_output_digest
    # Runtime versions differ across CI hosts. Use a local execution as baseline.
    row = ML50::Conformance.verify_language("ruby", **ML50::Assurance.default_fixture_for("ruby"))
    row["probe_status"] = "matched"
    row["versions"] = ML50::ProfileProbe.compare("ruby_4").fetch("commands").filter_map { |c| c["version"] }
    data = { "reports" => [row] }
    assert_equal ["ruby"], Proof.replay!(data).keys
    row["runs"].first["commands"].last["stdout_sha256"] = "0" * 64
    assert_match(/native replay differs/, assert_raises(RuntimeError) { Proof.replay!(data) }.message)
  end
end
