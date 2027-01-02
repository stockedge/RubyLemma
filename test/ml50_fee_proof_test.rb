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
    expected_profiles = %w[
      python_3_12 c_17 cpp_20 java_21 csharp_12 javascript_es2024 dotnet_vb_16_9
      sqlite_3 rust_1 go_1_22 fortran_2018 ruby_4 perl_5_42_integer assembly_x86_64
      kotlin_2_2_21 lua_5_4_8 vbscript_wsh typescript_5 scala_3_3_6
    ]
    expected_theorems = expected_profiles.flat_map do |profile|
      names = %w[ir round_trip].map { |direction| "fee_#{profile}_#{direction}" }
      names.concat(%w[ir round_trip].map { |direction| "signed_fee_#{profile}_#{direction}" }) if
        %w[javascript_es2024 typescript_5].include?(profile)
      names
    end
    assert_equal 42, expected_theorems.length
    assert_equal expected_theorems.length, expected_theorems.uniq.length
    assert_equal expected_theorems.sort, rows.map { |r| r.fetch("theorem") }.sort
    signed = rows.select { |r| r["signed_zero"] }
    assert_equal [
      ["javascript", "javascript_es2024", "signed_fee_javascript_es2024_ir"],
      ["javascript", "javascript_es2024", "signed_fee_javascript_es2024_round_trip"],
      ["typescript", "typescript_5", "signed_fee_typescript_5_ir"],
      ["typescript", "typescript_5", "signed_fee_typescript_5_round_trip"]
    ], signed.map { |r| [r.fetch("language"), r.fetch("profile"), r.fetch("theorem")] }.sort
    assert_equal expected_profiles.sort, rows.map { |r| r.fetch("profile") }.uniq.sort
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

  def test_replay_comparison_ignores_only_elapsed_timeout_budget
    recorded = {
      "runs" => [{ "commands" => [
        { "argv" => ["cc", "-o", "batch"], "exit_code" => 0, "timeout" => false,
          "timeout_ms" => 300_000, "timeout_factor" => 5,
          "stdout_sha256" => "a" * 64, "stderr_sha256" => "b" * 64 },
        { "argv" => ["batch"], "exit_code" => 0, "timeout" => false,
          "timeout_ms" => 299_000, "timeout_factor" => 5,
          "stdout_sha256" => "c" * 64, "stderr_sha256" => "d" * 64 }
      ] }]
    }
    replay = Marshal.load(Marshal.dump(recorded))
    replay.fetch("runs").first.fetch("commands").last["timeout_ms"] = 298_500
    assert_equal Proof.comparable(recorded), Proof.comparable(replay)

    mutations = [
      ->(commands) { commands.first["timeout_ms"] = 299_999 },
      ->(commands) { commands.last["timeout_factor"] = 4 },
      ->(commands) { commands.last.delete("timeout_ms") },
      ->(commands) { commands.last["timeout_ms"] = 0 },
      ->(commands) { commands.last["timeout_ms"] = 300_001 },
      ->(commands) { commands.last["elapsed_ms"] = 500 }
    ]
    mutations.each do |mutate|
      invalid = Marshal.load(Marshal.dump(recorded))
      mutate.call(invalid.fetch("runs").first.fetch("commands"))
      assert_raises(RuntimeError) { Proof.comparable(invalid) }
    end

    no_timeout_metadata = Marshal.load(Marshal.dump(recorded))
    no_timeout_metadata.fetch("runs").first.fetch("commands").each do |command|
      command.delete("timeout_ms")
      command.delete("timeout_factor")
    end
    refute_equal Proof.comparable(recorded), Proof.comparable(no_timeout_metadata)

    changed_output = Marshal.load(Marshal.dump(recorded))
    changed_output.fetch("runs").first.fetch("commands").last["stdout_sha256"] = "e" * 64
    refute_equal Proof.comparable(recorded), Proof.comparable(changed_output)
  end
end
