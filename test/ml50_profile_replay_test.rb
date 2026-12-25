# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_profile_replay"

class ML50ProfileReplayTest < Minitest::Test
  Replay = ML50::ProfileReplay

  def report
    JSON.parse(File.read(File.expand_path("../audit/ml50-profile-90.json", __dir__), encoding: "UTF-8"))
  end

  def test_a_contract_for_every_profile_and_input
    rows = Replay.contracts(report)
    assert_equal 120, rows.length
    assert_equal 120, rows.map { |r| r["theorem"] }.uniq.length
    assert_equal 4, rows.count { |r| r["guard_only"] }
    assert_equal 15, rows.count { |r| r["primitive"] == "profile" }
  end

  def test_missing_duplicated_and_stale_evidence
    [
      [/wrong probe command/, ->(r) { r["command"] = "echo passed" }],
      [/empty native output/, ->(r) { r["profiles"].first["commands"].last["stdout_sha256"] = Digest::SHA256.hexdigest("") }],
      [/incomplete profile set/, ->(r) { r["profiles"].pop }],
      [/unexpected command/, lambda { |r|
        scala = r["profiles"].find { |row| row["profile"] == "scala_3_3_6" }
        scala["commands"][1]["command"].delete("-Werror")
      }],
      [/unexpected command/, lambda { |r|
        kotlin = r["profiles"].find { |row| row["profile"] == "kotlin_2_2_21" }
        kotlin["commands"][1]["command"].delete("-Werror")
      }],
      [/incomplete profile set/, ->(r) { r["profiles"][0] = r["profiles"][1] }],
      [/incomplete runtime log/, ->(r) { r["profiles"].first["commands"].pop }],
      [/invalid runtime log/, ->(r) { r["profiles"].first["commands"].first["status"] = "timeout" }],
      [/unexpected runtime version/, ->(r) { r["profiles"].last["commands"][1]["version"] = "Version 4.1" }],
      [/stale source test\/fixtures/, ->(r) { r["profiles"].first["sha256"] = "a" * 64 }],
      [/unexpected cases/, ->(r) { r["profiles"].first["checks"].delete("null") }],
      [/observation mismatch/, ->(r) { r["profiles"].first["checks"]["zero"]["guard_only"] = false }],
      [/observation mismatch/, ->(r) { r["profiles"].first["checks"]["short_circuit"]["native"] = [false, 1] }],
      [/observation mismatch/, ->(r) { r["profiles"].last["checks"]["neg_rhs"].merge!("native" => -1, "model" => -1) }],
      [/unexpected command/, ->(r) { r["profiles"].first["commands"][1]["command"][3] = "-std=c99" }],
      [/unexpected command/, ->(r) { r["profiles"].last["commands"].last["command"][-1] = "other.js" }],
      [/invalid executable/, ->(r) { r["profiles"].first["commands"].last["command"] = ["other.exe"] }],
      [/stale source lib/, ->(r) { r["sha256"]["lib/ml50/adapters.rb"] = "0" * 64 }]
    ].each do |reason, mutate|
      input = report
      mutate.call(input)
      error = assert_raises(RuntimeError) { Replay.contracts(input) }
      assert_match reason, error.message
    end
  end

  def test_native_rerun_rejects_forged_log_and_observations
    row = ML50::ProfileProbe.compare("ruby_4")
    assert_equal "matched", row["status"]
    assert_equal ML50::Canonical.sha256(row), Replay.replay_profile!(row)
    [
      ->(r) { r["commands"].last["stdout_sha256"] = "0" * 64 },
      ->(r) { r["commands"].first["version"] = "ruby 4.99" },
      ->(r) { r["checks"]["neg_lhs"]["native"] = -1 }
    ].each do |mutate|
      changed = JSON.parse(JSON.generate(row))
      mutate.call(changed)
      assert_match(/native probe differs/, assert_raises(RuntimeError) { Replay.replay_profile!(changed) }.message)
    end
    assert_raises(RuntimeError) { Replay.check_revision!("HEAD") }
  end

  def test_dotnet_build_timing_does_not_hide_runtime_changes
    row = report.fetch("profiles").find { |entry| entry["profile"] == "dotnet_vb_16_9" }
    changed = JSON.parse(JSON.generate(row))
    changed["commands"][1]["stdout_sha256"] = "a" * 64
    assert_equal Replay.comparable(row), Replay.comparable(changed)
    changed["commands"].last["stdout_sha256"] = "b" * 64
    refute_equal Replay.comparable(row), Replay.comparable(changed)
  end

  def test_axiom_output_must_be_unique_and_approved
    ok = "'sample' does not depend on any axioms"
    assert_empty Replay.dependencies(ok, "sample")
    ["", "#{ok}\n#{ok}", "'sample' depends on axioms: [sorryAx]",
     "'sample' depends on axioms: [propext, fabricated]"].each do |out|
      assert_raises(RuntimeError) { Replay.dependencies(out, "sample") }
    end
  end

  def test_kernel_rejects_wrong_rounding_direction
    row = Replay.contracts(report).find { |r| r["profile"] == "python_3_12" && r["primitive"] == "neg_lhs" }
    row["type"] = row["type"].sub(".ok (.int (-2))", ".ok (.int (-1))")
    failure = assert_raises(RuntimeError) { Replay.verify([row]) }
    assert_match(/type mismatch|rfl|definitional equality/i, failure.message)
  end
end
