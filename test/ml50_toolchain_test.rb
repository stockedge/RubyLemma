# frozen_string_literal: true

require "minitest/autorun"
require_relative "ml50_test_helper"

class ML50ToolchainTest < Minitest::Test
  include ML50TestHelper

  def entries
    observations.fetch("languages")
  end

  def test_observation_covers_all_fifty_languages_exactly_once
    RailsFormal::ML50.validate_observations!(observations, snapshot: snapshot, root: root)
    assert_equal 50, entries.length
    assert_equal snapshot.fetch("languages").map { |row| row.fetch("ml50_id") }.sort,
                 entries.map { |row| row.fetch("ml50_id") }.sort
  end

  def test_real_toolchains_are_reported_separately_from_blocked_ones
    available = entries.select { |entry| entry.fetch("status") == "available" }
    mismatch = entries.select { |entry| entry.fetch("status") == "version_mismatch" }
    blocked = entries.select { |entry| entry.fetch("status") == "blocked" }
    assert_equal 9, available.length
    assert_equal 1, mismatch.length
    assert_equal 40, blocked.length
    names = available.map { |entry| entry.fetch("ml50_id") }
    assert_equal %w[ML50-L02 ML50-L03 ML50-L04 ML50-L05 ML50-L06 ML50-L10 ML50-L15 ML50-L16 ML50-L42], names
    assert_equal ["ML50-L39"], mismatch.map { |entry| entry.fetch("ml50_id") }
    assert_equal "PowerShell", mismatch.first.fetch("toolchain")
    assert_operator mismatch.first.fetch("observed_version").to_f, :<, 7.4
  end

  def test_only_eight_languages_have_a_passing_native_quickstart
    passed = entries.select { |entry| entry.dig("quickstart", "status") == "passed" }
    assert_equal 8, passed.length
    assert_equal %w[ML50-L02 ML50-L03 ML50-L04 ML50-L06 ML50-L10 ML50-L15 ML50-L16 ML50-L42],
                 passed.map { |entry| entry.fetch("ml50_id") }
    passed.each do |entry|
      assert_equal "available", entry.fetch("status")
      assert_equal 0, entry.dig("quickstart", "exit_code")
      assert_equal "ML50_OK\n", entry.dig("quickstart", "stdout").gsub("\r\n", "\n")
      assert_equal "detected", entry.dig("quickstart", "negative_control", "status")
    end
  end

  def test_csharp_toolchain_is_present_but_has_no_checked_quickstart
    csharp = entries.find { |entry| entry.fetch("ml50_id") == "ML50-L05" }
    assert_equal "available", csharp.fetch("status")
    assert_equal "not_configured", csharp.dig("quickstart", "status")
    refute_equal "passed", csharp.dig("quickstart", "status")
  end

  def test_blocked_languages_never_claim_a_quickstart_pass
    entries.reject { |entry| entry.fetch("status") == "available" }.each do |entry|
      refute_equal "passed", entry.dig("quickstart", "status")
    end
  end

  def test_ruby_quickstart_runs_with_a_detected_negative_control
    ruby = snapshot.fetch("languages").find { |language| language.fetch("ml50_id") == "ML50-L16" }
    result = RailsFormal::ML50.run_quickstart(ruby, root: root)
    assert_equal "passed", result.fetch("status"), result.fetch("reason").to_s
    assert_equal "ML50_OK\n", result.fetch("stdout").gsub("\r\n", "\n")
    assert_equal "detected", result.dig("negative_control", "status")
    refute_equal result.fetch("expected_stdout"), result.dig("negative_control", "expected_stdout")
  end

  def test_missing_toolchain_fails_closed
    ruby = deep_dup(snapshot.fetch("languages").find { |language| language.fetch("ml50_id") == "ML50-L16" })
    ruby.fetch("toolchain")["probes"] = [["ml50-definitely-missing-command-xyz", "--version"]]
    result = RailsFormal::ML50.probe_language(ruby, root: root, now: Time.utc(2026, 12, 13), run_quickstarts: true)
    assert_equal "blocked", result.fetch("status")
    assert_nil result.fetch("observed_version")
    refute result.fetch("compatible")
    assert_equal "blocked", result.dig("quickstart", "status")
  end

  def test_version_mismatch_fails_closed_before_running_the_quickstart
    ruby = deep_dup(snapshot.fetch("languages").find { |language| language.fetch("ml50_id") == "ML50-L16" })
    ruby.fetch("toolchain")["minimum_version"] = "999.0.0"
    result = RailsFormal::ML50.probe_language(ruby, root: root, now: Time.utc(2026, 12, 13), run_quickstarts: true)
    assert_equal "version_mismatch", result.fetch("status")
    refute result.fetch("compatible")
    assert_equal "blocked", result.dig("quickstart", "status")
  end

  def test_probe_does_not_mark_a_missing_quickstart_as_passed
    ruby = deep_dup(snapshot.fetch("languages").find { |language| language.fetch("ml50_id") == "ML50-L16" })
    ruby.fetch("toolchain")["quickstart"] = nil
    result = RailsFormal::ML50.probe_language(ruby, root: root, now: Time.utc(2026, 12, 13), run_quickstarts: true)
    assert_equal "available", result.fetch("status")
    assert_equal "not_configured", result.dig("quickstart", "status")
  end
end
