# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/proof_carrying"

class IncrementalMeasurementTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  P = RailsFormal::ProofCarrying

  def test_peak_rss_is_measured_from_the_os
    value = P.peak_rss_kb
    refute_nil value, "the host must expose a peak-RSS measurement"
    assert_operator value, :>, 0
  end

  def test_full_and_incremental_runs_are_measured_and_match_the_plan
    Dir.mktmpdir("incremental-measurement") do |directory|
      output = File.join(directory, "measurement.json")
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "scripts/measure_incremental.rb",
        "--properties", "6", "--work-kb", "256", "--output", output, chdir: ROOT
      )
      assert status.success?, "measurement failed:\n#{stdout}\n#{stderr}"
      report = JSON.parse(File.read(output, encoding: "utf-8"))

      assert_equal "passed", report.fetch("status")
      assert_equal 6, report.dig("full", "executed_properties").length
      assert_equal [], report.dig("full", "reused_properties")
      assert_equal 1, report.dig("incremental", "executed_properties").length
      assert_equal 5, report.dig("incremental", "reused_properties").length
      assert_equal true, report.dig("plan_validation", "matches")
      assert_equal 0.0, report.dig("comparison", "unnecessary_rerun_rate")
      assert_operator report.dig("comparison", "full_elapsed_seconds"), :>, 0
      assert_operator report.dig("comparison", "incremental_elapsed_seconds"), :>, 0
      assert_operator report.dig("comparison", "peak_rss_kb", "full"), :>, 0
      assert_operator report.dig("comparison", "peak_rss_kb", "incremental"), :>, 0
      assert_operator report.dig("comparison", "speedup"), :>, 0
      assert_equal 1, report.dig("plan", "metrics", "incremental_verification")
      assert_equal 5, report.dig("plan", "metrics", "skipped")
    end
  end
end
