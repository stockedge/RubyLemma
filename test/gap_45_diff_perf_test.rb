# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gap_45_diff_perf"

# Issue #45 (GAP.45.1 / GAP.45.2): PR diff verification performance and
# interruption/corruption/stale-cache recovery, with independent checks that
# timeouts are never excluded to make the #50 warm p95 goal pass.
class Gap45DiffPerfTest < Minitest::Test
  V = RailsFormal::Gap45DiffPerf
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "tools", "gap_45_diff_perf.rb")

  def cli(*args)
    Open3.capture3(RbConfig.ruby, CLI, *args)
  end

  def test_cli_help_input_validation_and_benchmark_exit_codes
    stdout, stderr, status = cli("--help")
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "benchmark"
    assert_includes stdout, "recovery"
    assert_includes stdout, "--iterations"

    stdout, stderr, status = cli("benchmark", "--help")
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "--goal-p95-seconds"

    _stdout, stderr, status = cli("unknown-mode")
    assert_equal 2, status.exitstatus
    assert_includes stderr, "unknown mode"

    _stdout, stderr, status = cli("benchmark", "--iterations", "not-a-number")
    assert_equal 2, status.exitstatus
    assert_includes stderr, "invalid argument"

    _stdout, stderr, status = cli("benchmark", "--sizes", "medium")
    assert_equal 2, status.exitstatus
    assert_includes stderr, "sizes must be within"

    Dir.mktmpdir("gap45-cli-") do |dir|
      output = File.join(dir, "report.json")
      workspace = File.join(dir, "work")
      _stdout, stderr, status = cli(
        "benchmark", "--iterations", "20", "--sizes", "small",
        "--changes", "local", "--cache-modes", "warm",
        "--parallelism", "2", "--workspace", workspace, "--output", output
      )
      assert_equal 0, status.exitstatus, stderr
      report = JSON.parse(File.binread(output))
      assert_equal V::REPORT_KIND, report.fetch("kind")
      assert_equal 45, report.fetch("issue_id")
      assert_equal "passed", report.fetch("status"), report.inspect
      assert_equal 1, report.fetch("benchmark").fetch("aggregates").length
      row = report.fetch("benchmark").fetch("aggregates").first
      assert_equal 20, row.fetch("iterations")
      assert_equal "warm", row.fetch("cache_mode")
      assert_equal true, report.dig("pr_goal", "passed")
      assert_equal false, report.dig("pr_goal", "timeout_excluded")
    end
  end

  def test_fixture_is_deterministic_with_small_large_and_four_changes
    Dir.mktmpdir("gap45-fixture-") do |dir|
      small_a = V::Fixture.new("small", File.join(dir, "a"))
      small_b = V::Fixture.new("small", File.join(dir, "b"))
      large = V::Fixture.new("large", File.join(dir, "c"))

      assert_equal 3, small_a.properties.length
      assert_equal 16, large.properties.length
      assert_equal V::PROPERTY_COUNTS, { "small" => small_a.properties.length, "large" => large.properties.length }
      assert_equal small_a.base_files, small_b.base_files
      assert_equal V::CHANGE_TYPES.sort, small_a.head_dirs.keys.sort
      assert_equal ["app/policies/property_01.rb"], small_a.changed_paths("local")
      assert_equal ["app/policies/shared_a.rb"], small_a.changed_paths("shared_dependency")
      assert_includes small_a.changed_paths("schema_change"), "db/schema.rb"
      assert_includes small_a.changed_paths("schema_change"), V::SCHEMA_MIGRATION_PATH
      assert_equal ["Gemfile.lock"], small_a.changed_paths("toolchain_change")

      assert File.file?(File.join(small_a.base_dir, "app/policies/property_01.rb"))
      assert File.file?(File.join(small_a.head_dir("local"), "app/policies/property_01.rb"))
      refute_equal File.binread(File.join(small_a.base_dir, "app/policies/property_01.rb")),
                   File.binread(File.join(small_a.head_dir("local"), "app/policies/property_01.rb"))

      assert_equal ["inventory:change-mapping", "property:property_01"],
                   small_a.expected_affected_check_ids("local").sort
      shared_expected = small_a.expected_affected_check_ids("shared_dependency").sort
      assert_includes shared_expected, "property:property_02"
      refute_includes shared_expected, "property:property_01"
      schema_expected = small_a.expected_affected_check_ids("schema_change").sort
      assert_includes schema_expected, "schema:consistency"
      assert_includes schema_expected, "property:property_03"
      refute_includes schema_expected, "property:property_01"
      assert_equal small_a.check_ids.sort, small_a.expected_affected_check_ids("toolchain_change").sort
      assert_equal 20, large.check_ids.length
    end
  end

  def test_benchmark_runs_small_and_large_four_changes_20_iterations_cold_warm
    Dir.mktmpdir("gap45-bench-") do |dir|
      report = V::BenchmarkEngine.new(
        workspace: File.join(dir, "work"),
        iterations: 20, sizes: V::SIZES, changes: V::CHANGE_TYPES,
        cache_modes: V::CACHE_MODES, parallelism: 2,
        max_memory_mb: 512, timeout_seconds: 300.0,
        goal_p95_seconds: 300.0, seed: 45
      ).run

      assert_equal V::REPORT_KIND, report.fetch("kind")
      assert_equal "passed", report.fetch("status"), report.inspect
      assert_equal 45, report.fetch("issue_id")
      assert_equal V::WORK_IDS, report.fetch("work_ids")
      runner = report.fetch("runner")
      assert_equal 2, runner.fetch("parallelism")
      assert_equal 512, runner.fetch("max_memory_mb")
      assert_equal RUBY_VERSION, runner.fetch("ruby_version")
      assert_includes runner.fetch("clock"), "CLOCK_MONOTONIC"
      assert report.fetch("fixtures").fetch("small").fetch("property_count") == 3
      assert report.fetch("fixtures").fetch("large").fetch("property_count") == 16

      aggregates = report.fetch("benchmark").fetch("aggregates")
      assert_equal 16, aggregates.length
      assert_equal 16, aggregates.map { |row| [row["size"], row["change_type"], row["cache_mode"]] }.uniq.length
      aggregates.each do |row|
        assert_equal 20, row.fetch("iterations")
        assert_operator row.fetch("iterations"), :>=, 20
        assert_equal true, row.fetch("meets_minimum_iterations")
        assert_equal 0, row.fetch("failed_count"), row.inspect
        assert_equal 0.0, row.fetch("failure_rate")
        assert_equal 0, row.fetch("timeout_count")
        assert_equal 0, row.fetch("error_count")
        assert_equal 0, row.fetch("verdict_mismatch_count")
        assert_equal true, row.fetch("verdict_match_full")
        assert_equal true, row.fetch("timeouts_included_in_metrics")
        assert_equal false, row.fetch("timeout_excluded")
        %w[wall_ms wait_ms execution_ms full_wall_ms].each do |metric|
          assert_operator row.dig(metric, "p50_ms"), :>=, 0.0
          assert_operator row.dig(metric, "p95_ms"), :>=, 0.0
        end
        assert_operator row.fetch("wall_seconds_p50"), :<=, row.fetch("wall_seconds_p95")
        assert_operator row.fetch("wall_seconds_p95"), :<=, 300.0
        if row["cache_mode"] == "warm"
          sample = report.fetch("iteration_records").find do |record|
            record["size"] == row["size"] && record["change_type"] == row["change_type"] &&
              record["cache_mode"] == "warm"
          end
          assert_equal row.fetch("expected_affected_check_ids").sort, sample.fetch("rerun_check_ids").sort
        end
      end

      goal = report.fetch("pr_goal")
      assert_equal true, goal.fetch("passed"), goal.inspect
      assert_equal false, goal.fetch("timeout_excluded")
      assert_equal 300.0, goal.fetch("threshold_seconds")
      assert_includes goal.fetch("timeout_policy"), "Timeout"
      assert_equal 8, goal.fetch("rows").length
      assert_equal true, report.dig("full_vs_incremental", "all_verdicts_match")
      assert_equal 0, report.dig("full_vs_incremental", "mismatch_count")

      warm_records = report.fetch("iteration_records").select { |record| record["cache_mode"] == "warm" }
      assert_equal 160, warm_records.length
      warm_records.each do |record|
        assert_equal record.fetch("expected_affected_check_ids").sort, record.fetch("rerun_check_ids").sort
        assert_empty record.fetch("unnecessary_rerun_ids")
        assert_equal 0.0, record.fetch("unnecessary_rerun_rate")
        assert_equal true, record.fetch("verdict_match_full")
      end
      cold_records = report.fetch("iteration_records").select { |record| record["cache_mode"] == "cold" }
      cold_records.each do |record|
        assert_equal record.fetch("checks_total"), record.fetch("checks_executed")
        assert_equal 0, record.fetch("checks_reused")
      end
    end
  end

  def test_timeout_is_never_excluded_from_pr_goal_or_metrics
    base_row = {
      "size" => "small", "change_type" => "local", "cache_mode" => "warm",
      "iterations" => 20, "wall_seconds_p95" => 0.1, "failure_rate" => 0.0,
      "failed_count" => 0, "error_count" => 0, "verdict_mismatch_count" => 0,
      "timeout_count" => 0, "timeout_excluded" => false,
      "timeouts_included_in_metrics" => true
    }
    opts = { required_sizes: ["small"], required_changes: ["local"] }

    good = V.evaluate_pr_goal([base_row], **opts)
    assert_equal true, good.fetch("passed"), good.inspect

    timeout_row = base_row.merge("timeout_count" => 1, "failed_count" => 1, "failure_rate" => 0.05)
    timed_out = V.evaluate_pr_goal([timeout_row], **opts)
    assert_equal false, timed_out.fetch("passed"), timed_out.inspect
    assert timed_out.fetch("reasons").any? { |line| line.include?("timeout_count") }

    # Even if a broken caller reports failure_rate/failed_count as zero, the
    # explicit timeout count still fails the goal.
    hidden_timeout = base_row.merge("timeout_count" => 1)
    still_failed = V.evaluate_pr_goal([hidden_timeout], **opts)
    assert_equal false, still_failed.fetch("passed"), still_failed.inspect
    assert still_failed.fetch("reasons").any? { |line| line.include?("timeout_count") }

    excluded_flag = base_row.merge("timeout_excluded" => true, "timeouts_included_in_metrics" => false)
    policy_failed = V.evaluate_pr_goal([excluded_flag], **opts)
    assert_equal false, policy_failed.fetch("passed"), policy_failed.inspect
    assert policy_failed.fetch("reasons").any? { |line| line.include?("timeout exclusion policy violated") }

    slow = base_row.merge("wall_seconds_p95" => 300.001)
    slow_failed = V.evaluate_pr_goal([slow], **opts)
    assert_equal false, slow_failed.fetch("passed"), slow_failed.inspect
    assert slow_failed.fetch("reasons").any? { |line| line.include?("p95") }

    too_few = base_row.merge("iterations" => 19)
    few_failed = V.evaluate_pr_goal([too_few], **opts)
    assert_equal false, few_failed.fetch("passed"), few_failed.inspect
  end

  def test_verifier_and_benchmark_record_timeouts_as_failures
    Dir.mktmpdir("gap45-timeout-") do |dir|
      fixture = V::Fixture.new("small", File.join(dir, "fixture"))
      cache_dir = File.join(dir, "cache")
      FileUtils.mkdir_p(cache_dir)
      override = {
        "property:property_01" => lambda do |_check_id, _verifier|
          sleep 0.6
          { "check_id" => "property:property_01", "status" => "passed", "verdict" => "passed" }
        end
      }
      verifier = V::Verifier.new(
        fixture: fixture, base_dir: fixture.base_dir, head_dir: fixture.head_dir("local"),
        cache_dir: cache_dir, parallelism: 2, timeout_seconds: 0.2,
        max_memory_mb: 512, check_overrides: override
      )
      result = verifier.incremental_run(write_cache: true)
      assert_equal true, result.fetch("timed_out"), result.inspect
      assert_includes result.fetch("timeout_check_ids"), "property:property_01"
      timeout_record = result.fetch("check_records").find { |row| row["check_id"] == "property:property_01" }
      assert_equal "timeout", timeout_record.fetch("status")
      assert_equal true, timeout_record.fetch("timed_out")
      assert_equal "failed", result.fetch("verdict")
      refute File.exist?(V::CacheStore.new(cache_dir).entry_path("property:property_01"))

      report = V::BenchmarkEngine.new(
        workspace: File.join(dir, "bench"),
        iterations: 2, sizes: ["small"], changes: ["local"], cache_modes: ["warm"],
        parallelism: 2, timeout_seconds: 0.2, check_overrides: override
      ).run
      row = report.fetch("benchmark").fetch("aggregates").first
      assert_equal "failed", report.fetch("status")
      assert_equal 2, row.fetch("timeout_count")
      assert_equal 2, row.fetch("failed_count")
      assert_equal 1.0, row.fetch("failure_rate")
      assert_equal true, row.fetch("timeouts_included_in_metrics")
      assert_equal false, report.dig("pr_goal", "passed")
      assert report.fetch("iteration_records").all? { |record| record["timed_out"] == true }
      assert report.fetch("iteration_records").all? { |record| record["status"] == "timeout" }
    end
  end

  def test_recovery_interruption_corruption_stale_partial_and_full_agreement
    Dir.mktmpdir("gap45-recovery-") do |dir|
      report = V.run_recovery(workspace: dir, parallelism: 3, timeout_seconds: 30.0)
      assert_equal V::RECOVERY_KIND, report.fetch("kind")
      assert_equal "passed", report.fetch("status"), JSON.pretty_generate(report)
      scenarios = report.fetch("scenarios").to_h { |scenario| [scenario.fetch("id"), scenario] }
      assert_equal 6, scenarios.length

      scenarios.each_value do |scenario|
        assert_equal "passed", scenario.fetch("status"), "#{scenario['id']}: #{scenario['errors'].inspect}"
        assert scenario.fetch("checks").any?
      end

      interruption = scenarios.fetch("parallel_write_interruption_resume").fetch("details")
      assert_equal true, interruption.fetch("output_left_after_interruption")
      assert_equal false, interruption.fetch("manifest_left_after_interruption")
      assert_equal ["property:property_02"], interruption.fetch("resume_rerun_check_ids")
      assert_equal "passed", interruption.fetch("resume_verdict")

      corruption = scenarios.fetch("corrupted_cache_resume").fetch("details")
      assert_equal %w[dependency:lockfile property:property_03],
                   corruption.fetch("rerun_check_ids").sort
      assert_includes corruption.dig("reasons", "dependency:lockfile").to_s, "corrupt cache manifest"
      assert_includes corruption.dig("reasons", "property:property_03").to_s, "modified output"
      assert_equal "passed", corruption.fetch("resume_verdict")

      stale = scenarios.fetch("stale_partial_artifact_and_local_invalidation").fetch("details")
      assert_equal %w[inventory:change-mapping property:property_01 property:property_03],
                   stale.fetch("rerun_check_ids").sort
      assert_includes stale.fetch("reasons").fetch("property:property_03").to_s, "modified output"
      assert_equal "passed", stale.fetch("resume_verdict")

      dependency = scenarios.fetch("dependency_scope_and_full_agreement").fetch("details")
      rows = dependency.fetch("rows")
      assert_equal 8, rows.length
      rows.each do |row|
        assert_equal row.fetch("expected_affected_check_ids").sort, row.fetch("rerun_check_ids").sort, row.inspect
        assert_equal row.fetch("full_verdict"), row.fetch("incremental_verdict")
        assert_equal "passed", row.fetch("incremental_verdict")
      end
      local_row = rows.find { |row| row["size"] == "small" && row["change_type"] == "local" }
      assert_equal %w[inventory:change-mapping property:property_01], local_row.fetch("rerun_check_ids").sort
      shared_row = rows.find { |row| row["size"] == "large" && row["change_type"] == "shared_dependency" }
      assert_equal 9, shared_row.fetch("rerun_check_ids").length # inventory + 8 even properties
      refute_includes shared_row.fetch("rerun_check_ids"), "property:property_01"
      schema_row = rows.find { |row| row["size"] == "large" && row["change_type"] == "schema_change" }
      assert_includes schema_row.fetch("rerun_check_ids"), "schema:consistency"
      assert_includes schema_row.fetch("rerun_check_ids"), "property:property_03"
      refute_includes schema_row.fetch("rerun_check_ids"), "property:property_01"
      toolchain_row = rows.find { |row| row["size"] == "large" && row["change_type"] == "toolchain_change" }
      assert_equal 20, toolchain_row.fetch("rerun_check_ids").length
      assert_empty toolchain_row.fetch("reused_check_ids")

      unmapped = scenarios.fetch("unmapped_change_fallback_full").fetch("details")
      assert_equal true, unmapped.fetch("fallback_full")
      assert_equal ["lib/unmapped_change.rb"], unmapped.fetch("unmapped_changed_paths")
      assert_equal "blocked_incomplete", unmapped.fetch("incremental_verdict")
      assert_equal "blocked_incomplete", unmapped.fetch("full_verdict")
      assert_empty unmapped.fetch("reused_check_ids")

      negative = scenarios.fetch("negative_semantic_change_matches_full_and_is_not_cached").fetch("details")
      assert_equal "review_required", negative.fetch("full_verdict")
      assert_equal "review_required", negative.fetch("incremental_verdict")
      assert_equal "review_required", negative.fetch("property_01_check_verdict")
      assert_equal false, negative.fetch("failed_check_manifest_exists")
    end
  end
end
