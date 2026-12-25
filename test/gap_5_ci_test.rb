# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gap_5_ci_recovery"

class Gap5CiTest < Minitest::Test
  V = RailsFormal::Gap5CiRecovery
  ROOT = File.expand_path("..", __dir__)
  SHA = V::DEFAULT_SHA

  def write_json(directory, name, document)
    path = File.join(directory, name)
    File.write(path, JSON.pretty_generate(document), encoding: "utf-8")
    path
  end

  def test_gap_5_1_default_snapshot_classifies_all_runs_and_marks_missing_logs_undetermined
    snapshot = V.load_json(File.join(ROOT, V::DEFAULT_SNAPSHOT_PATH), "snapshot")
    assert_equal 22, snapshot.fetch("total_count")
    assert_equal 22, snapshot.fetch("workflow_runs").length

    result = V.classify_snapshot(snapshot)
    assert_equal "verified", result.fetch("status"), result.inspect
    assert_equal 5, result.fetch("issue_id")
    assert_equal "GAP.5.1", result.fetch("work_id")
    assert_equal 22, result.fetch("run_count")
    assert_equal 0, result.fetch("job_count")
    assert_equal 22, result.dig("run_classification_counts", "cause_undetermined")
    assert_equal 22, result.fetch("cause_undetermined_run_count")
    assert_equal 22, result.fetch("missing_log_run_count")
    assert_equal false, result.fetch("all_runs_succeeded")
    assert_equal true, result.fetch("recovery_required")
    assert_equal false, result.dig("snapshot", "embedded_jobs_present")
    assert_equal false, result.dig("snapshot", "embedded_logs_present")
    result.fetch("runs").each do |run|
      assert_equal SHA, run.fetch("head_sha")
      assert_equal "push", run.fetch("event")
      assert_equal "completed", run.fetch("status")
      assert_equal "failure", run.fetch("conclusion")
      assert_equal "cause_undetermined", run.fetch("classification")
      assert_equal false, run.fetch("logs_available")
      assert_equal "logs_and_jobs_missing", run.fetch("matched_signal")
    end
  end

  def test_gap_5_1_separates_pre_runner_environment_dependency_inspection_and_success
    snapshot = {
      "total_count" => 6,
      "workflow_runs" => [
        {
          "id" => 1, "name" => "startup", "head_sha" => SHA, "event" => "push",
          "status" => "completed", "conclusion" => "startup_failure"
        },
        {
          "id" => 2, "name" => "env", "head_sha" => SHA, "event" => "push",
          "status" => "completed", "conclusion" => "failure",
          "jobs" => [{
            "id" => "env-job", "status" => "completed", "conclusion" => "failure",
            "log" => "fatal: out of memory while running the test container"
          }]
        },
        {
          "id" => 3, "name" => "deps", "head_sha" => SHA, "event" => "push",
          "status" => "completed", "conclusion" => "failure",
          "jobs" => [{
            "id" => "dep-job", "status" => "completed", "conclusion" => "failure",
            "log" => "bundle install failed: Could not find gem 'rails' in the lockfile"
          }]
        },
        {
          "id" => 4, "name" => "inspect", "head_sha" => SHA, "event" => "push",
          "status" => "completed", "conclusion" => "failure",
          "jobs" => [{
            "id" => "inspect-job", "status" => "completed", "conclusion" => "failure",
            "log" => "RSpec failed: 1 example, 1 failure\nAssertion failed: expected 1 to equal 2"
          }]
        },
        {
          "id" => 5, "name" => "missing-log", "head_sha" => SHA, "event" => "push",
          "status" => "completed", "conclusion" => "failure",
          "jobs" => [{
            "id" => "missing-log-job", "status" => "completed", "conclusion" => "failure",
            "steps" => [{ "name" => "Run tests", "status" => "completed", "conclusion" => "failure" }]
          }]
        },
        {
          "id" => 6, "name" => "ok", "head_sha" => SHA, "event" => "push",
          "status" => "completed", "conclusion" => "success",
          "jobs" => [{
            "id" => "ok-job", "status" => "completed", "conclusion" => "success",
            "steps" => [{ "name" => "Run tests", "status" => "completed", "conclusion" => "success" }]
          }]
        }
      ]
    }

    result = V.classify_snapshot(snapshot)
    assert_equal "verified", result.fetch("status"), result.inspect
    by_id = result.fetch("runs").to_h { |run| [run.fetch("run_id"), run] }
    assert_equal "pre_runner_failure", by_id.fetch(1).fetch("classification")
    assert_equal "environment", by_id.fetch(2).fetch("classification")
    assert_equal "dependency", by_id.fetch(3).fetch("classification")
    assert_equal "inspection_failure", by_id.fetch(4).fetch("classification")
    assert_equal "cause_undetermined", by_id.fetch(5).fetch("classification")
    assert_equal "success", by_id.fetch(6).fetch("classification")
    assert_equal "log_missing", by_id.fetch(5).fetch("matched_signal")
    assert_equal false, by_id.fetch(5).fetch("logs_available")
    assert_equal "Run tests", by_id.fetch(5).fetch("first_failure_point")
    assert_equal 5, result.fetch("job_count")
    assert_equal 1, result.dig("job_classification_counts", "environment")
    assert_equal 1, result.dig("job_classification_counts", "dependency")
    assert_equal 1, result.dig("job_classification_counts", "inspection_failure")
    assert_equal 1, result.dig("job_classification_counts", "cause_undetermined")
    assert_equal 1, result.dig("job_classification_counts", "success")

    wrong_sha = V.classify_snapshot(snapshot, sha: "a" * 40)
    assert_equal "rejected", wrong_sha.fetch("status")
    assert_match(/different commit/, wrong_sha.fetch("reason"))
  end

  def test_gap_5_1_diagnostic_run_requires_runner_start_failure_point_log_and_recovery
    missing = V.verify_diagnostic_run(nil)
    assert_equal "rejected", missing.fetch("status")

    not_run = V.classify_snapshot(V.load_json(File.join(ROOT, V::DEFAULT_SNAPSHOT_PATH), "snapshot"))
    assert_equal "not_run", not_run.dig("diagnostic_run", "status")

    complete = {
      "diagnostic_run_id" => "diag-1",
      "commit" => SHA,
      "runner_started" => true,
      "first_failure_point" => "bundle install",
      "log" => "bundle install failed: Could not find gem 'rails'",
      "recovery_evidence" => "fixed lockfile and diagnostic rerun 123"
    }
    verified = V.verify_diagnostic_run(complete)
    assert_equal "verified", verified.fetch("status"), verified.inspect
    assert_equal true, verified.fetch("runner_started")
    assert_equal [], verified.fetch("blockers")

    no_log = V.verify_diagnostic_run(complete.merge("log" => ""))
    assert_equal "rejected", no_log.fetch("status")
    assert_equal "diagnostic_log_missing", no_log.fetch("reason")

    no_runner = V.verify_diagnostic_run(complete.merge("runner_started" => false))
    assert_equal "rejected", no_runner.fetch("status")
    assert_includes no_runner.fetch("blockers"), "runner_did_not_start"

    no_recovery = V.verify_diagnostic_run(complete.merge("recovery_evidence" => ""))
    assert_equal "rejected", no_recovery.fetch("status")
    assert_includes no_recovery.fetch("blockers"), "recovery_evidence_missing"
  end

  def test_gap_5_2_required_jobs_reconcile_with_optional_and_local_hosted_differences_separate
    document = {
      "sha" => SHA,
      "required_jobs" => %w[verify rails-formal-end-to-end],
      "jobs" => [
        {
          "id" => "verify", "required" => true, "head_sha" => SHA,
          "status" => "completed", "conclusion" => "success",
          "steps" => [{ "name" => "run tests", "status" => "completed", "conclusion" => "success" }]
        },
        {
          "id" => "rails-formal-end-to-end", "required" => true, "head_sha" => SHA,
          "status" => "completed", "conclusion" => "success",
          "steps" => [{ "name" => "pipeline", "status" => "completed", "conclusion" => "success" }]
        },
        {
          "id" => "optional-canary", "required" => false, "head_sha" => SHA,
          "status" => "completed", "conclusion" => "failure"
        }
      ],
      "optional_jobs" => ["optional-canary"],
      "local_reproduction" => [
        { "id" => "verify", "result" => "passed" },
        { "id" => "local-only", "result" => "passed" }
      ],
      "hosted_results" => [
        { "id" => "verify", "result" => "failed" },
        { "id" => "hosted-only", "result" => "passed" }
      ]
    }

    result = V.reconcile_required_jobs(document)
    assert_equal "passed", result.fetch("status"), result.inspect
    assert_equal true, result.fetch("aggregate_passed")
    assert_equal true, result.fetch("all_required_passed")
    assert_equal 5, result.fetch("issue_id")
    assert_equal "GAP.5.2", result.fetch("work_id")
    assert_empty result.fetch("blockers")
    assert_equal 1, result.fetch("optional_failure_count")
    assert_equal ["optional-canary"],
                 result.fetch("optional_job_remaining_failures").map { |row| row.fetch("job") }
    assert_equal 1, result.fetch("local_hosted_difference_count")
    difference = result.fetch("local_hosted_differences").first
    assert_equal "verify", difference.fetch("id")
    assert_equal "passed", difference.fetch("local_result")
    assert_equal "failed", difference.fetch("hosted_result")
    assert_equal ["local-only"], result.fetch("local_only_ids")
    assert_equal ["hosted-only"], result.fetch("hosted_only_ids")
    assert_equal "passed", result.dig("local_reproduction", "status")
  end

  def test_gap_5_2_missing_required_job_fails_aggregate
    document = {
      "sha" => SHA,
      "required_jobs" => %w[verify missing-required],
      "jobs" => [{
        "id" => "verify", "head_sha" => SHA, "status" => "completed", "conclusion" => "success"
      }]
    }
    result = V.reconcile_required_jobs(document)
    assert_equal "failed", result.fetch("status"), result.inspect
    assert_equal false, result.fetch("aggregate_passed")
    missing = result.fetch("blockers").find { |b| b["kind"] == "required_job_missing" }
    refute_nil missing
    assert_equal "missing-required", missing.fetch("job")
    row = result.fetch("required_job_results").find { |entry| entry["job"] == "missing-required" }
    assert_equal "missing", row.fetch("result")
    assert_equal false, row.fetch("passed")

    snapshot = V.load_json(File.join(ROOT, V::DEFAULT_SNAPSHOT_PATH), "snapshot")
    snapshot_result = V.reconcile_required_jobs(snapshot, expected_sha: SHA,
                                                        required_jobs: ["verify"])
    assert_equal "failed", snapshot_result.fetch("status")
    assert_includes snapshot_result.fetch("blockers").map { |b| b["kind"] }, "required_job_missing"
  end

  def test_gap_5_2_all_skipped_required_job_and_steps_fail_aggregate
    skipped_job = {
      "sha" => SHA,
      "required_jobs" => ["verify"],
      "jobs" => [{
        "id" => "verify", "head_sha" => SHA, "status" => "completed", "conclusion" => "skipped"
      }]
    }
    result = V.reconcile_required_jobs(skipped_job)
    assert_equal "failed", result.fetch("status"), result.inspect
    assert_equal false, result.fetch("aggregate_passed")
    assert_equal true, result.fetch("all_required_skipped")
    assert_includes result.fetch("blockers").map { |b| b["kind"] }, "required_job_skipped"
    assert_includes result.fetch("blockers").map { |b| b["kind"] }, "all_required_jobs_skipped"

    all_steps_skipped = {
      "sha" => SHA,
      "required_jobs" => ["verify"],
      "jobs" => [{
        "id" => "verify", "head_sha" => SHA, "status" => "completed", "conclusion" => "success",
        "steps" => [
          { "name" => "test", "status" => "completed", "conclusion" => "skipped" },
          { "name" => "lint", "status" => "completed", "conclusion" => "skipped" }
        ]
      }]
    }
    step_result = V.reconcile_required_jobs(all_steps_skipped)
    assert_equal "failed", step_result.fetch("status"), step_result.inspect
    assert_includes step_result.fetch("blockers").map { |b| b["kind"] }, "required_job_all_skipped"
  end

  def test_gap_5_2_timeout_and_sha_mismatch_fail_aggregate
    timeout_document = {
      "sha" => SHA,
      "required_jobs" => ["verify"],
      "jobs" => [{
        "id" => "verify", "head_sha" => SHA, "status" => "completed", "conclusion" => "timed_out",
        "timed_out" => true
      }]
    }
    result = V.reconcile_required_jobs(timeout_document)
    assert_equal "failed", result.fetch("status"), result.inspect
    assert_equal false, result.fetch("aggregate_passed")
    assert_includes result.fetch("blockers").map { |b| b["kind"] }, "required_job_timeout"

    timeout_flag = timeout_document.merge(
      "jobs" => [{
        "id" => "verify", "head_sha" => SHA, "status" => "completed", "conclusion" => "success",
        "timed_out" => true
      }]
    )
    flag_result = V.reconcile_required_jobs(timeout_flag)
    assert_equal "failed", flag_result.fetch("status")
    assert_includes flag_result.fetch("blockers").map { |b| b["kind"] }, "required_job_timeout"

    wrong_sha = timeout_document.merge(
      "jobs" => [{
        "id" => "verify", "head_sha" => "b" * 40, "status" => "completed", "conclusion" => "success"
      }]
    )
    sha_result = V.reconcile_required_jobs(wrong_sha)
    assert_equal "failed", sha_result.fetch("status")
    assert_includes sha_result.fetch("blockers").map { |b| b["kind"] }, "sha_mismatch"
  end

  def test_gap_5_3_stable_same_sha_seed_and_cacheless_scheduled_run_passes
    document = {
      "sha" => SHA,
      "seed" => 108,
      "scheduled_runs" => [
        {
          "run_id" => "sched-1", "sha" => SHA, "seed" => 108, "event" => "schedule",
          "cache_mode" => "disabled", "attempt" => 1,
          "results" => [
            { "id" => "pbt", "result" => "passed" },
            { "id" => "proof", "result" => "passed" }
          ]
        },
        {
          "run_id" => "sched-2", "sha" => SHA, "seed" => 108, "event" => "schedule",
          "cache_mode" => "disabled", "attempt" => 1,
          "results" => [
            { "id" => "pbt", "result" => "passed" },
            { "id" => "proof", "result" => "passed" }
          ]
        }
      ],
      "closed_conditions" => [
        {
          "id" => "5.C1", "issue_id" => 5, "status" => "closed",
          "checks" => ["pbt"], "sha" => SHA, "seed" => 108, "result" => "passed"
        }
      ]
    }
    result = V.analyze_stability(document)
    assert_equal "verified", result.fetch("status"), result.inspect
    assert_equal 0, result.fetch("flaky_check_count")
    assert_equal 0, result.fetch("failing_check_count")
    assert_equal 2, result.fetch("stable_passing_check_count")
    assert_equal "verified", result.dig("cacheless_scheduled", "status")
    assert_equal true, result.dig("cacheless_scheduled", "all_cacheless_scheduled_passed")
    assert_equal "no_expired_closed_conditions",
                 result.dig("closed_condition_expiry", "status")
    assert_equal 84, result.dig("closed_condition_expiry", "authority_issue")
    assert_equal 0, result.fetch("closed_conditions_expired_count")
  end

  def test_gap_5_3_flaky_retry_preserves_pre_retry_and_expires_closed_condition_under_84
    document = {
      "sha" => SHA,
      "seed" => 108,
      "runs" => [
        {
          "run_id" => "run-a", "sha" => SHA, "seed" => 108, "event" => "schedule",
          "cache_mode" => "disabled", "attempt" => 1,
          "results" => [
            { "id" => "pbt", "result" => "failed" },
            { "id" => "proof", "result" => "passed" }
          ]
        },
        {
          "run_id" => "run-a", "sha" => SHA, "seed" => 108, "event" => "schedule",
          "cache_mode" => "disabled", "attempt" => 2,
          "results" => [
            { "id" => "pbt", "result" => "passed" },
            { "id" => "proof", "result" => "passed" }
          ]
        }
      ],
      "closed_conditions" => [
        {
          "id" => "5.C1", "issue_id" => 5, "status" => "closed",
          "checks" => ["pbt"], "sha" => SHA, "seed" => 108
        },
        {
          "id" => "5.C2", "issue_id" => 5, "status" => "closed",
          "checks" => ["proof"], "sha" => SHA, "seed" => 108
        },
        {
          "id" => "5.C3", "issue_id" => 5, "status" => "closed",
          "checks" => ["proof"], "sha" => "c" * 40, "seed" => 108
        }
      ]
    }
    result = V.analyze_stability(document)
    assert_equal "failed", result.fetch("status"), result.inspect
    assert_equal 1, result.fetch("flaky_check_count")
    flaky = result.fetch("flaky_checks").first
    assert_equal "pbt", flaky.fetch("check")
    assert_equal true, flaky.fetch("flaky")
    assert_equal true, flaky.fetch("retry_masked")
    assert_equal ["failed"], flaky.fetch("pre_retry_outcomes")
    assert_equal ["passed"], flaky.fetch("retry_outcomes")
    assert_equal true, result.fetch("retry_results_preserved")

    pre_retry = result.fetch("pre_retry_results").find { |row| row["check"] == "pbt" }
    refute_nil pre_retry
    assert_equal "failed", pre_retry.fetch("result")
    assert_equal 1, pre_retry.fetch("attempt")
    retry_entry = result.fetch("retry_results").find { |row| row["check"] == "pbt" }
    refute_nil retry_entry
    assert_equal "passed", retry_entry.fetch("result")
    assert_equal 2, retry_entry.fetch("attempt")

    expiry = result.fetch("closed_condition_expiry")
    assert_equal "expired_conditions_found", expiry.fetch("status")
    assert_equal 84, expiry.fetch("authority_issue")
    assert_equal true, expiry.fetch("reopen_required")
    expired = expiry.fetch("expired_conditions").to_h { |row| [row.fetch("id"), row] }
    assert_equal ["5.C1", "5.C3"], expired.keys.sort
    assert_includes expired.fetch("5.C1").fetch("reasons").map { |r| r["code"] },
                    "flaky_or_failing_check"
    assert_includes expired.fetch("5.C3").fetch("reasons").map { |r| r["code"] }, "stale_sha"
    refute expired.key?("5.C2")
    assert_equal 2, result.fetch("closed_conditions_expired_count")
  end

  def test_gap_5_3_cache_hit_scheduled_run_or_missing_cacheless_fails
    cache_hit = {
      "sha" => SHA,
      "seed" => 108,
      "scheduled_runs" => [{
        "run_id" => "sched-hit", "sha" => SHA, "seed" => 108, "event" => "schedule",
        "cache_mode" => "hit", "attempt" => 1,
        "results" => [{ "id" => "pbt", "result" => "passed" }]
      }],
      "closed_conditions" => []
    }
    hit_result = V.analyze_stability(cache_hit)
    assert_equal "failed", hit_result.fetch("status"), hit_result.inspect
    assert_equal "scheduled_run_used_cache", hit_result.dig("cacheless_scheduled", "status")
    assert_equal false, hit_result.dig("cacheless_scheduled", "all_cacheless_scheduled_passed")

    missing = {
      "sha" => SHA,
      "seed" => 108,
      "runs" => [{
        "run_id" => "push-run", "sha" => SHA, "seed" => 108, "event" => "push",
        "cache_mode" => "disabled", "attempt" => 1,
        "results" => [{ "id" => "pbt", "result" => "passed" }]
      }],
      "closed_conditions" => []
    }
    missing_result = V.analyze_stability(missing)
    assert_equal "failed", missing_result.fetch("status"), missing_result.inspect
    assert_equal "scheduled_runs_missing", missing_result.dig("cacheless_scheduled", "status")
  end

  def test_cli_help_classify_reconcile_and_stability_exit_codes
    help_out, help_err, help_status =
      Open3.capture3(RbConfig.ruby, "tools/gap_5_ci.rb", "--help", chdir: ROOT)
    assert help_status.success?, help_err
    assert_includes help_out, "Usage:"
    assert_includes help_out, "classify"
    assert_includes help_out, "reconcile"
    assert_includes help_out, "stability"

    out, err, status = Open3.capture3(RbConfig.ruby, "tools/gap_5_ci.rb", "classify", chdir: ROOT)
    assert status.success?, err
    report = JSON.parse(out)
    assert_equal "verified", report.fetch("status")
    assert_equal 5, report.fetch("issue_id")
    assert_equal 22, report.fetch("cause_undetermined_run_count")

    Dir.mktmpdir("gap5-cli") do |directory|
      missing_out, missing_err, missing_status = Open3.capture3(
        RbConfig.ruby, "tools/gap_5_ci.rb", "reconcile",
        "--input", File.join(directory, "missing.json"), chdir: ROOT
      )
      assert_equal 2, missing_status.exitstatus
      assert_empty missing_out
      assert_includes missing_err, "missing_file"

      bad_reconcile = {
        "sha" => SHA,
        "required_jobs" => %w[verify missing-job],
        "jobs" => [{
          "id" => "verify", "head_sha" => SHA, "status" => "completed", "conclusion" => "success"
        }]
      }
      bad_reconcile_path = write_json(directory, "bad_reconcile.json", bad_reconcile)
      bad_out, bad_err, bad_status = Open3.capture3(
        RbConfig.ruby, "tools/gap_5_ci.rb", "reconcile",
        "--input", bad_reconcile_path, chdir: ROOT
      )
      assert_equal 1, bad_status.exitstatus, bad_err
      bad_report = JSON.parse(bad_out)
      assert_equal "failed", bad_report.fetch("status")
      assert_equal false, bad_report.fetch("aggregate_passed")

      flaky_doc = {
        "sha" => SHA,
        "seed" => 108,
        "runs" => [
          {
            "run_id" => "r1", "sha" => SHA, "seed" => 108, "event" => "schedule",
            "cache_mode" => "disabled", "attempt" => 1,
            "results" => [{ "id" => "pbt", "result" => "failed" }]
          },
          {
            "run_id" => "r1", "sha" => SHA, "seed" => 108, "event" => "schedule",
            "cache_mode" => "disabled", "attempt" => 2,
            "results" => [{ "id" => "pbt", "result" => "passed" }]
          }
        ],
        "closed_conditions" => [{
          "id" => "5.C1", "issue_id" => 5, "status" => "closed",
          "checks" => ["pbt"], "sha" => SHA, "seed" => 108
        }]
      }
      flaky_path = write_json(directory, "flaky.json", flaky_doc)
      flaky_out, flaky_err, flaky_status = Open3.capture3(
        RbConfig.ruby, "tools/gap_5_ci.rb", "stability",
        "--input", flaky_path, chdir: ROOT
      )
      assert_equal 1, flaky_status.exitstatus, flaky_err
      flaky_report = JSON.parse(flaky_out)
      assert_equal "failed", flaky_report.fetch("status")
      assert_equal 1, flaky_report.fetch("flaky_check_count")
      assert_equal 1, flaky_report.fetch("closed_conditions_expired_count")
      assert_equal 84, flaky_report.dig("closed_condition_expiry", "authority_issue")

      stable_doc = {
        "sha" => SHA,
        "seed" => 108,
        "scheduled_runs" => [{
          "run_id" => "s1", "sha" => SHA, "seed" => 108, "event" => "schedule",
          "cache_mode" => "disabled", "attempt" => 1,
          "results" => [{ "id" => "pbt", "result" => "passed" }]
        }],
        "closed_conditions" => [{
          "id" => "5.C1", "issue_id" => 5, "status" => "closed",
          "checks" => ["pbt"], "sha" => SHA, "seed" => 108
        }]
      }
      stable_path = write_json(directory, "stable.json", stable_doc)
      stable_out, stable_err, stable_status = Open3.capture3(
        RbConfig.ruby, "tools/gap_5_ci.rb", "stability",
        "--input", stable_path, chdir: ROOT
      )
      assert stable_status.success?, stable_err
      stable_report = JSON.parse(stable_out)
      assert_equal "verified", stable_report.fetch("status")
    end
  end

  def test_gap_5_3_assurance_loading_is_optional_and_marks_stale_commit_closed_conditions
    document = {
      "sha" => SHA,
      "seed" => 108,
      "scheduled_runs" => [{
        "run_id" => "s1", "sha" => SHA, "seed" => 108, "event" => "schedule",
        "cache_mode" => "disabled", "attempt" => 1,
        "results" => [{ "id" => "pbt", "result" => "passed" }]
      }]
    }
    without = V.analyze_stability(document, root: ROOT)
    assert_equal "not_evaluated", without.dig("closed_condition_expiry", "status")

    with_assurance = V.analyze_stability(document, root: ROOT, include_assurance: true)
    expiry = with_assurance.fetch("closed_condition_expiry")
    assert_operator expiry.fetch("closed_condition_count"), :>, 0
    assert_equal "expired_conditions_found", expiry.fetch("status")
    assert_operator expiry.fetch("expired_condition_count"), :>, 0
    sample = expiry.fetch("expired_conditions").first
    assert_includes sample.fetch("reasons").map { |r| r["code"] }, "stale_sha"
  end

  def test_gap_5_evidence_record_is_honest
    path = File.join(ROOT, "rails_formal/evidence/gap_5_evidence.json")
    evidence = JSON.parse(File.read(path, encoding: "utf-8"))
    assert_equal 5, evidence.fetch("issue_id")
    assert_equal 85, evidence.fetch("parent_issue_id")
    assert_equal %w[GAP.5.1 GAP.5.2 GAP.5.3], evidence.fetch("work_ids")
    assert_includes %w[not_run verified_locally_pending_clean_checkout_and_independent_review verified], evidence.fetch("status")
    %w[GAP.5.1 GAP.5.2 GAP.5.3].each do |work_id|
      assert_equal work_id, evidence.dig("criteria", work_id, "work_id")
    end
    assert_equal V::DEFAULT_SNAPSHOT_PATH, evidence.dig("snapshot_inspection", "path")
    assert_equal 22, evidence.dig("snapshot_inspection", "total_count")
    Array(evidence.fetch("commands")).each do |command|
      if command.fetch("status") == "not_run"
        assert_nil command["exit_code"], command.inspect
      else
        assert_equal 0, command["exit_code"], command.inspect
      end
    end
    assert_equal 84, evidence.dig("closed_condition_expiry_report", "authority_issue")
    assert_empty evidence.fetch("axioms")
  end
end
