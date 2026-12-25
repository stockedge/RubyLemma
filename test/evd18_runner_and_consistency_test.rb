# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/evd18_runner"
require_relative "../lib/rails_formal/evd18_consistency"

class Evd18RunnerAndConsistencyTest < Minitest::Test
  R = RailsFormal::Evd18Runner
  C = RailsFormal::Evd18Consistency
  ROOT = File.expand_path("..", __dir__)

  def sample_plan(cwd, sha: "1e1b32a370669a85ad97ffd2d87f7c9c3c36e4af", cmds: nil, review_status: "approved")
    File.write(File.join(cwd, "sample.rb"), "x = 1\n")
    R.build_plan(
      issue_id: 181,
      work_ids: %w[E18.181.1 E18.181.2],
      target_sha: sha,
      source_files: ["sample.rb"],
      review_status: review_status,
      commands: cmds || [
        {
          "id" => "unit_ok",
          "kind" => "minitest",
          "required" => true,
          "argv" => [RbConfig.ruby, "-e", 'puts "3 runs, 9 assertions, 0 failures, 0 errors, 0 skips"']
        }
      ]
    )
  end

  def test_e18_181_1_plan_result_separation_real_subprocess_and_failure_modes
    Dir.mktmpdir("evd18-runner") do |dir|
      log_dir = File.join(dir, "logs")
      plan = sample_plan(dir)
      artifact = R.execute_plan(plan, cwd: dir, log_dir: log_dir)

      assert_equal "verified", artifact["status"]
      assert_equal 3, artifact.dig("test_counts", "runs")
      assert_equal 9, artifact.dig("test_counts", "assertions")
      assert_equal 0, artifact.dig("test_counts", "failures")
      assert_equal 1, artifact["attempts"].length
      assert_equal "independent_runner", artifact["origin"]

      # Verify consistency checker accepts genuine runner output
      check = C.inspect_evidence(artifact, repo_root: dir, log_dir: log_dir,
                                           expected_target_sha: plan["target_sha"],
                                           require_independent_review: true)
      assert_equal "verified", check["status"], check.inspect

      # Permission denied / not started / killed before completion never produce passed
      %w[permission_denied not_started signaled].each do |mode|
        bad_exec = ->(_spec, cwd:, env:) { { stdout: "", stderr: "blocked", exit_code: nil, signal: mode == "signaled" ? 9 : nil, status: mode } }
        bad_art = R.execute_plan(plan, cwd: dir, log_dir: log_dir, executor: bad_exec)
        refute_equal "verified", bad_art["status"]
        refute_equal "passed", bad_art["commands"].first["outcome"]
      end
    end
  end

  def test_e18_181_2_rejects_pr_json_manual_edit_log_deletion_log_reuse_and_preserves_retry_history
    Dir.mktmpdir("evd18-runner-sec") do |dir|
      log_dir = File.join(dir, "logs")
      plan = sample_plan(dir)

      # Attempt 1 fails, Attempt 2 passes -> retry history preserves attempt 1 failure
      fail_exec = ->(_spec, cwd:, env:) { { stdout: "1 runs, 1 assertions, 1 failures, 0 errors, 0 skips", stderr: "", exit_code: 1, signal: nil, status: "failed" } }
      art1 = R.execute_plan(plan, cwd: dir, log_dir: log_dir, run_id: "run-retry-1", executor: fail_exec)
      assert_equal "failed", art1["status"]

      art2 = R.execute_plan(plan, cwd: dir, log_dir: log_dir, run_id: "run-retry-2", previous_attempts: art1["attempts"])
      assert_equal "verified", art2["status"]
      assert_equal 2, art2["attempts"].length
      assert_equal "failed", art2["attempts"][0]["status"]
      assert_equal "verified", art2["attempts"][1]["status"]

      # Self-reported PR JSON rejected
      pr_json = JSON.parse(JSON.generate(art2))
      pr_json["origin"] = "implementation_pr"
      v_pr = R.verify_runner_artifact(pr_json, log_dir: log_dir)
      assert_equal false, v_pr["valid"]
      assert v_pr["errors"].any? { |e| e.start_with?("untrusted_origin:") }

      # Manual edit after signing rejected
      tampered = JSON.parse(JSON.generate(art2))
      tampered["test_counts"]["runs"] = 999
      v_tamper = R.verify_runner_artifact(tampered, log_dir: log_dir)
      assert_equal false, v_tamper["valid"]
      assert_includes v_tamper["errors"], "signature_mismatch"

      # Duplicate run_id with different content rejected
      seen = {}
      assert_equal true, R.verify_runner_artifact(art2, log_dir: log_dir, seen_run_ids: seen)["valid"]
      art_same_id = R.execute_plan(plan, cwd: dir, log_dir: log_dir, run_id: "run-retry-2")
      v_dup = R.verify_runner_artifact(art_same_id, log_dir: log_dir, seen_run_ids: seen)
      assert_equal false, v_dup["valid"]
      assert v_dup["errors"].any? { |e| e.start_with?("duplicate_run_id_conflict:") }

      # Missing required raw log rejected
      stdout_path = File.join(log_dir, art2["commands"].first["stdout_log"])
      File.delete(stdout_path)
      v_missing = R.verify_runner_artifact(art2, log_dir: log_dir)
      assert_equal false, v_missing["valid"]
      assert v_missing["errors"].any? { |e| e.start_with?("log_missing:") }
    end
  end

  def test_e18_52_1_and_2_fixed_negatives_sha_mismatch_unreviewed_and_optional_distinction
    fixed = C.verify_fixed_negatives
    assert_equal true, fixed["all_rejected"], fixed.inspect

    Dir.mktmpdir("evd18-consistency") do |dir|
      log_dir = File.join(dir, "logs")
      plan = sample_plan(dir, review_status: "not_run", cmds: [
        {
          "id" => "req_unit",
          "kind" => "minitest",
          "required" => true,
          "argv" => [RbConfig.ruby, "-e", 'puts "2 runs, 4 assertions, 0 failures, 0 errors, 0 skips"']
        },
        {
          "id" => "opt_check",
          "kind" => "cli",
          "required" => false,
          "argv" => [RbConfig.ruby, "-e", "exit 0"]
        }
      ])
      art = R.execute_plan(plan, cwd: dir, log_dir: log_dir)

      # Unreviewed -> unverified when independent review required
      unrev = C.inspect_evidence(art, repo_root: dir, log_dir: log_dir, require_independent_review: true)
      assert_equal "unverified", unrev["status"]
      assert unrev["unverified_reasons"].any? { |r| r.start_with?("independent_review_not_approved:") }

      # Wrong SHA -> invalid
      wrong_sha = C.inspect_evidence(art, repo_root: dir, log_dir: log_dir, expected_target_sha: "0000000")
      assert_equal "invalid", wrong_sha["status"]
      assert wrong_sha["invalid_reasons"].any? { |r| r.start_with?("commit_sha_mismatch:") }

      # Source file modified after run -> SHA-256 mismatch -> invalid (#37/#191 pattern)
      File.write(File.join(dir, "sample.rb"), "x = 2\n")
      sha_mismatch = C.inspect_evidence(art, repo_root: dir, log_dir: log_dir)
      assert_equal "invalid", sha_mismatch["status"]
      assert sha_mismatch["invalid_reasons"].any? { |r| r.start_with?("input_hash_mismatch:") }

      # Assertion-only without runs/failures -> invalid
      assert_only = {
        "status" => "verified",
        "commit" => "1e1b32a",
        "commands" => [{ "id" => "c", "status" => "passed", "exit_code" => 0 }],
        "test_counts" => { "status" => "passed", "assertions" => 100 }
      }
      res_ao = C.inspect_evidence(assert_only)
      assert_equal "invalid", res_ao["status"]
      assert_includes res_ao["invalid_reasons"], "assertions_only_without_runs_and_failures"
    end
  end
end
