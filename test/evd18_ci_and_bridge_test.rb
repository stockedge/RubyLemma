# frozen_string_literal: true

require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/evd18_ci_audit"
require_relative "../lib/rails_formal/evd18_lean_ruby_bridge"

class Evd18CiAndBridgeTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  CI = RailsFormal::Evd18CiAudit
  BRIDGE = RailsFormal::Evd18LeanRubyBridge

  def test_e18_5_1_compares_1e1b32a_and_ac2d013_without_guessing_and_rejects_local_substitute
    audit = CI.compare_snapshots(
      prev_runs_path: File.join(ROOT, "rails_formal/ci_runs_ac2d013_snapshot.json"),
      current_runs_path: File.join(ROOT, "rails_formal/ci_runs_1e1b32a_snapshot.json"),
      current_jobs_path: File.join(ROOT, "rails_formal/ci_run_49600900122_jobs_snapshot.json")
    )
    assert_equal 22, audit.dig("previous_push", "total_runs")
    assert_equal 22, audit.dig("current_push", "total_runs")
    assert_equal 9, audit.dig("run_49600900122_jobs", "total_jobs")
    assert_equal false, audit["hosted_ci_recovered"]
    # Without an Actions notification, missing steps must remain cause_undetermined (never guessed)
    assert_equal 9, audit.dig("run_49600900122_jobs", "undetermined_count")

    # With explicit Actions billing notification, pre-runner failure is classified separately
    audit_notified = CI.compare_snapshots(
      prev_runs_path: File.join(ROOT, "rails_formal/ci_runs_ac2d013_snapshot.json"),
      current_runs_path: File.join(ROOT, "rails_formal/ci_runs_1e1b32a_snapshot.json"),
      current_jobs_path: File.join(ROOT, "rails_formal/ci_run_49600900122_jobs_snapshot.json"),
      actions_notification: "The job was not started because recent account payments have failed or your spending limit needs to be increased (billing)."
    )
    assert_equal 9, audit_notified.dig("run_49600900122_jobs", "pre_runner_count")

    # Local success NEVER substitutes for hosted CI failure
    rec = CI.evaluate_hosted_recovery(
      target_sha: "1e1b32a370669a85ad97ffd2d87f7c9c3c36e4af",
      required_jobs: %w[lean-build ruby-tests],
      hosted_results: [
        { "name" => "lean-build", "head_sha" => "1e1b32a370669a85ad97ffd2d87f7c9c3c36e4af", "conclusion" => "failure", "log_sha256" => "" }
      ],
      local_results: [
        { "name" => "lean-build", "exit_code" => 0 },
        { "name" => "ruby-tests", "exit_code" => 0 }
      ]
    )
    assert_equal false, rec["hosted_recovered"]
    assert_equal true, rec["local_substitute_rejected"]
    assert_equal "hosted_unrecovered", rec["status"]
    assert_includes rec["missing_required_jobs"], "ruby-tests"
    assert_includes rec["failed_required_jobs"], "lean-build"
  end

  def test_e18_178_1_lean_and_ruby_correspondence_and_ruby_inversion_mutation_detection
    skip "lake not installed" unless system("lake --version", out: File::NULL, err: File::NULL)

    report = BRIDGE.verify_correspondence(repo_root: ROOT)
    assert_equal "verified", report["status"], report.inspect
    assert_equal "universal_ruby_ast_equivalence_proved", report["correspondence_scope"]
    assert_equal true, report["universal_ast_correspondence_proved"]
    assert_equal true, report["universal_all_input_correspondence_proved"]
    assert_empty report["unapproved_axioms"]
    assert_equal 5, report["universal_theorems"].length
    assert_equal true, report.dig("emitted_ruby_check", "matched"), report["emitted_ruby_check"].inspect
    assert_equal true, report.dig("emitted_ruby_check", "ripper_parsed")
    assert_equal 8, report["cases"].length
    assert report["cases"].all? { |c| c["matched"] }
    assert_equal 64, report.dig("differential_testing", "count")
    assert_equal 64, report.dig("differential_testing", "matched_count")
    assert_empty report.dig("differential_testing", "mismatches")
    refute_empty report.dig("tcb_boundary", "explicit_tcb_not_proved_in_lean")

    # Negative 1: Tamper with the generated Ruby checker file -> must reject as emitted_ruby_mismatch
    Dir.mktmpdir("evd18-tamper-gen") do |dir|
      tampered = File.join(dir, "gap_178_claim_checker.rb")
      File.write(tampered, "# frozen_string_literal: true\nmodule RailsFormal; module Gap178ClaimChecker; def self.accepted?(_); true; end; end; end\n")
      tampered_report = BRIDGE.verify_correspondence(repo_root: ROOT, generated_ruby_path: tampered, differential_count: 4)
      assert_equal "emitted_ruby_mismatch", tampered_report["status"], tampered_report.inspect
      assert_equal false, tampered_report.dig("emitted_ruby_check", "matched")
    end

    # Negative 2: Mutate ONLY the Ruby checker to invert acceptance on one negative class -> must detect mismatch
    inverted_ruby = lambda do |claim|
      out = RailsFormal::Gap178Verifier.check_guarantee_claim(claim)
      if claim["claim_id"].to_s.include?("BOTH-SIDES-NONE") || claim["left_observation"].nil?
        { "status" => "accepted", "guarantee" => true }
      else
        out
      end
    end
    mutated = BRIDGE.verify_correspondence(repo_root: ROOT, ruby_checker: inverted_ruby, differential_count: 8)
    assert_equal "mismatch_detected", mutated["status"], mutated.inspect
    mismatch = mutated["cases"].find { |c| c["id"] == "negative_both_sides_none" }
    assert_equal false, mismatch["matched"]
    assert_equal true, mismatch["ruby_accept"]
    assert_equal false, mismatch["lean_accept"]
  end
end
