# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cloudflare_deep_audit"

class CloudflareDeepAuditTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/cloudflare_deep_audit.rb", __dir__)

  def test_full_cloudflare_deep_audit_verifies_25_theorems_and_4_live_areas
    Dir.mktmpdir("w203_audit_") do |dir|
      report = RailsFormal::CloudflareDeepAudit.run_audit(dir, root: REPO_ROOT, run_runtime: true)

      assert_equal "verified_bounded", report["status"], report.inspect
      assert_equal true, report["account_id_redacted"]
      assert_equal false, report["normative_approved"]
      assert_equal "not_run", report["human_understanding_evaluation"]
      assert_equal "unknown", report["llm_stochastic_generalization"]
      assert_equal "blocked_not_installed", report["live_postgresql_server_execution"]
      assert_equal "unknown", report["whole_program_unconditional_decision"]

      lean = report.fetch("lean_axiom_audit")
      assert_equal "proved", lean["status"], lean.inspect
      assert_equal 4, lean["module_count"]
      assert_equal 25, lean["expected_theorems"]
      assert_equal 25, lean["verified_theorems"]
      assert_equal [], lean["forbidden_tokens"]
      assert_equal [], lean["missing_theorems"]
      assert_equal [], lean["nonstandard_axioms"]
      assert_equal 0, lean.dig("static_files", "LeanRuby/Emit/Tail.lean", "partial_printExprTail_count")

      probes = report.fetch("runtime_probes")
      assert_equal 4, probes.size
      %w[
        W199_cap_tail_num_print
        W200_cruby_insns_def_parser
        W201_cloudflare_d1_sync
        W202_cloudflare_ai_eval
      ].each do |key|
        assert_equal "verified", probes.dig(key, "status"), "probe #{key} failed: #{probes[key].inspect}"
      end

      assert_equal 0, probes.dig("W199_cap_tail_num_print", "partial_count_in_tail_lean")
      assert_equal true, probes.dig("W199_cap_tail_num_print", "prism_all_parsed")
      assert_equal "refuted", probes.dig("W200_cruby_insns_def_parser", "malformed_rejected_status")
      assert_equal "unknown", probes.dig("W200_cruby_insns_def_parser", "unmodeled_macro_fail_closed")
      assert_equal "refuted", probes.dig("W201_cloudflare_d1_sync", "unbatched_counterexample")
      assert_equal "unknown", probes.dig("W201_cloudflare_d1_sync", "edge_replica_lag_fail_closed")
      assert_equal true, probes.dig("W201_cloudflare_d1_sync", "account_id_redacted")
      assert_equal [], probes.dig("W201_cloudflare_d1_sync", "pii_leaks")
      assert_equal "refuted", probes.dig("W202_cloudflare_ai_eval", "hallucination_counterexample")
      assert_equal "unknown", probes.dig("W202_cloudflare_ai_eval", "stochastic_generalization_fail_closed")
      assert_equal "not_run", probes.dig("W202_cloudflare_ai_eval", "human_understanding_evaluation")
      assert_equal false, probes.dig("W202_cloudflare_ai_eval", "normative_approved")
      assert_equal true, probes.dig("W202_cloudflare_ai_eval", "account_id_redacted")
      assert_equal [], probes.dig("W202_cloudflare_ai_eval", "pii_leaks")

      boundaries = report.fetch("honest_boundaries")
      assert_equal 13, boundaries.size
      assert_equal "blocked_not_installed", boundaries["live_postgresql_server_execution"]
      assert_equal "not_run", boundaries["human_understanding_evaluation"]
      assert_equal "unknown", boundaries["llm_stochastic_generalization"]
      assert_equal "unknown", boundaries["whole_program_unconditional_decision"]

      json_path = File.join(dir, "cloudflare_deep_audit.json")
      assert File.file?(json_path)
      raw = File.binread(json_path)
      assert_equal [], RailsFormal::CloudflareDeepAudit.scan_pii_leaks(raw)
      parsed = JSON.parse(raw)
      assert_equal "verified_bounded", parsed["status"]
    end
  end

  def test_tampered_sorry_and_partial_printExprTail_are_rejected
    Dir.mktmpdir("w203_tamper_") do |dir|
      tampered_d1 = File.join(dir, "CloudflareD1Sync.lean")
      src = File.read(File.join(REPO_ROOT, "Rails/CloudflareD1Sync.lean"), encoding: "UTF-8")
      File.write(tampered_d1, "#{src}\ntheorem injected_bad : False := by sorry\n", encoding: "UTF-8")

      report1 = RailsFormal::CloudflareDeepAudit.run_audit(
        File.join(dir, "out1"),
        root: REPO_ROOT,
        file_overrides: { "Rails/CloudflareD1Sync.lean" => tampered_d1 },
        run_runtime: false
      )
      assert_equal "rejected", report1["status"], report1.inspect
      assert_equal "rejected", report1.dig("lean_axiom_audit", "status")
      refute_empty report1.dig("lean_axiom_audit", "forbidden_tokens")

      tampered_tail = File.join(dir, "Tail.lean")
      tail_src = File.read(File.join(REPO_ROOT, "LeanRuby/Emit/Tail.lean"), encoding: "UTF-8")
      File.write(tampered_tail, tail_src.sub(/\bdef printExprTail\b/, "partial def printExprTail"), encoding: "UTF-8")

      report2 = RailsFormal::CloudflareDeepAudit.run_audit(
        File.join(dir, "out2"),
        root: REPO_ROOT,
        file_overrides: { "LeanRuby/Emit/Tail.lean" => tampered_tail },
        run_runtime: false
      )
      assert_equal "rejected", report2["status"], report2.inspect
      assert_equal "rejected", report2.dig("lean_axiom_audit", "status")
      assert_includes report2.dig("lean_axiom_audit", "forbidden_tokens"),
                      "LeanRuby/Emit/Tail.lean:partial_def_printExprTail"
    end
  end

  def test_cli_exits_zero_and_rejects_bad_args
    out_bad, _err_bad, status_bad = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, status_bad.exitstatus, out_bad

    Dir.mktmpdir("w203_cli_") do |dir|
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, dir)
      assert_equal 0, status.exitstatus, "stdout=#{out}\nstderr=#{err}"
      summary = JSON.parse(out)
      assert_equal "verified_bounded", summary["status"]
      assert_equal true, summary["account_id_redacted"]
      assert_equal false, summary["normative_approved"]
      assert_equal "not_run", summary["human_understanding_evaluation"]
      assert_equal "unknown", summary["llm_stochastic_generalization"]
      assert_equal "blocked_not_installed", summary["live_postgresql_server_execution"]
      assert_equal "unknown", summary["whole_program_unconditional_decision"]
      assert_equal 4, summary["lean_modules"]
      assert_equal 25, summary["lean_theorems"]
      assert_equal 4, summary["areas_verified"]
      assert_equal 4, summary["areas_total"]
    end
  end
end
