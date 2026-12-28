# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/opt_track2_audit"

class OptTrack2AuditTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/opt_track2_audit.rb", __dir__)

  def test_full_opt_track2_audit_verifies_zero_partial_leanruby_24_theorems_and_5_areas
    Dir.mktmpdir("w222_audit_") do |dir|
      report = RailsFormal::OptTrack2Audit.run_audit(dir, root: REPO_ROOT, run_runtime: true)

      assert_equal "verified_bounded", report["status"], report.inspect
      assert_equal true, report["account_id_redacted"]
      assert_equal true, report["user_paths_redacted"]
      assert_equal false, report["normative_approved"]
      assert_equal "not_run", report["human_understanding_evaluation"]
      assert_equal "unknown", report["whole_program_unconditional_decision"]

      lean = report.fetch("lean_axiom_audit")
      assert_equal "proved", lean["status"], lean.inspect
      assert_equal 4, lean["module_count"]
      assert_operator lean["leanruby_files_scanned"], :>=, 52
      assert_equal 24, lean["expected_theorems"]
      assert_equal 24, lean["verified_theorems"]
      assert_equal [], lean["forbidden_tokens"]
      assert_equal [], lean["missing_theorems"]
      assert_equal [], lean["nonstandard_axioms"]

      probes = report.fetch("runtime_probes")
      assert_equal 5, probes.size
      %w[
        W217_cap_frontend_zero_partial
        W218_cap_rubyimport_zero_partial
        W219_cruby_insns_def_60
        W220_real_oss_pundit_devise
        W221_branch_worktree_ci_hygiene
      ].each do |key|
        assert_equal "verified", probes.dig(key, "status"), "probe #{key} failed: #{probes[key].inspect}"
      end

      assert_equal 0, probes.dig("W217_cap_frontend_zero_partial", "total_partial_count")
      assert_equal 0, probes.dig("W218_cap_rubyimport_zero_partial", "total_partial_count")
      assert_equal 60, probes.dig("W219_cruby_insns_def_60", "parsed_count")
      assert_equal "refuted", probes.dig("W219_cruby_insns_def_60", "variadic_underflow_counterexample")
      assert_equal "unknown", probes.dig("W219_cruby_insns_def_60", "unmodeled_fail_closed")
      assert_equal 11, probes.dig("W220_real_oss_pundit_devise", "pundit_files")
      assert_equal 6, probes.dig("W220_real_oss_pundit_devise", "devise_controller_files")
      assert_equal 11, probes.dig("W220_real_oss_pundit_devise", "devise_model_files")
      assert_equal "refuted", probes.dig("W220_real_oss_pundit_devise", "missing_verify_counterexample")
      assert_equal "unknown", probes.dig("W220_real_oss_pundit_devise", "dynamic_metaprog_fail_closed")
      assert_equal 0, probes.dig("W221_branch_worktree_ci_hygiene", "merged_stale_count")
      assert_equal 0, probes.dig("W221_branch_worktree_ci_hygiene", "unmerged_stale_count")
      assert_equal true, probes.dig("W221_branch_worktree_ci_hygiene", "ci_workflow_present")

      json_path = File.join(dir, "opt_track2_audit.json")
      assert File.file?(json_path)
      raw = File.binread(json_path)
      assert_equal [], RailsFormal::OptTrack2Audit.scan_pii_leaks(raw)
      parsed = JSON.parse(raw)
      assert_equal "verified_bounded", parsed["status"]
    end
  end

  def test_tampered_partial_in_rubyimport_and_sorry_in_insns60_are_rejected
    Dir.mktmpdir("w222_tamper_") do |dir|
      tampered_elab = File.join(dir, "Elaborate.lean")
      elab_src = File.read(File.join(REPO_ROOT, "LeanRuby/RubyImport/Elaborate.lean"), encoding: "UTF-8")
      File.write(tampered_elab, "#{elab_src}\npartial def badLoop (n : Nat) : Nat := badLoop n\n", encoding: "UTF-8")

      report1 = RailsFormal::OptTrack2Audit.run_audit(
        File.join(dir, "out1"),
        root: REPO_ROOT,
        file_overrides: { "LeanRuby/RubyImport/Elaborate.lean" => tampered_elab },
        run_runtime: false
      )
      assert_equal "rejected", report1["status"], report1.inspect
      assert_includes report1.dig("lean_axiom_audit", "forbidden_tokens"), "LeanRuby/RubyImport/Elaborate.lean:partial"

      tampered_insns = File.join(dir, "CrubyInsnsDef60.lean")
      insns_src = File.read(File.join(REPO_ROOT, "Rails/CrubyInsnsDef60.lean"), encoding: "UTF-8")
      File.write(tampered_insns, "#{insns_src}\ntheorem injected_bad : False := by sorry\n", encoding: "UTF-8")

      report2 = RailsFormal::OptTrack2Audit.run_audit(
        File.join(dir, "out2"),
        root: REPO_ROOT,
        file_overrides: { "Rails/CrubyInsnsDef60.lean" => tampered_insns },
        run_runtime: false
      )
      assert_equal "rejected", report2["status"], report2.inspect
      assert_includes report2.dig("lean_axiom_audit", "forbidden_tokens"), "Rails/CrubyInsnsDef60.lean:sorry"
    end
  end

  def test_cli_exits_zero_and_rejects_bad_args
    out_bad, _err_bad, status_bad = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, status_bad.exitstatus, out_bad

    Dir.mktmpdir("w222_cli_") do |dir|
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, dir)
      assert_equal 0, status.exitstatus, "stdout=#{out}\nstderr=#{err}"
      summary = JSON.parse(out)
      assert_equal "verified_bounded", summary["status"]
      assert_equal true, summary["account_id_redacted"]
      assert_equal true, summary["user_paths_redacted"]
      assert_equal false, summary["normative_approved"]
      assert_equal "not_run", summary["human_understanding_evaluation"]
      assert_equal "unknown", summary["whole_program_unconditional_decision"]
      assert_operator summary["leanruby_files_scanned"], :>=, 52
      assert_equal 4, summary["lean_modules"]
      assert_equal 24, summary["lean_theorems"]
      assert_equal 5, summary["areas_verified"]
      assert_equal 5, summary["areas_total"]
    end
  end
end
