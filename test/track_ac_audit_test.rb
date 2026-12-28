# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/track_ac_audit"

class TrackAcAuditTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/track_ac_audit.rb", __dir__)

  def test_full_track_ac_audit_verifies_zero_partial_leanruby_30_theorems_and_5_tracks
    Dir.mktmpdir("w235_audit_") do |dir|
      report = RailsFormal::TrackAcAudit.run_audit(dir, root: REPO_ROOT, run_runtime: true)

      assert_equal "verified_bounded", report["status"], report.inspect
      assert_equal true, report["account_id_redacted"]
      assert_equal true, report["user_paths_redacted"]
      assert_equal false, report["normative_approved"]
      assert_equal "not_run", report["human_understanding_evaluation"]
      assert_equal "unknown", report["whole_program_unconditional_decision"]

      lean = report.fetch("lean_axiom_audit")
      assert_equal "proved", lean["status"], lean.inspect
      assert_equal 5, lean["module_count"]
      assert_operator lean["leanruby_files_scanned"], :>=, 55
      assert_equal 30, lean["expected_theorems"]
      assert_equal 30, lean["verified_theorems"]
      assert_equal [], lean["forbidden_tokens"]
      assert_equal [], lean["missing_theorems"]
      assert_equal [], lean["nonstandard_axioms"]

      probes = report.fetch("runtime_probes")
      assert_equal 5, probes.size
      %w[
        W230_e2e_compiler_bridge
        W231_compiler_higher_order_poly
        W232_rspec_hierarchy_request_extract
        W233_stateful_multi_method_cegis
        W234_extended_domain_ambiguity
      ].each do |key|
        assert_equal "verified", probes.dig(key, "status"), "probe #{key} failed: #{probes[key].inspect}"
      end

      assert_equal 0, probes.dig("W230_e2e_compiler_bridge", "total_partial_count")
      assert_operator probes.dig("W230_e2e_compiler_bridge", "cases_passed"), :>=, 22
      assert_equal true, probes.dig("W230_e2e_compiler_bridge", "yarv_iseq_compiled")

      %w[
        W231_compiler_higher_order_poly
        W232_rspec_hierarchy_request_extract
        W233_stateful_multi_method_cegis
        W234_extended_domain_ambiguity
      ].each do |key|
        assert_equal "checked", probes.dig(key, "positive_status")
        assert_equal "refuted", probes.dig(key, "counterexample_status")
        assert_equal "unknown", probes.dig(key, "fail_closed_status")
      end

      json_path = File.join(dir, "track_ac_audit.json")
      assert File.file?(json_path)
      raw = File.binread(json_path)
      assert_equal [], RailsFormal::TrackAcAudit.scan_pii_leaks(raw)
      parsed = JSON.parse(raw)
      assert_equal "verified_bounded", parsed["status"]
    end
  end

  def test_tampered_partial_in_e2e_and_sorry_in_ambiguity_are_rejected
    Dir.mktmpdir("w235_tamper_") do |dir|
      tampered_e2e = File.join(dir, "EndToEndBridgeProofs.lean")
      e2e_src = File.read(File.join(REPO_ROOT, "LeanRuby/Emit/EndToEndBridgeProofs.lean"), encoding: "UTF-8")
      File.write(tampered_e2e, "#{e2e_src}\npartial def badBridge (n : Nat) : Nat := badBridge n\n", encoding: "UTF-8")

      report1 = RailsFormal::TrackAcAudit.run_audit(
        File.join(dir, "out1"),
        root: REPO_ROOT,
        file_overrides: { "LeanRuby/Emit/EndToEndBridgeProofs.lean" => tampered_e2e },
        run_runtime: false
      )
      assert_equal "rejected", report1["status"], report1.inspect
      assert_includes report1.dig("lean_axiom_audit", "forbidden_tokens"), "LeanRuby/Emit/EndToEndBridgeProofs.lean:partial"

      tampered_amb = File.join(dir, "ExtendedDomainAmbiguity.lean")
      amb_src = File.read(File.join(REPO_ROOT, "Rails/ExtendedDomainAmbiguity.lean"), encoding: "UTF-8")
      File.write(tampered_amb, "#{amb_src}\ntheorem injected_bad : False := by sorry\n", encoding: "UTF-8")

      report2 = RailsFormal::TrackAcAudit.run_audit(
        File.join(dir, "out2"),
        root: REPO_ROOT,
        file_overrides: { "Rails/ExtendedDomainAmbiguity.lean" => tampered_amb },
        run_runtime: false
      )
      assert_equal "rejected", report2["status"], report2.inspect
      assert_includes report2.dig("lean_axiom_audit", "forbidden_tokens"), "Rails/ExtendedDomainAmbiguity.lean:sorry"
    end
  end

  def test_cli_exits_zero_and_rejects_bad_args
    out_bad, _err_bad, status_bad = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, status_bad.exitstatus, out_bad

    Dir.mktmpdir("w235_cli_") do |dir|
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, dir)
      assert_equal 0, status.exitstatus, "stdout=#{out}\nstderr=#{err}"
      summary = JSON.parse(out)
      assert_equal "verified_bounded", summary["status"]
      assert_equal true, summary["account_id_redacted"]
      assert_equal true, summary["user_paths_redacted"]
      assert_equal false, summary["normative_approved"]
      assert_equal "not_run", summary["human_understanding_evaluation"]
      assert_equal "unknown", summary["whole_program_unconditional_decision"]
      assert_operator summary["leanruby_files_scanned"], :>=, 55
      assert_equal 5, summary["lean_modules"]
      assert_equal 30, summary["lean_theorems"]
      assert_equal 5, summary["areas_verified"]
      assert_equal 5, summary["areas_total"]
    end
  end
end
