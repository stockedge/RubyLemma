# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/opt_track1_audit"

class OptTrack1AuditTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/opt_track1_audit.rb", __dir__)

  def test_full_opt_track1_audit_verifies_24_theorems_zero_partial_emit_and_5_areas
    Dir.mktmpdir("w216_audit_") do |dir|
      report = RailsFormal::OptTrack1Audit.run_audit(dir, root: REPO_ROOT, run_runtime: true)

      assert_equal "verified_bounded", report["status"], report.inspect
      assert_equal true, report["account_id_redacted"]
      assert_equal true, report["user_paths_redacted"]
      assert_equal false, report["normative_approved"]
      assert_equal "not_run", report["human_understanding_evaluation"]
      assert_equal "blocked_not_installed", report["live_mysql_server_execution"]
      assert_equal "blocked_not_installed", report["live_redis_server_execution"]
      assert_equal "blocked_not_installed", report["live_kafka_server_execution"]
      assert_equal "unknown", report["whole_program_unconditional_decision"]

      lean = report.fetch("lean_axiom_audit")
      assert_equal "proved", lean["status"], lean.inspect
      assert_equal 4, lean["module_count"]
      assert_operator lean["emit_files_scanned"], :>=, 15
      assert_equal 24, lean["expected_theorems"]
      assert_equal 24, lean["verified_theorems"]
      assert_equal [], lean["forbidden_tokens"]
      assert_equal [], lean["missing_theorems"]
      assert_equal [], lean["nonstandard_axioms"]

      probes = report.fetch("runtime_probes")
      assert_equal 5, probes.size
      %w[
        W211_cap_emit_zero_partial
        W212_external_broker_mysql_probe
        W213_real_oss_rails_extraction
        W214_worktree_hygiene_and_legacy_integration
        W215_cruby_insns_def_30
      ].each do |key|
        assert_equal "verified", probes.dig(key, "status"), "probe #{key} failed: #{probes[key].inspect}"
      end

      assert_equal 0, probes.dig("W211_cap_emit_zero_partial", "total_partial_count")
      assert_equal "refuted", probes.dig("W212_external_broker_mysql_probe", "counterexample_status")
      assert_equal "blocked_not_installed", probes.dig("W212_external_broker_mysql_probe", "live_mysql_server_execution")
      assert_equal "blocked_not_installed", probes.dig("W212_external_broker_mysql_probe", "live_redis_server_execution")
      assert_equal "blocked_not_installed", probes.dig("W212_external_broker_mysql_probe", "live_kafka_server_execution")
      assert_equal "ankane/blazer", probes.dig("W213_real_oss_rails_extraction", "upstream_repo")
      assert_equal "MIT", probes.dig("W213_real_oss_rails_extraction", "upstream_spdx_license")
      assert_equal 9, probes.dig("W213_real_oss_rails_extraction", "model_files")
      assert_equal 5, probes.dig("W213_real_oss_rails_extraction", "controller_files")
      assert_equal "refuted", probes.dig("W213_real_oss_rails_extraction", "missing_auth_counterexample")
      assert_equal "unknown", probes.dig("W213_real_oss_rails_extraction", "dynamic_metaprog_fail_closed")
      assert_equal true, probes.dig("W214_worktree_hygiene_and_legacy_integration", "legacy_files_present")
      assert_equal 30, probes.dig("W215_cruby_insns_def_30", "parsed_count")
      assert_equal "refuted", probes.dig("W215_cruby_insns_def_30", "zero_div_counterexample")
      assert_equal "unknown", probes.dig("W215_cruby_insns_def_30", "unmodeled_fail_closed")

      json_path = File.join(dir, "opt_track1_audit.json")
      assert File.file?(json_path)
      raw = File.binread(json_path)
      assert_equal [], RailsFormal::OptTrack1Audit.scan_pii_leaks(raw)
      parsed = JSON.parse(raw)
      assert_equal "verified_bounded", parsed["status"]
    end
  end

  def test_tampered_partial_in_adt_and_sorry_in_insns30_are_rejected
    Dir.mktmpdir("w216_tamper_") do |dir|
      tampered_adt = File.join(dir, "Adt.lean")
      adt_src = File.read(File.join(REPO_ROOT, "LeanRuby/Emit/Adt.lean"), encoding: "UTF-8")
      File.write(tampered_adt, adt_src.sub(/\bdef printTypeGuard\b/, "partial def printTypeGuard"), encoding: "UTF-8")

      report1 = RailsFormal::OptTrack1Audit.run_audit(
        File.join(dir, "out1"),
        root: REPO_ROOT,
        file_overrides: { "LeanRuby/Emit/Adt.lean" => tampered_adt },
        run_runtime: false
      )
      assert_equal "rejected", report1["status"], report1.inspect
      assert_includes report1.dig("lean_axiom_audit", "forbidden_tokens"), "LeanRuby/Emit/Adt.lean:partial"

      tampered_insns = File.join(dir, "CrubyInsnsDef30.lean")
      insns_src = File.read(File.join(REPO_ROOT, "Rails/CrubyInsnsDef30.lean"), encoding: "UTF-8")
      File.write(tampered_insns, "#{insns_src}\ntheorem injected_bad : False := by sorry\n", encoding: "UTF-8")

      report2 = RailsFormal::OptTrack1Audit.run_audit(
        File.join(dir, "out2"),
        root: REPO_ROOT,
        file_overrides: { "Rails/CrubyInsnsDef30.lean" => tampered_insns },
        run_runtime: false
      )
      assert_equal "rejected", report2["status"], report2.inspect
      assert_includes report2.dig("lean_axiom_audit", "forbidden_tokens"), "Rails/CrubyInsnsDef30.lean:sorry"
    end
  end

  def test_cli_exits_zero_and_rejects_bad_args
    out_bad, _err_bad, status_bad = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, status_bad.exitstatus, out_bad

    Dir.mktmpdir("w216_cli_") do |dir|
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, dir)
      assert_equal 0, status.exitstatus, "stdout=#{out}\nstderr=#{err}"
      summary = JSON.parse(out)
      assert_equal "verified_bounded", summary["status"]
      assert_equal true, summary["account_id_redacted"]
      assert_equal true, summary["user_paths_redacted"]
      assert_equal false, summary["normative_approved"]
      assert_equal "not_run", summary["human_understanding_evaluation"]
      assert_equal "blocked_not_installed", summary["live_mysql_server_execution"]
      assert_equal "blocked_not_installed", summary["live_redis_server_execution"]
      assert_equal "blocked_not_installed", summary["live_kafka_server_execution"]
      assert_equal "unknown", summary["whole_program_unconditional_decision"]
      assert_operator summary["emit_files_scanned"], :>=, 15
      assert_equal 4, summary["lean_modules"]
      assert_equal 24, summary["lean_theorems"]
      assert_equal 5, summary["areas_verified"]
      assert_equal 5, summary["areas_total"]
    end
  end
end
