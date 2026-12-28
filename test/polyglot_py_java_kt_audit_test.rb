# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/polyglot_py_java_kt_audit"

class PolyglotPyJavaKtAuditTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/polyglot_py_java_kt_audit.rb", __dir__)

  def test_full_polyglot_audit_verifies_zero_partial_leanruby_24_theorems_and_4_tracks
    Dir.mktmpdir("w229_audit_") do |dir|
      report = RailsFormal::PolyglotPyJavaKtAudit.run_audit(dir, root: REPO_ROOT, run_runtime: true)

      assert_equal "verified_bounded", report["status"], report.inspect
      assert_equal true, report["account_id_redacted"]
      assert_equal true, report["user_paths_redacted"]
      assert_equal false, report["normative_approved"]
      assert_equal "not_run", report["human_understanding_evaluation"]
      assert_equal "unknown", report["whole_program_unconditional_decision"]

      lean = report.fetch("lean_axiom_audit")
      assert_equal "proved", lean["status"], lean.inspect
      assert_equal 4, lean["module_count"]
      assert_operator lean["leanruby_files_scanned"], :>=, 54
      assert_equal 24, lean["expected_theorems"]
      assert_equal 24, lean["verified_theorems"]
      assert_equal [], lean["forbidden_tokens"]
      assert_equal [], lean["missing_theorems"]
      assert_equal [], lean["nonstandard_axioms"]

      probes = report.fetch("runtime_probes")
      assert_equal 4, probes.size
      %w[
        W225_multi_target_emitter
        W226_python_deep_verification
        W227_java_deep_verification
        W228_kotlin_deep_verification
      ].each do |key|
        assert_equal "verified", probes.dig(key, "status"), "probe #{key} failed: #{probes[key].inspect}"
      end

      assert_equal 0, probes.dig("W225_multi_target_emitter", "total_partial_count")
      assert_equal 28, probes.dig("W225_multi_target_emitter", "cases_agreed")
      assert_equal 28, probes.dig("W225_multi_target_emitter", "cases_total")

      assert_equal "checked", probes.dig("W226_python_deep_verification", "positive_status")
      assert_equal "refuted", probes.dig("W226_python_deep_verification", "counterexample_status")
      assert_equal "unknown", probes.dig("W226_python_deep_verification", "fail_closed_status")

      assert_equal "checked", probes.dig("W227_java_deep_verification", "positive_status")
      assert_equal "refuted", probes.dig("W227_java_deep_verification", "counterexample_status")
      assert_equal "unknown", probes.dig("W227_java_deep_verification", "fail_closed_status")

      assert_equal "checked", probes.dig("W228_kotlin_deep_verification", "positive_status")
      assert_equal "refuted", probes.dig("W228_kotlin_deep_verification", "counterexample_status")
      assert_equal "unknown", probes.dig("W228_kotlin_deep_verification", "fail_closed_status")

      json_path = File.join(dir, "polyglot_py_java_kt_audit.json")
      assert File.file?(json_path)
      raw = File.binread(json_path)
      assert_equal [], RailsFormal::PolyglotPyJavaKtAudit.scan_pii_leaks(raw)
      parsed = JSON.parse(raw)
      assert_equal "verified_bounded", parsed["status"]
    end
  end

  def test_tampered_partial_in_multitarget_and_sorry_in_kotlin_are_rejected
    Dir.mktmpdir("w229_tamper_") do |dir|
      tampered_mt = File.join(dir, "MultiTarget.lean")
      mt_src = File.read(File.join(REPO_ROOT, "LeanRuby/Emit/MultiTarget.lean"), encoding: "UTF-8")
      File.write(tampered_mt, "#{mt_src}\npartial def badEmit (n : Nat) : Nat := badEmit n\n", encoding: "UTF-8")

      report1 = RailsFormal::PolyglotPyJavaKtAudit.run_audit(
        File.join(dir, "out1"),
        root: REPO_ROOT,
        file_overrides: { "LeanRuby/Emit/MultiTarget.lean" => tampered_mt },
        run_runtime: false
      )
      assert_equal "rejected", report1["status"], report1.inspect
      assert_includes report1.dig("lean_axiom_audit", "forbidden_tokens"), "LeanRuby/Emit/MultiTarget.lean:partial"

      tampered_kt = File.join(dir, "KotlinDeepVerification.lean")
      kt_src = File.read(File.join(REPO_ROOT, "Rails/KotlinDeepVerification.lean"), encoding: "UTF-8")
      File.write(tampered_kt, "#{kt_src}\ntheorem injected_bad : False := by sorry\n", encoding: "UTF-8")

      report2 = RailsFormal::PolyglotPyJavaKtAudit.run_audit(
        File.join(dir, "out2"),
        root: REPO_ROOT,
        file_overrides: { "Rails/KotlinDeepVerification.lean" => tampered_kt },
        run_runtime: false
      )
      assert_equal "rejected", report2["status"], report2.inspect
      assert_includes report2.dig("lean_axiom_audit", "forbidden_tokens"), "Rails/KotlinDeepVerification.lean:sorry"
    end
  end

  def test_cli_exits_zero_and_rejects_bad_args
    out_bad, _err_bad, status_bad = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, status_bad.exitstatus, out_bad

    Dir.mktmpdir("w229_cli_") do |dir|
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, dir)
      assert_equal 0, status.exitstatus, "stdout=#{out}\nstderr=#{err}"
      summary = JSON.parse(out)
      assert_equal "verified_bounded", summary["status"]
      assert_equal true, summary["account_id_redacted"]
      assert_equal true, summary["user_paths_redacted"]
      assert_equal false, summary["normative_approved"]
      assert_equal "not_run", summary["human_understanding_evaluation"]
      assert_equal "unknown", summary["whole_program_unconditional_decision"]
      assert_operator summary["leanruby_files_scanned"], :>=, 54
      assert_equal 4, summary["lean_modules"]
      assert_equal 24, summary["lean_theorems"]
      assert_equal 4, summary["areas_verified"]
      assert_equal 4, summary["areas_total"]
    end
  end
end
