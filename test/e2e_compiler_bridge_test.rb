# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/e2e_compiler_bridge"

class E2eCompilerBridgeTest < Minitest::Test
  MODULE = RailsFormal::E2eCompilerBridge
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/e2e_compiler_bridge.rb", __dir__)

  def test_full_audit_six_theorems_and_live_prism_cruby_yarv_probes
    Dir.mktmpdir("w230_full_") do |dir|
      report = MODULE.run_audit(dir, root: REPO_ROOT, run_runtime: true)

      assert_equal "verified", report["status"], report.inspect
      assert_equal "W230", report["work_id"]
      assert_equal 0, report["total_partial_count"]
      assert_equal 6, report["verified_theorems"]
      assert_equal 6, report["expected_theorems"]
      assert_equal true, report["user_paths_redacted"]
      assert_equal false, report["normative_approved"]
      assert_equal "unknown", report["unbounded_lean_compilation"]
      assert_equal "unknown", report["dynamic_ruby_monkey_patch"]
      assert_equal "unknown", report["whole_program_unconditional_decision"]
      assert_equal "unknown", report.dig("honest_boundaries", "unbounded_lean_compilation")
      assert_equal "unknown", report.dig("honest_boundaries", "dynamic_ruby_monkey_patch")
      assert_equal "unknown", report.dig("honest_boundaries", "whole_program_unconditional_decision")

      lean = report.fetch("lean_audit")
      assert_equal "proved", lean["status"], lean.inspect
      assert_equal 0, lean["total_partial_count"]
      assert_equal 6, lean["expected_theorems"]
      assert_equal 6, lean["verified_theorems"]
      assert_equal [], lean["forbidden_tokens"]
      assert_equal [], lean["non_ascii_files"]
      assert_equal [], lean["missing_theorems"]
      assert_equal [], lean["nonstandard_axioms"]
      MODULE::EXPECTED_THEOREMS.each do |thm|
        assert_equal true, lean.dig("theorems", thm, "standard_only"), "theorem failed: #{thm}"
      end

      probes = report.fetch("live_probes")
      assert_equal "verified", probes["status"], probes.inspect
      assert_equal true, probes["prism_parse_success"]
      assert_equal [], probes["prism_errors"]
      assert_equal true, probes["yarv_iseq_compiled"]
      assert_equal true, probes["yarv_method_iseqs_verified"]
      assert_operator probes["yarv_disasm_lines"], :>, 20
      assert_equal true, probes["emitted_contains_while_true"]
      assert_equal true, probes["emitted_contains_option_some"]
      assert_equal true, probes["emitted_contains_nat_guard"]
      assert_equal true, probes["countdown_self_loop"]
      assert_equal true, probes["sum_nats_self_loop"]
      assert_operator probes["cases_passed"], :>=, 12
      assert_equal probes["cases_total"], probes["cases_passed"]
      assert_equal 0, probes["cases_failed"]
      assert_includes probes["ruby_description"], "3.4.13"

      # Verify JSON report on disk has zero PII / zero user-home paths
      json_path = File.join(dir, "e2e_compiler_bridge.json")
      assert File.file?(json_path)
      raw = File.binread(json_path)
      assert_equal [], MODULE.scan_pii_leaks(raw), "PII/path leak detected in report JSON"
      refute_match(%r{[A-Za-z]:[/\\]Users[/\\]}, raw)
    end
  end

  def test_tamper_sorry_and_partial_are_rejected
    Dir.mktmpdir("w230_tamper_") do |dir|
      orig_src = File.read(
        File.join(REPO_ROOT, "LeanRuby/Emit/EndToEndBridgeProofs.lean"),
        encoding: "UTF-8"
      )

      # 1. Inject `sorry`
      tampered_sorry = File.join(dir, "EndToEndBridgeProofs_sorry.lean")
      File.write(tampered_sorry, "#{orig_src}\ntheorem bad_sorry : False := by sorry\n", encoding: "UTF-8")

      rep_sorry = MODULE.run_audit(
        File.join(dir, "out_sorry"),
        root: REPO_ROOT,
        file_overrides: { "LeanRuby/Emit/EndToEndBridgeProofs.lean" => tampered_sorry },
        run_runtime: false
      )
      assert_equal "rejected", rep_sorry["status"], rep_sorry.inspect
      assert_equal "rejected", rep_sorry.dig("lean_audit", "status")
      assert_includes rep_sorry.dig("lean_audit", "forbidden_tokens"),
                      "LeanRuby/Emit/EndToEndBridgeProofs.lean:sorry"

      # 2. Inject `partial`
      tampered_partial = File.join(dir, "EndToEndBridgeProofs_partial.lean")
      File.write(tampered_partial, "#{orig_src}\npartial def badLoop (n : Nat) : Nat := badLoop n\n", encoding: "UTF-8")

      rep_partial = MODULE.run_audit(
        File.join(dir, "out_partial"),
        root: REPO_ROOT,
        file_overrides: { "LeanRuby/Emit/EndToEndBridgeProofs.lean" => tampered_partial },
        run_runtime: false
      )
      assert_equal "rejected", rep_partial["status"], rep_partial.inspect
      assert_equal "rejected", rep_partial.dig("lean_audit", "status")
      assert_equal 1, rep_partial["total_partial_count"]
      assert_equal 1, rep_partial.dig("lean_audit", "total_partial_count")
      assert_includes rep_partial.dig("lean_audit", "forbidden_tokens"),
                      "LeanRuby/Emit/EndToEndBridgeProofs.lean:partial"
    end
  end

  def test_cli_exit_codes_zero_and_two_and_zero_user_paths
    out_empty, _err_empty, st_empty = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, st_empty.exitstatus, out_empty

    out_flag, _err_flag, st_flag = Open3.capture3(RbConfig.ruby, TOOL, "--bad-flag")
    assert_equal 2, st_flag.exitstatus, out_flag

    out_extra, _err_extra, st_extra = Open3.capture3(RbConfig.ruby, TOOL, "a", "b")
    assert_equal 2, st_extra.exitstatus, out_extra

    Dir.mktmpdir("w230_cli_") do |dir|
      out, err, st = Open3.capture3(RbConfig.ruby, TOOL, dir)
      assert_equal 0, st.exitstatus, "stdout=#{out}\nstderr=#{err}"
      assert_equal [], MODULE.scan_pii_leaks(out), "PII/path leak in CLI stdout"
      refute_match(%r{[A-Za-z]:[/\\]Users[/\\]}, out)

      summary = JSON.parse(out)
      assert_equal "verified", summary["status"]
      assert_equal "W230", summary["work_id"]
      assert_equal 0, summary["total_partial_count"]
      assert_equal 6, summary["verified_theorems"]
      assert_equal 6, summary["expected_theorems"]
      assert_equal true, summary["user_paths_redacted"]
      assert_equal false, summary["normative_approved"]
      assert_equal "unknown", summary["unbounded_lean_compilation"]
      assert_equal "unknown", summary["dynamic_ruby_monkey_patch"]
      assert_equal "unknown", summary["whole_program_unconditional_decision"]
      assert_equal "verified", summary["live_probes_status"]
      assert_operator summary["cases_passed"], :>=, 12
      assert_equal summary["cases_total"], summary["cases_passed"]
      assert_equal true, summary["yarv_iseq_compiled"]
    end
  end
end
