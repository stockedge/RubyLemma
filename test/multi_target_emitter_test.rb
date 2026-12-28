# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/multi_target_emitter"

class MultiTargetEmitterTest < Minitest::Test
  MODULE = RailsFormal::MultiTargetEmitter
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/multi_target_emitter.rb", __dir__)

  def test_zero_partial_six_theorems_and_four_way_live_differential_agreement
    Dir.mktmpdir("w225_full_") do |dir|
      report = MODULE.run_audit(dir, root: REPO_ROOT, run_runtime: true)

      assert_equal "verified", report["status"], report.inspect
      assert_equal "W225", report["work_id"]
      assert_equal true, report["user_paths_redacted"]
      assert_equal false, report["normative_approved"]
      assert_equal "unknown", report["full_arbitrary_polyglot_equivalence"]
      assert_equal "unknown", report["java_kotlin_int64_overflow_vs_arbitrary_precision"]
      assert_equal "unknown", report["whole_program_unconditional_decision"]
      assert_equal "unknown", report.dig("honest_boundaries", "full_arbitrary_polyglot_equivalence")
      assert_equal "unknown", report.dig("honest_boundaries", "java_kotlin_int64_overflow_vs_arbitrary_precision")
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

      diff = report.fetch("four_way_differential")
      assert_equal "verified", diff["status"], diff.inspect
      assert_equal 4, diff["programs_count"]
      assert_equal MODULE::TEST_VECTORS.size, diff["cases_total"]
      assert_equal MODULE::TEST_VECTORS.size, diff["cases_agreed"]
      assert_equal [], diff["mismatches"]
      assert_equal "passed", diff.dig("emission", "status")
      assert_equal 16, diff.dig("emission", "emitted_files")
      assert_equal true, diff.dig("emission", "empty_rejected")
      assert_equal true, diff.dig("emission", "bad_name_rejected")

      %w[ruby python java kotlin].each do |lang|
        assert_equal "passed", diff.dig("executions", lang), "runtime #{lang} failed: #{diff.inspect}"
      end
      assert_includes diff.dig("runtimes", "ruby"), "3.4.13"
      assert_includes diff.dig("runtimes", "python"), "Python 3."
      assert_includes diff.dig("runtimes", "javac"), "21"
      assert_includes diff.dig("runtimes", "kotlin"), "2.2.21"

      # Verify JSON report on disk has zero PII / zero user-home paths
      json_path = File.join(dir, "multi_target_emitter.json")
      assert File.file?(json_path)
      raw = File.binread(json_path)
      assert_equal [], MODULE.scan_pii_leaks(raw), "PII/path leak detected in report JSON"
      refute_match(%r{[A-Za-z]:[/\\]Users[/\\]}, raw)
    end
  end

  def test_tamper_partial_and_sorry_are_rejected
    Dir.mktmpdir("w225_tamper_") do |dir|
      # 1. Inject `partial` into MultiTarget.lean
      tampered_mt = File.join(dir, "MultiTarget.lean")
      mt_src = File.read(File.join(REPO_ROOT, "LeanRuby/Emit/MultiTarget.lean"), encoding: "UTF-8")
      File.write(tampered_mt, "#{mt_src}\npartial def badLoop (n : Nat) : Nat := badLoop n\n", encoding: "UTF-8")

      rep1 = MODULE.run_audit(
        File.join(dir, "out_partial"),
        root: REPO_ROOT,
        file_overrides: { "LeanRuby/Emit/MultiTarget.lean" => tampered_mt },
        run_runtime: false
      )
      assert_equal "rejected", rep1["status"], rep1.inspect
      assert_equal "rejected", rep1.dig("lean_audit", "status")
      assert_equal 1, rep1.dig("lean_audit", "total_partial_count")
      assert_includes rep1.dig("lean_audit", "forbidden_tokens"), "LeanRuby/Emit/MultiTarget.lean:partial"

      # 2. Inject `sorry` into MultiTargetProofs.lean
      tampered_proofs = File.join(dir, "MultiTargetProofs.lean")
      proofs_src = File.read(File.join(REPO_ROOT, "LeanRuby/Emit/MultiTargetProofs.lean"), encoding: "UTF-8")
      File.write(tampered_proofs, "#{proofs_src}\ntheorem bad_sorry : False := by sorry\n", encoding: "UTF-8")

      rep2 = MODULE.run_audit(
        File.join(dir, "out_sorry"),
        root: REPO_ROOT,
        file_overrides: { "LeanRuby/Emit/MultiTargetProofs.lean" => tampered_proofs },
        run_runtime: false
      )
      assert_equal "rejected", rep2["status"], rep2.inspect
      assert_equal "rejected", rep2.dig("lean_audit", "status")
      assert_includes rep2.dig("lean_audit", "forbidden_tokens"), "LeanRuby/Emit/MultiTargetProofs.lean:sorry"
    end
  end

  def test_cli_exit_codes_zero_and_two_and_zero_user_paths
    out_empty, _err_empty, st_empty = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, st_empty.exitstatus, out_empty

    out_flag, _err_flag, st_flag = Open3.capture3(RbConfig.ruby, TOOL, "--bad-flag")
    assert_equal 2, st_flag.exitstatus, out_flag

    out_extra, _err_extra, st_extra = Open3.capture3(RbConfig.ruby, TOOL, "a", "b")
    assert_equal 2, st_extra.exitstatus, out_extra

    Dir.mktmpdir("w225_cli_") do |dir|
      out, err, st = Open3.capture3(RbConfig.ruby, TOOL, dir)
      assert_equal 0, st.exitstatus, "stdout=#{out}\nstderr=#{err}"
      assert_equal [], MODULE.scan_pii_leaks(out), "PII/path leak in CLI stdout"
      summary = JSON.parse(out)
      assert_equal "verified", summary["status"]
      assert_equal "W225", summary["work_id"]
      assert_equal true, summary["user_paths_redacted"]
      assert_equal false, summary["normative_approved"]
      assert_equal "unknown", summary["full_arbitrary_polyglot_equivalence"]
      assert_equal "unknown", summary["java_kotlin_int64_overflow_vs_arbitrary_precision"]
      assert_equal "unknown", summary["whole_program_unconditional_decision"]
      assert_equal 0, summary["total_partial_count"]
      assert_equal 6, summary["verified_theorems"]
      assert_equal 6, summary["expected_theorems"]
      assert_equal 4, summary["programs_count"]
      assert_equal MODULE::TEST_VECTORS.size, summary["cases_agreed"]
      assert_equal MODULE::TEST_VECTORS.size, summary["cases_total"]
    end
  end
end
