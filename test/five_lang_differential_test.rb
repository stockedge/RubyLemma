# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/five_lang_differential"

class FiveLangDifferentialTest < Minitest::Test
  MODULE = RailsFormal::FiveLangDifferential
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/five_lang_differential.rb", __dir__)

  def test_zero_partial_six_theorems_and_five_way_live_differential_agreement
    Dir.mktmpdir("w241_full_") do |dir|
      report = MODULE.run_audit(dir, root: REPO_ROOT, run_runtime: true)

      assert_equal "verified", report["status"], report.inspect
      assert_equal "W241", report["work_id"]
      assert_equal 0, report["total_partial_count"]
      assert_equal 6, report["expected_theorems"]
      assert_equal 6, report["verified_theorems"]
      assert_equal true, report["user_paths_redacted"]
      assert_equal false, report["normative_approved"]
      assert_equal "unknown", report["full_arbitrary_polyglot_equivalence"]
      assert_equal "unknown", report["fixed_width_int64_overflow_vs_arbitrary_precision"]
      assert_equal "unknown", report["whole_program_unconditional_decision"]
      assert_equal "unknown", report.dig("honest_boundaries", "full_arbitrary_polyglot_equivalence")
      assert_equal "unknown", report.dig("honest_boundaries", "fixed_width_int64_overflow_vs_arbitrary_precision")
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

      diff = report.fetch("five_way_differential")
      assert_equal "verified", diff["status"], diff.inspect
      assert_equal 4, diff["programs_count"]
      assert_equal 28, diff["cases_total"]
      assert_equal 28, diff["cases_agreed"]
      assert_equal [], diff["mismatches"]
      assert_equal true, diff["rust_forbid_unsafe_code"]
      assert_equal "passed", diff.dig("emission", "status")
      assert_equal 20, diff.dig("emission", "emitted_files")
      assert_equal true, diff.dig("emission", "empty_rejected")
      assert_equal true, diff.dig("emission", "bad_name_rejected")
      assert_equal true, diff.dig("emission", "rust_unsafe_free")

      %w[ruby python java kotlin rust].each do |lang|
        assert_equal "passed", diff.dig("executions", lang), "runtime #{lang} failed: #{diff.inspect}"
      end
      assert_includes diff.dig("runtimes", "ruby"), "3.4.13"
      assert_includes diff.dig("runtimes", "python"), "Python 3."
      assert_includes diff.dig("runtimes", "javac"), "21"
      assert_includes diff.dig("runtimes", "kotlin"), "2.2.21"
      assert_includes diff.dig("runtimes", "rust"), "rustc 1.96.1"

      # Verify JSON report on disk has zero PII / zero user-home paths
      json_path = File.join(dir, "five_lang_differential.json")
      assert File.file?(json_path)
      raw = File.binread(json_path)
      assert_equal [], MODULE.scan_pii_leaks(raw), "PII/path leak detected in report JSON"
      refute_match(%r{[A-Za-z]:[/\\]Users[/\\]}, raw)
      refute_match(%r{/(?:home|Users)/}, raw)
    end
  end

  def test_tamper_partial_and_sorry_are_rejected
    Dir.mktmpdir("w241_tamper_") do |dir|
      # 1. Inject `partial` into RustTarget.lean
      tampered_rt = File.join(dir, "RustTarget.lean")
      rt_src = File.read(File.join(REPO_ROOT, "LeanRuby/Emit/RustTarget.lean"), encoding: "UTF-8")
      File.write(tampered_rt, "#{rt_src}\npartial def badLoop (n : Nat) : Nat := badLoop n\n", encoding: "UTF-8")

      rep1 = MODULE.run_audit(
        File.join(dir, "out_partial"),
        root: REPO_ROOT,
        file_overrides: { "LeanRuby/Emit/RustTarget.lean" => tampered_rt },
        run_runtime: false
      )
      assert_equal "rejected", rep1["status"], rep1.inspect
      assert_equal "rejected", rep1.dig("lean_audit", "status")
      assert_equal 1, rep1["total_partial_count"]
      assert_equal 1, rep1.dig("lean_audit", "total_partial_count")
      assert_includes rep1.dig("lean_audit", "forbidden_tokens"), "LeanRuby/Emit/RustTarget.lean:partial"

      # 2. Inject `sorry` into RustTargetProofs.lean
      tampered_proofs = File.join(dir, "RustTargetProofs.lean")
      proofs_src = File.read(File.join(REPO_ROOT, "LeanRuby/Emit/RustTargetProofs.lean"), encoding: "UTF-8")
      File.write(tampered_proofs, "#{proofs_src}\ntheorem bad_sorry : False := by sorry\n", encoding: "UTF-8")

      rep2 = MODULE.run_audit(
        File.join(dir, "out_sorry"),
        root: REPO_ROOT,
        file_overrides: { "LeanRuby/Emit/RustTargetProofs.lean" => tampered_proofs },
        run_runtime: false
      )
      assert_equal "rejected", rep2["status"], rep2.inspect
      assert_equal "rejected", rep2.dig("lean_audit", "status")
      assert_includes rep2.dig("lean_audit", "forbidden_tokens"), "LeanRuby/Emit/RustTargetProofs.lean:sorry"
    end
  end

  EXPECTED_RUST_RESERVED_WORDS = %w[
    as async await break const continue crate dyn else enum extern false fn for
    if impl in let loop match mod move mut pub ref return self Self static struct
    super trait true type unsafe use where while abstract become box do final
    macro override priv try typeof unsized virtual yield
    i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize f32 f64 bool char str
    String
  ].freeze

  def test_rust_reserved_keywords_are_comprehensively_rejected_with_negatives
    script = <<~LEAN
      import LeanRuby.Emit.RustTarget
      open LeanRuby.CoreToRuby
      open LeanRuby.Emit.RustTarget

      private def progWith (fnName paramName : String) : RProgram :=
        { adts := [],
          decls := [{ name := fnName,
                      params := [{ name := paramName, ty := .int }],
                      retTy := .int,
                      body := .var paramName }] }

      private def moduleRejected (k : String) : Bool :=
        match emitRustModule? (progWith "ok_fn" "ok_arg") k with
        | .error _ => true
        | .ok _ => false

      private def functionRejected (k : String) : Bool :=
        match emitRustModule? (progWith k "ok_arg") "valid_mod" with
        | .error _ => true
        | .ok _ => false

      private def paramRejected (k : String) : Bool :=
        match emitRustModule? (progWith "ok_fn" k) "valid_mod" with
        | .error _ => true
        | .ok _ => false

      private def fiveTargetRejected (k : String) : Bool :=
        match emitFiveTargets (progWith "ok_fn" "ok_arg") "FeeCalc" k with
        | .error _ => true
        | .ok _ => false

      def main : IO Unit := do
        let keywords : List String := [#{EXPECTED_RUST_RESERVED_WORDS.map(&:inspect).join(", ")}]
        let legacyKeywordListExact :=
          LeanRuby.Emit.RustTarget.rustReservedKeywords == keywords
        let qualifiedApiPresent :=
          LeanRuby.Emit.RustTarget.isValidRustName "fee_calc" &&
          LeanRuby.Emit.RustTarget.rustReservedKeywords.contains "unsafe" &&
          LeanRuby.Emit.RustTarget.rustReservedKeywords.contains "extern"
        let rejectedAsName := keywords.all (fun k => !(isValidRustName k))
        let rejectedAsModule := keywords.all moduleRejected
        let rejectedAsFunction := keywords.all functionRejected
        let rejectedAsParam := keywords.all paramRejected
        let rejectedByFiveTargets := keywords.all fiveTargetRejected
        let exactError (k : String) : Bool :=
          match emitRustModule? (progWith "ok_fn" "ok_arg") k with
          | .error msg => msg == s!"invalid rust module name `{k}`"
          | .ok _ => false
        let exactUnsafeError := exactError "unsafe"
        let exactExternError := exactError "extern"
        let safeNames : List String :=
          ["fee_calc", "amount", "unsafe_ok", "extern_ok", "x", "Self_ok",
           "gen", "union", "macro_rules"]
        let safeAccepted :=
          safeNames.all (fun n => isValidRustName n) &&
          (match emitRustModule? (progWith "fee_calc" "amount") "fee_calc" with
           | .ok _ => true
           | .error _ => false)
        let invalidNames : List String := ["", "1bad", "bad-name", "A:B", "a b", "a.b"]
        let invalidRejected := invalidNames.all (fun n =>
          !(isValidRustName n) &&
          (match emitRustModule? (progWith "ok_fn" "ok_arg") n with
           | .error _ => true
           | .ok _ => false))
        let ok := legacyKeywordListExact && qualifiedApiPresent &&
          rejectedAsName && rejectedAsModule && rejectedAsFunction &&
          rejectedAsParam && rejectedByFiveTargets && exactUnsafeError &&
          exactExternError && safeAccepted && invalidRejected
        IO.println s!"keywords={keywords.length} legacyKeywordListExact={legacyKeywordListExact} qualifiedApiPresent={qualifiedApiPresent} rejectedAsName={rejectedAsName} rejectedAsModule={rejectedAsModule} rejectedAsFunction={rejectedAsFunction} rejectedAsParam={rejectedAsParam} rejectedByFiveTargets={rejectedByFiveTargets} exactUnsafeError={exactUnsafeError} exactExternError={exactExternError} safeAccepted={safeAccepted} invalidRejected={invalidRejected}"
        if ok then
          IO.println "W241_KEYWORDS_OK"
        else
          throw (IO.userError "reserved keyword validation regression")
    LEAN

    Dir.mktmpdir("w241_keywords_") do |dir|
      script_path = File.join(dir, "rust_keyword_check.lean")
      File.binwrite(script_path, script)
      out, err, status = Open3.capture3("lake", "env", "lean", "--run", script_path, chdir: REPO_ROOT)
      assert_equal 0, status.exitstatus, "stdout=#{out}\nstderr=#{err}"
      expected_summary = "keywords=#{EXPECTED_RUST_RESERVED_WORDS.length} " +
                         "legacyKeywordListExact=true qualifiedApiPresent=true " +
                         "rejectedAsName=true rejectedAsModule=true rejectedAsFunction=true " +
                         "rejectedAsParam=true rejectedByFiveTargets=true " +
                         "exactUnsafeError=true exactExternError=true " +
                         "safeAccepted=true invalidRejected=true"
      assert_includes out, expected_summary
      assert_includes out, "W241_KEYWORDS_OK"
    end
  end

  def test_cli_exit_codes_zero_and_two_and_zero_user_paths
    out_empty, _err_empty, st_empty = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, st_empty.exitstatus, out_empty

    out_flag, _err_flag, st_flag = Open3.capture3(RbConfig.ruby, TOOL, "--bad-flag")
    assert_equal 2, st_flag.exitstatus, out_flag

    out_extra, _err_extra, st_extra = Open3.capture3(RbConfig.ruby, TOOL, "a", "b")
    assert_equal 2, st_extra.exitstatus, out_extra

    Dir.mktmpdir("w241_cli_") do |dir|
      out, err, st = Open3.capture3(RbConfig.ruby, TOOL, dir)
      assert_equal 0, st.exitstatus, "stdout=#{out}\nstderr=#{err}"
      assert_equal [], MODULE.scan_pii_leaks(out), "PII/path leak in CLI stdout"
      summary = JSON.parse(out)
      assert_equal "verified", summary["status"]
      assert_equal "W241", summary["work_id"]
      assert_equal true, summary["user_paths_redacted"]
      assert_equal false, summary["normative_approved"]
      assert_equal "unknown", summary["full_arbitrary_polyglot_equivalence"]
      assert_equal "unknown", summary["fixed_width_int64_overflow_vs_arbitrary_precision"]
      assert_equal "unknown", summary["whole_program_unconditional_decision"]
      assert_equal 0, summary["total_partial_count"]
      assert_equal 6, summary["verified_theorems"]
      assert_equal 6, summary["expected_theorems"]
      assert_equal 4, summary["programs_count"]
      assert_equal 28, summary["cases_agreed"]
      assert_equal 28, summary["cases_total"]
      assert_includes summary.dig("runtimes", "rust"), "rustc 1.96.1"
    end
  end
end
