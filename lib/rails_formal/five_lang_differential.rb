# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "multi_target_emitter"

module RailsFormal
  # W241: Total (0 `partial`) Lean 4 -> Safe Rust 1.96.1 emitter auditor
  # and 5-way live differential verifier across CRuby 3.4.13, CPython 3.12,
  # OpenJDK 21, Kotlin 2.2.21, and Rust 1.96.1.
  module FiveLangDifferential
    module_function

    WORK_ID = "W241"
    ALLOWED_AXIOMS = MultiTargetEmitter::ALLOWED_AXIOMS
    FORBIDDEN_TOKENS_PATTERN = MultiTargetEmitter::FORBIDDEN_TOKENS_PATTERN
    PROGRAMS = MultiTargetEmitter::PROGRAMS
    TEST_VECTORS = MultiTargetEmitter::TEST_VECTORS

    LEAN_FILES = %w[
      LeanRuby/Emit/RustTarget.lean
      LeanRuby/Emit/RustTargetProofs.lean
    ].freeze

    EXPECTED_THEOREMS = %w[
      LeanRuby.Emit.RustTarget.emitRustExpr_arith_and_cmp_exact
      LeanRuby.Emit.RustTarget.emitRustExpr_branch_and_let_exact
      LeanRuby.Emit.RustTarget.emitRustExpr_div_mod_abs_exact
      LeanRuby.Emit.RustTarget.emitRustModule_emits_fn_signatures_no_unsafe
      LeanRuby.Emit.RustTarget.emitFiveTargets_cross_language_agreement_core_arith
      LeanRuby.Emit.RustTarget.emitRustModule_rejects_empty_or_bad_ident
    ].freeze

    HONEST_BOUNDARIES = {
      "full_arbitrary_polyglot_equivalence" => "unknown",
      "fixed_width_int64_overflow_vs_arbitrary_precision" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    def repo_root
      File.expand_path("../..", __dir__)
    end

    def scan_pii_leaks(text)
      MultiTargetEmitter.scan_pii_leaks(text)
    end

    def locate_python
      if ENV["PYTHON3"] && !ENV["PYTHON3"].empty?
        bin = ENV["PYTHON3"]
        if (!bin.include?("/") && !bin.include?("\\")) || File.file?(bin)
          begin
            out, err, status = Open3.capture3(bin, "-I", "-B", "--version")
            combined = "#{out}#{err}".strip
            return { "bin" => bin, "version" => combined } if status.exitstatus == 0 && combined.include?("Python 3.")
          rescue Errno::ENOENT
            # fall through to MultiTargetEmitter.locate_python
          end
        end
      end
      MultiTargetEmitter.locate_python
    end

    def locate_rust
      candidates = []
      candidates << ENV["RUSTC_BIN"] if ENV["RUSTC_BIN"] && !ENV["RUSTC_BIN"].empty?
      candidates << "rustc"
      begin
        home = Dir.home
        if home && !home.empty?
          candidates << File.join(home, ".cargo", "bin", "rustc.exe")
          candidates << File.join(home, ".cargo", "bin", "rustc")
        end
      rescue ArgumentError
        # Dir.home may not be set in minimal environments
      end

      candidates.uniq.each do |bin|
        next if (bin.include?("/") || bin.include?("\\")) && !File.file?(bin)

        out, err, status = Open3.capture3(bin, "--version")
        combined = "#{out}#{err}".lines.first.to_s.strip
        if status.exitstatus == 0 && combined.start_with?("rustc ")
          return { "bin" => bin, "version" => combined }
        end
      rescue Errno::ENOENT
        next
      end
      nil
    end

    def audit_static_lean_files(root: repo_root, file_overrides: {})
      files = {}
      forbidden = []
      non_ascii = []
      partial_count = 0

      LEAN_FILES.each do |rel|
        abs = file_overrides.fetch(rel, File.join(root, rel))
        unless File.file?(abs)
          forbidden << "#{rel}:missing_file"
          files[rel] = {
            "exists" => false,
            "ascii_only" => false,
            "partial_count" => 0,
            "forbidden_tokens" => ["missing_file"]
          }
          next
        end
        raw = File.read(abs, encoding: "UTF-8")
        ascii_ok = raw.ascii_only?
        non_ascii << rel unless ascii_ok
        cleaned = MultiTargetEmitter.strip_lean_comments_and_strings(raw)
        partials = cleaned.scan(/\bpartial\b/).length
        partial_count += partials
        tokens = cleaned.scan(FORBIDDEN_TOKENS_PATTERN).flatten.uniq
        tokens.each { |tok| forbidden << "#{rel}:#{tok}" }

        files[rel] = {
          "exists" => true,
          "ascii_only" => ascii_ok,
          "sha256" => Digest::SHA256.hexdigest(raw),
          "partial_count" => partials,
          "forbidden_tokens" => tokens
        }
      end

      passed = forbidden.empty? && non_ascii.empty? && partial_count == 0
      {
        "status" => passed ? "passed" : "failed",
        "files_checked" => LEAN_FILES.size,
        "total_partial_count" => partial_count,
        "non_ascii_files" => non_ascii,
        "forbidden_tokens" => forbidden,
        "files" => files
      }
    end

    def audit_lean_axioms(output_dir, root: repo_root, file_overrides: {})
      static = audit_static_lean_files(root: root, file_overrides: file_overrides)
      FileUtils.mkdir_p(output_dir)

      lines = ["import LeanRuby.Emit.RustTargetProofs", ""]
      EXPECTED_THEOREMS.each { |thm| lines << "#print axioms #{thm}" }
      audit_file = File.join(output_dir, "w241_axioms_audit.lean")
      File.binwrite(audit_file, lines.join("\n") + "\n")

      stdout, stderr, status = Open3.capture3("lake", "env", "lean", audit_file, chdir: root)
      parsed = MultiTargetEmitter.parse_axiom_output("#{stdout}\n#{stderr}")

      theorems = {}
      missing = []
      nonstandard = []
      EXPECTED_THEOREMS.each do |thm|
        if parsed.key?(thm)
          axioms = parsed[thm]
          bad = axioms - ALLOWED_AXIOMS
          nonstandard << "#{thm}:#{bad.join(',')}" unless bad.empty?
          theorems[thm] = { "axioms" => axioms, "standard_only" => bad.empty? }
        else
          missing << thm
          theorems[thm] = { "axioms" => nil, "standard_only" => false }
        end
      end

      proved = status.exitstatus == 0 &&
               static["status"] == "passed" &&
               missing.empty? &&
               nonstandard.empty? &&
               theorems.size == EXPECTED_THEOREMS.size

      {
        "status" => proved ? "proved" : "rejected",
        "exit_status" => status.exitstatus,
        "total_partial_count" => static["total_partial_count"],
        "expected_theorems" => EXPECTED_THEOREMS.size,
        "verified_theorems" => theorems.values.count { |r| r["standard_only"] },
        "forbidden_tokens" => static["forbidden_tokens"],
        "non_ascii_files" => static["non_ascii_files"],
        "missing_theorems" => missing,
        "nonstandard_axioms" => nonstandard,
        "static_files" => static["files"],
        "theorems" => theorems
      }
    end

    def lean_five_lang_emit_driver_source
      <<~'LEAN'
        import LeanRuby.Emit.Program
        import LeanRuby.Emit.RustTarget

        open LeanRuby.CoreToRuby
        open LeanRuby.Emit
        open LeanRuby.Emit.MultiTarget
        open LeanRuby.Emit.RustTarget

        private def mkBoolIf (cond tBranch fBranch : RExpr) : RExpr :=
          RExpr.caseIn cond
            [{ ctorName := "Bool.true", binders := [], body := tBranch },
             { ctorName := "Bool.false", binders := [], body := fBranch }]
            none

        private def mkBoolIfRev (cond tBranch fBranch : RExpr) : RExpr :=
          RExpr.caseIn cond
            [{ ctorName := "Bool.false", binders := [], body := fBranch },
             { ctorName := "Bool.true", binders := [], body := tBranch }]
            none

        private def feeCalcProg : RProgram :=
          { adts := [],
            decls := [
              { name := "base_fee",
                params := [{ name := "amount", ty := .int }, { name := "rate_bps", ty := .int }],
                retTy := .int,
                body := .prim .natDiv [.prim .mul [.var "amount", .var "rate_bps"], RExpr.litInt 10000] },
              { name := "fee_calc",
                params := [
                  { name := "amount", ty := .int },
                  { name := "rate_bps", ty := .int },
                  { name := "min_fee", ty := .int }
                ],
                retTy := .int,
                body :=
                  RExpr.localAssign "raw" (RExpr.send "base_fee" [.var "amount", .var "rate_bps"])
                    (RExpr.localAssign "rem" (.prim .natMod [.prim .mul [.var "amount", .var "rate_bps"], RExpr.litInt 10000])
                      (RExpr.localAssign "rounded"
                        (mkBoolIf (.prim .boolNot [.prim .le [.var "rem", RExpr.litInt 0]])
                          (.prim .add [.var "raw", RExpr.litInt 1])
                          (.var "raw"))
                        (mkBoolIf (.prim .lt [.var "rounded", .var "min_fee"])
                          (.var "min_fee")
                          (.var "rounded")))) }
            ] }

        private def clampNonnegProg : RProgram :=
          { adts := [],
            decls := [
              { name := "clamp_nonneg",
                params := [
                  { name := "x", ty := .int },
                  { name := "deduct", ty := .int },
                  { name := "cap", ty := .int }
                ],
                retTy := .int,
                body :=
                  RExpr.localAssign "pos" (.prim .maxZero [.var "x"])
                    (RExpr.localAssign "net" (.prim .maxZeroSub [.var "pos", .var "deduct"])
                      (mkBoolIfRev (.prim .le [.var "net", .var "cap"])
                        (.var "net")
                        (.var "cap"))) }
            ] }

        private def branchPolicyProg : RProgram :=
          { adts := [],
            decls := [
              { name := "is_eligible",
                params := [
                  { name := "score", ty := .int },
                  { name := "is_vip", ty := .bool },
                  { name := "is_blocked", ty := .bool }
                ],
                retTy := .bool,
                body :=
                  .prim .boolAnd [
                    .prim .boolNot [.var "is_blocked"],
                    .prim .boolOr [
                      .var "is_vip",
                      .prim .boolAnd [
                        .prim .boolNot [.prim .lt [.var "score", RExpr.litInt 700]],
                        .prim .boolNot [.prim .eq [.var "score", RExpr.litInt 999]]
                      ]
                    ]
                  ] },
              { name := "branch_policy",
                params := [
                  { name := "score", ty := .int },
                  { name := "is_vip", ty := .bool },
                  { name := "is_blocked", ty := .bool }
                ],
                retTy := .int,
                body :=
                  mkBoolIf (RExpr.send "is_eligible" [.var "score", .var "is_vip", .var "is_blocked"])
                    (mkBoolIf
                      (.prim .boolAnd [.var "is_vip", .prim .boolNot [.prim .le [.var "score", RExpr.litInt 800]]])
                      (RExpr.litInt 3)
                      (RExpr.litInt 2))
                    (mkBoolIf (.var "is_blocked") (RExpr.litInt 0) (RExpr.litInt 1)) }
            ] }

        private def absModPipelineProg : RProgram :=
          { adts := [],
            decls := [
              { name := "abs_mod_pipeline",
                params := [{ name := "a", ty := .int }, { name := "b", ty := .int }],
                retTy := .int,
                body :=
                  RExpr.localAssign "q" (.prim .intEdiv [.var "a", .var "b"])
                    (RExpr.localAssign "r" (.prim .intEmod [.var "a", .var "b"])
                      (RExpr.localAssign "mag" (.prim .intAbs [.var "a"])
                        (.prim .add [
                          .prim .add [
                            .prim .mul [.var "q", RExpr.litInt 100],
                            .prim .mul [.var "r", RExpr.litInt 10]
                          ],
                          .prim .sub [.var "mag", .prim .neg [.var "b"]]
                        ]))) }
            ] }

        private def writeTarget (path : System.FilePath) (res : Except String String) : IO Unit := do
          match res with
          | .ok code => IO.FS.writeFile path code
          | .error msg => throw (IO.userError s!"emit failed: {msg}")

        private def emitAllFiveFor (baseDir : System.FilePath) (prog : RProgram)
            (className modName : String) : IO Unit := do
          let rbOpts : EmitOptions := {
            moduleName := some className,
            preserveModuleName := true,
            requireRuntime := false,
            inlineRuntime := true,
            enforceInputTypes := true
          }
          writeTarget (baseDir / "ruby" / s!"{modName}.rb") (LeanRuby.Emit.printProgram? prog rbOpts)
          match emitFiveTargets prog className modName with
          | .error msg => throw (IO.userError s!"five-target emit failed: {msg}")
          | .ok bundle =>
            IO.FS.writeFile (baseDir / "python" / s!"{modName}.py") bundle.python
            IO.FS.writeFile (baseDir / "java" / s!"{className}.java") bundle.java
            IO.FS.writeFile (baseDir / "kotlin" / s!"{className}.kt") bundle.kotlin
            IO.FS.writeFile (baseDir / "rust" / s!"{modName}.rs") bundle.rust

        def main (args : List String) : IO Unit := do
          match args with
          | [outDir] =>
            let base := System.FilePath.mk outDir
            IO.FS.createDirAll (base / "ruby")
            IO.FS.createDirAll (base / "python")
            IO.FS.createDirAll (base / "java")
            IO.FS.createDirAll (base / "kotlin")
            IO.FS.createDirAll (base / "rust")
            emitAllFiveFor base feeCalcProg "FeeCalc" "fee_calc"
            emitAllFiveFor base clampNonnegProg "ClampNonneg" "clamp_nonneg"
            emitAllFiveFor base branchPolicyProg "BranchPolicy" "branch_policy"
            emitAllFiveFor base absModPipelineProg "AbsModPipeline" "abs_mod_pipeline"
            let emptyRejected :=
              match emitRustModule? { adts := [], decls := [] } "empty_mod",
                    emitFiveTargets { adts := [], decls := [] } "EmptyMod" "empty_mod" with
              | .error _, .error _ => true
              | _, _ => false
            let badNameRejected :=
              match emitRustModule? feeCalcProg "1bad",
                    emitRustModule? feeCalcProg "bad-name",
                    emitRustModule? feeCalcProg "fn",
                    emitRustModule? feeCalcProg "unsafe" with
              | .error _, .error _, .error _, .error _ => true
              | _, _, _, _ => false
            IO.println s!"\{\"emitted_programs\":4,\"emitted_files\":20,\"empty_rejected\":{emptyRejected},\"bad_name_rejected\":{badNameRejected}}"
          | _ =>
            throw (IO.userError "usage: emit_five_driver <out_dir>")
      LEAN
    end

    def run_lean_five_emission(emitted_dir, root: repo_root)
      FileUtils.mkdir_p(emitted_dir)
      driver_path = File.join(emitted_dir, "emit_five_driver.lean")
      File.binwrite(driver_path, lean_five_lang_emit_driver_source)
      stdout, _stderr, status = Open3.capture3("lake", "env", "lean", "--run", driver_path, emitted_dir, chdir: root)
      return { "status" => "failed", "exit_status" => status.exitstatus, "error" => "lean_emit_failed" } unless status.exitstatus == 0

      parsed = JSON.parse(stdout.lines.last.to_s.strip)
      digests = {}
      rust_unsafe_free = true

      PROGRAMS.each do |prog|
        rel_files = {
          "ruby" => "ruby/#{prog['py_module']}.rb",
          "python" => "python/#{prog['py_module']}.py",
          "java" => "java/#{prog['class_name']}.java",
          "kotlin" => "kotlin/#{prog['class_name']}.kt",
          "rust" => "rust/#{prog['py_module']}.rs"
        }
        digests[prog["id"]] = {}
        rel_files.each do |lang, rel|
          full = File.join(emitted_dir, rel)
          return { "status" => "failed", "error" => "missing_emitted_#{rel}" } unless File.file?(full)

          raw = File.binread(full)
          if lang == "rust" && raw.include?("unsafe")
            rust_unsafe_free = false
          end
          digests[prog["id"]][lang] = {
            "file" => rel,
            "sha256" => Digest::SHA256.hexdigest(raw)
          }
        end
      end

      ok = parsed["emitted_files"] == 20 &&
           parsed["empty_rejected"] == true &&
           parsed["bad_name_rejected"] == true &&
           rust_unsafe_free
      {
        "status" => ok ? "passed" : "failed",
        "emitted_programs" => parsed["emitted_programs"],
        "emitted_files" => parsed["emitted_files"],
        "empty_rejected" => parsed["empty_rejected"],
        "bad_name_rejected" => parsed["bad_name_rejected"],
        "rust_unsafe_free" => rust_unsafe_free,
        "digests" => digests
      }
    rescue JSON::ParserError
      { "status" => "failed", "exit_status" => status&.exitstatus, "error" => "lean_emit_invalid_json" }
    end

    def format_rust_arg(val, ty)
      return (val ? "true" : "false") if ty == "bool"

      "#{val}_i64"
    end

    def run_rust_harness(emitted_dir, rust_info)
      rs_dir = File.join(emitted_dir, "rust")
      lines = [
        "#![forbid(unsafe_code)]",
        ""
      ]
      PROGRAMS.each do |prog|
        lines << "mod #{prog['py_module']};"
      end
      lines << ""
      lines << "fn main() {"
      lines << "    let mut sb = String::from(\"{\");"
      TEST_VECTORS.each_with_index do |tc, idx|
        args_s = tc["args"].zip(tc["arg_types"]).map { |a, t| format_rust_arg(a, t) }.join(", ")
        sep = idx == 0 ? "" : ","
        call_expr = "#{tc['py']}::#{tc['method']}(#{args_s})"
        lines << "    sb.push_str(&format!(\"#{sep}\\\"#{tc['id']}\\\":\{\}\", #{call_expr}));"
      end
      lines << "    sb.push('}');"
      lines << "    println!(\"{}\", sb);"
      lines << "}"

      driver = File.join(rs_dir, "diff_driver.rs")
      exe_path = File.join(rs_dir, "diff_driver#{RbConfig::CONFIG['EXEEXT']}")
      File.binwrite(driver, lines.join("\n") + "\n")

      _c_out, _c_err, c_st = Open3.capture3(
        rust_info.fetch("bin"),
        "-O",
        "-D", "warnings",
        "--edition", "2021",
        "-o", exe_path,
        driver
      )
      return { "status" => "failed", "stage" => "rustc", "exit_status" => c_st.exitstatus } unless c_st.exitstatus == 0

      r_out, _r_err, r_st = Open3.capture3(exe_path)
      return { "status" => "failed", "stage" => "rust_exec", "exit_status" => r_st.exitstatus } unless r_st.exitstatus == 0

      { "status" => "passed", "forbid_unsafe_code" => true, "results" => JSON.parse(r_out.strip) }
    rescue JSON::ParserError
      { "status" => "failed", "stage" => "parse" }
    end

    def run_five_way_differential(output_dir, root: repo_root)
      python_info = locate_python
      java_info = MultiTargetEmitter.locate_java
      kotlin_info = MultiTargetEmitter.locate_kotlin(root: root)
      rust_info = locate_rust

      runtimes = {
        "ruby" => RUBY_DESCRIPTION,
        "python" => python_info ? python_info["version"] : "missing",
        "javac" => java_info ? java_info["javac_version"] : "missing",
        "java" => java_info ? java_info["java_version"] : "missing",
        "kotlin" => kotlin_info ? kotlin_info["version"] : "missing",
        "rust" => rust_info ? rust_info["version"] : "missing"
      }

      unless python_info && java_info && kotlin_info && rust_info
        return {
          "status" => "blocked",
          "runtimes" => runtimes,
          "error" => "missing_runtime_toolchain"
        }
      end

      emitted_dir = File.join(output_dir, "emitted")
      emission = run_lean_five_emission(emitted_dir, root: root)
      unless emission["status"] == "passed"
        return {
          "status" => "failed",
          "runtimes" => runtimes,
          "emission" => emission
        }
      end

      rb = MultiTargetEmitter.run_ruby_harness(emitted_dir)
      py = MultiTargetEmitter.run_python_harness(emitted_dir, python_info)
      jv = MultiTargetEmitter.run_java_harness(emitted_dir)
      kt = MultiTargetEmitter.run_kotlin_harness(emitted_dir, kotlin_info)
      rs = run_rust_harness(emitted_dir, rust_info)

      executions = {
        "ruby" => rb["status"],
        "python" => py["status"],
        "java" => jv["status"],
        "kotlin" => kt["status"],
        "rust" => rs["status"]
      }

      all_ran = [rb, py, jv, kt, rs].all? { |r| r["status"] == "passed" }
      mismatches = []
      cases_summary = []

      if all_ran
        TEST_VECTORS.each do |tc|
          cid = tc["id"]
          v_exp = tc["expected"]
          v_rb = rb["results"][cid]
          v_py = py["results"][cid]
          v_jv = jv["results"][cid]
          v_kt = kt["results"][cid]
          v_rs = rs["results"][cid]
          agreed = (v_rb == v_exp && v_py == v_exp && v_jv == v_exp && v_kt == v_exp && v_rs == v_exp)
          unless agreed
            mismatches << {
              "id" => cid,
              "expected" => v_exp,
              "ruby" => v_rb,
              "python" => v_py,
              "java" => v_jv,
              "kotlin" => v_kt,
              "rust" => v_rs
            }
          end
          cases_summary << {
            "id" => cid,
            "program" => tc["program"],
            "method" => tc["method"],
            "expected" => v_exp,
            "ruby" => v_rb,
            "python" => v_py,
            "java" => v_jv,
            "kotlin" => v_kt,
            "rust" => v_rs,
            "five_way_exact_match" => agreed
          }
        end
      end

      passed = all_ran && mismatches.empty? && cases_summary.size == TEST_VECTORS.size
      {
        "status" => passed ? "verified" : "failed",
        "runtimes" => runtimes,
        "emission" => emission,
        "executions" => executions,
        "rust_forbid_unsafe_code" => rs["forbid_unsafe_code"] == true,
        "programs_count" => PROGRAMS.size,
        "cases_total" => TEST_VECTORS.size,
        "cases_agreed" => cases_summary.count { |c| c["five_way_exact_match"] },
        "mismatches" => mismatches,
        "cases" => cases_summary
      }
    end

    def run_audit(output_dir, root: repo_root, file_overrides: {}, run_runtime: true)
      FileUtils.mkdir_p(output_dir)
      lean_audit = audit_lean_axioms(output_dir, root: root, file_overrides: file_overrides)
      differential = run_runtime ? run_five_way_differential(output_dir, root: root) : { "status" => "skipped" }

      runtime_ok = !run_runtime || differential["status"] == "verified"
      all_ok = lean_audit["status"] == "proved" && runtime_ok

      report = {
        "schema_version" => 1,
        "work_id" => WORK_ID,
        "status" => all_ok ? "verified" : "rejected",
        "total_partial_count" => lean_audit["total_partial_count"],
        "expected_theorems" => lean_audit["expected_theorems"],
        "verified_theorems" => lean_audit["verified_theorems"],
        "user_paths_redacted" => true,
        "normative_approved" => false,
        "full_arbitrary_polyglot_equivalence" => "unknown",
        "fixed_width_int64_overflow_vs_arbitrary_precision" => "unknown",
        "whole_program_unconditional_decision" => "unknown",
        "lean_audit" => lean_audit,
        "five_way_differential" => differential,
        "honest_boundaries" => HONEST_BOUNDARIES.dup
      }

      serialized = JSON.pretty_generate(report)
      leaks = scan_pii_leaks(serialized)
      unless leaks.empty?
        report["status"] = "rejected"
        report["pii_leak_detected"] = leaks
        serialized = JSON.pretty_generate(report)
      end

      File.binwrite(File.join(output_dir, "five_lang_differential.json"), serialized)
      report
    end

    def cli(argv)
      return 2 unless argv.length == 1
      return 2 if argv[0].nil? || argv[0].strip.empty? || argv[0].start_with?("-")

      output_dir = argv[0]
      report = run_audit(output_dir)
      puts JSON.generate({
        "work_id" => report["work_id"],
        "status" => report["status"],
        "user_paths_redacted" => report["user_paths_redacted"],
        "normative_approved" => report["normative_approved"],
        "full_arbitrary_polyglot_equivalence" => report["full_arbitrary_polyglot_equivalence"],
        "fixed_width_int64_overflow_vs_arbitrary_precision" => report["fixed_width_int64_overflow_vs_arbitrary_precision"],
        "whole_program_unconditional_decision" => report["whole_program_unconditional_decision"],
        "total_partial_count" => report["total_partial_count"],
        "verified_theorems" => report["verified_theorems"],
        "expected_theorems" => report["expected_theorems"],
        "programs_count" => report.dig("five_way_differential", "programs_count"),
        "cases_agreed" => report.dig("five_way_differential", "cases_agreed"),
        "cases_total" => report.dig("five_way_differential", "cases_total"),
        "runtimes" => report.dig("five_way_differential", "runtimes")
      })
      report["status"] == "verified" ? 0 : 1
    end
  end
end
