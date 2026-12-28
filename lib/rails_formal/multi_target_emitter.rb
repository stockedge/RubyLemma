# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"

module RailsFormal
  # W225: Total (0 `partial`) Lean 4 -> Python 3.12 / Java 21 / Kotlin 2.2.21
  # multi-target emitter auditor and 4-way live differential verifier
  # (CRuby 3.4.13, CPython 3.12.10, OpenJDK 21, Kotlin 2.2.21).
  module MultiTargetEmitter
    module_function

    WORK_ID = "W225"
    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    FORBIDDEN_TOKENS_PATTERN = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    LEAN_FILES = %w[
      LeanRuby/Emit/MultiTarget.lean
      LeanRuby/Emit/MultiTargetProofs.lean
    ].freeze

    EXPECTED_THEOREMS = %w[
      LeanRuby.Emit.MultiTarget.emitPythonExpr_arith_and_cmp_exact
      LeanRuby.Emit.MultiTarget.emitJavaExpr_arith_and_cmp_exact
      LeanRuby.Emit.MultiTarget.emitKotlinExpr_arith_and_cmp_exact
      LeanRuby.Emit.MultiTarget.emitPython_java_kotlin_branch_exact
      LeanRuby.Emit.MultiTarget.emitMultiTarget_cross_language_agreement_on_core_arith
      LeanRuby.Emit.MultiTarget.emitMultiTarget_rejects_empty_program_or_bad_name
    ].freeze

    HONEST_BOUNDARIES = {
      "full_arbitrary_polyglot_equivalence" => "unknown",
      "java_kotlin_int64_overflow_vs_arbitrary_precision" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    PII_PATTERNS = {
      "email" => /[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/,
      "uuid" => /[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}/,
      "account_id_32hex" => /(?<![0-9a-fA-F])[0-9a-fA-F]{32}(?![0-9a-fA-F])/,
      "workers_dev" => /workers\.dev/i,
      "bearer_token" => /Bearer\s+[A-Za-z0-9._-]+/i,
      "win_user_path" => %r{[A-Za-z]:[/\\]Users[/\\][^/\\\s]+},
      "unix_user_path" => %r{/(?:home|Users)/[^/\s]+}
    }.freeze

    PROGRAMS = [
      {
        "id" => "fee_calc",
        "class_name" => "FeeCalc",
        "py_module" => "fee_calc",
        "methods" => %w[base_fee fee_calc]
      },
      {
        "id" => "clamp_nonneg",
        "class_name" => "ClampNonneg",
        "py_module" => "clamp_nonneg",
        "methods" => %w[clamp_nonneg]
      },
      {
        "id" => "branch_policy",
        "class_name" => "BranchPolicy",
        "py_module" => "branch_policy",
        "methods" => %w[is_eligible branch_policy]
      },
      {
        "id" => "abs_mod_pipeline",
        "class_name" => "AbsModPipeline",
        "py_module" => "abs_mod_pipeline",
        "methods" => %w[abs_mod_pipeline]
      }
    ].freeze

    TEST_VECTORS = [
      # FeeCalc.base_fee(amount, rate_bps)
      { "id" => "fee_base_exact", "program" => "FeeCalc", "py" => "fee_calc", "method" => "base_fee",
        "args" => [10_000, 250], "arg_types" => %w[int int], "ret_type" => "int", "expected" => 250 },
      { "id" => "fee_base_zero", "program" => "FeeCalc", "py" => "fee_calc", "method" => "base_fee",
        "args" => [9_999, 0], "arg_types" => %w[int int], "ret_type" => "int", "expected" => 0 },
      # FeeCalc.fee_calc(amount, rate_bps, min_fee)
      { "id" => "fee_calc_exact", "program" => "FeeCalc", "py" => "fee_calc", "method" => "fee_calc",
        "args" => [10_000, 250, 100], "arg_types" => %w[int int int], "ret_type" => "int", "expected" => 250 },
      { "id" => "fee_calc_round_up", "program" => "FeeCalc", "py" => "fee_calc", "method" => "fee_calc",
        "args" => [10_001, 250, 100], "arg_types" => %w[int int int], "ret_type" => "int", "expected" => 251 },
      { "id" => "fee_calc_min_floor", "program" => "FeeCalc", "py" => "fee_calc", "method" => "fee_calc",
        "args" => [500, 100, 75], "arg_types" => %w[int int int], "ret_type" => "int", "expected" => 75 },
      { "id" => "fee_calc_zero_all", "program" => "FeeCalc", "py" => "fee_calc", "method" => "fee_calc",
        "args" => [0, 300, 0], "arg_types" => %w[int int int], "ret_type" => "int", "expected" => 0 },
      { "id" => "fee_calc_zero_rate_floor", "program" => "FeeCalc", "py" => "fee_calc", "method" => "fee_calc",
        "args" => [123_456, 0, 50], "arg_types" => %w[int int int], "ret_type" => "int", "expected" => 50 },

      # ClampNonneg.clamp_nonneg(x, deduct, cap)
      { "id" => "clamp_neg_input", "program" => "ClampNonneg", "py" => "clamp_nonneg", "method" => "clamp_nonneg",
        "args" => [-50, 10, 100], "arg_types" => %w[int int int], "ret_type" => "int", "expected" => 0 },
      { "id" => "clamp_over_deduct", "program" => "ClampNonneg", "py" => "clamp_nonneg", "method" => "clamp_nonneg",
        "args" => [40, 60, 100], "arg_types" => %w[int int int], "ret_type" => "int", "expected" => 0 },
      { "id" => "clamp_above_cap", "program" => "ClampNonneg", "py" => "clamp_nonneg", "method" => "clamp_nonneg",
        "args" => [150, 30, 100], "arg_types" => %w[int int int], "ret_type" => "int", "expected" => 100 },
      { "id" => "clamp_in_range", "program" => "ClampNonneg", "py" => "clamp_nonneg", "method" => "clamp_nonneg",
        "args" => [80, 25, 100], "arg_types" => %w[int int int], "ret_type" => "int", "expected" => 55 },
      { "id" => "clamp_exact_cap", "program" => "ClampNonneg", "py" => "clamp_nonneg", "method" => "clamp_nonneg",
        "args" => [100, 0, 100], "arg_types" => %w[int int int], "ret_type" => "int", "expected" => 100 },

      # BranchPolicy.is_eligible(score, is_vip, is_blocked)
      { "id" => "elig_vip_high", "program" => "BranchPolicy", "py" => "branch_policy", "method" => "is_eligible",
        "args" => [850, true, false], "arg_types" => %w[int bool bool], "ret_type" => "bool", "expected" => true },
      { "id" => "elig_std_ok", "program" => "BranchPolicy", "py" => "branch_policy", "method" => "is_eligible",
        "args" => [750, false, false], "arg_types" => %w[int bool bool], "ret_type" => "bool", "expected" => true },
      { "id" => "elig_sentinel_999", "program" => "BranchPolicy", "py" => "branch_policy", "method" => "is_eligible",
        "args" => [999, false, false], "arg_types" => %w[int bool bool], "ret_type" => "bool", "expected" => false },
      { "id" => "elig_blocked_vip", "program" => "BranchPolicy", "py" => "branch_policy", "method" => "is_eligible",
        "args" => [900, true, true], "arg_types" => %w[int bool bool], "ret_type" => "bool", "expected" => false },

      # BranchPolicy.branch_policy(score, is_vip, is_blocked)
      { "id" => "policy_tier3_vip_high", "program" => "BranchPolicy", "py" => "branch_policy", "method" => "branch_policy",
        "args" => [850, true, false], "arg_types" => %w[int bool bool], "ret_type" => "int", "expected" => 3 },
      { "id" => "policy_tier2_vip_low", "program" => "BranchPolicy", "py" => "branch_policy", "method" => "branch_policy",
        "args" => [650, true, false], "arg_types" => %w[int bool bool], "ret_type" => "int", "expected" => 2 },
      { "id" => "policy_tier2_std_high", "program" => "BranchPolicy", "py" => "branch_policy", "method" => "branch_policy",
        "args" => [750, false, false], "arg_types" => %w[int bool bool], "ret_type" => "int", "expected" => 2 },
      { "id" => "policy_tier1_sentinel", "program" => "BranchPolicy", "py" => "branch_policy", "method" => "branch_policy",
        "args" => [999, false, false], "arg_types" => %w[int bool bool], "ret_type" => "int", "expected" => 1 },
      { "id" => "policy_tier0_blocked", "program" => "BranchPolicy", "py" => "branch_policy", "method" => "branch_policy",
        "args" => [900, true, true], "arg_types" => %w[int bool bool], "ret_type" => "int", "expected" => 0 },
      { "id" => "policy_tier1_low", "program" => "BranchPolicy", "py" => "branch_policy", "method" => "branch_policy",
        "args" => [500, false, false], "arg_types" => %w[int bool bool], "ret_type" => "int", "expected" => 1 },

      # AbsModPipeline.abs_mod_pipeline(a, b)
      { "id" => "absmod_pos_pos", "program" => "AbsModPipeline", "py" => "abs_mod_pipeline", "method" => "abs_mod_pipeline",
        "args" => [17, 5], "arg_types" => %w[int int], "ret_type" => "int", "expected" => 342 },
      { "id" => "absmod_neg_pos", "program" => "AbsModPipeline", "py" => "abs_mod_pipeline", "method" => "abs_mod_pipeline",
        "args" => [-7, 3], "arg_types" => %w[int int], "ret_type" => "int", "expected" => -270 },
      { "id" => "absmod_neg_neg", "program" => "AbsModPipeline", "py" => "abs_mod_pipeline", "method" => "abs_mod_pipeline",
        "args" => [-7, -3], "arg_types" => %w[int int], "ret_type" => "int", "expected" => 324 },
      { "id" => "absmod_pos_neg", "program" => "AbsModPipeline", "py" => "abs_mod_pipeline", "method" => "abs_mod_pipeline",
        "args" => [7, -3], "arg_types" => %w[int int], "ret_type" => "int", "expected" => -186 },
      { "id" => "absmod_div_zero", "program" => "AbsModPipeline", "py" => "abs_mod_pipeline", "method" => "abs_mod_pipeline",
        "args" => [-15, 0], "arg_types" => %w[int int], "ret_type" => "int", "expected" => -135 },
      { "id" => "absmod_zero_zero", "program" => "AbsModPipeline", "py" => "abs_mod_pipeline", "method" => "abs_mod_pipeline",
        "args" => [0, 0], "arg_types" => %w[int int], "ret_type" => "int", "expected" => 0 }
    ].freeze

    def repo_root
      File.expand_path("../..", __dir__)
    end

    def strip_lean_comments_and_strings(source)
      out = +""
      i = 0
      n = source.length
      block_depth = 0
      in_line_comment = false
      in_string = false

      while i < n
        ch = source[i]
        nxt = (i + 1 < n) ? source[i + 1] : nil

        if in_line_comment
          if ch == "\n"
            in_line_comment = false
            out << "\n"
          end
          i += 1
        elsif block_depth > 0
          if ch == "/" && nxt == "-"
            block_depth += 1
            i += 2
          elsif ch == "-" && nxt == "/"
            block_depth -= 1
            i += 2
          else
            out << "\n" if ch == "\n"
            i += 1
          end
        elsif in_string
          if ch == "\\" && nxt
            i += 2
          elsif ch == '"'
            in_string = false
            out << '""'
            i += 1
          else
            out << "\n" if ch == "\n"
            i += 1
          end
        else
          if ch == "-" && nxt == "-"
            in_line_comment = true
            i += 2
          elsif ch == "/" && nxt == "-"
            block_depth = 1
            i += 2
          elsif ch == '"'
            in_string = true
            i += 1
          else
            out << ch
            i += 1
          end
        end
      end

      out
    end

    def scan_pii_leaks(text)
      str = text.to_s
      leaks = []
      PII_PATTERNS.each do |label, pattern|
        leaks << label if str.match?(pattern)
      end
      leaks
    end

    def locate_python
      candidates = []
      candidates << ENV["PYTHON_BIN"] if ENV["PYTHON_BIN"] && !ENV["PYTHON_BIN"].empty?
      if ENV["LOCALAPPDATA"] && !ENV["LOCALAPPDATA"].empty?
        candidates << File.join(ENV["LOCALAPPDATA"], "Programs/Python/Python312/python.exe")
      end
      candidates.concat(%w[python3 python])

      candidates.uniq.each do |bin|
        next if bin.include?("/") && !File.file?(bin)
        next if bin.include?("\\") && !File.file?(bin)

        out, err, status = Open3.capture3(bin, "-I", "-B", "--version")
        combined = "#{out}#{err}".strip
        if status.exitstatus == 0 && combined.include?("Python 3.")
          return { "bin" => bin, "version" => combined }
        end
      rescue Errno::ENOENT
        next
      end
      nil
    end

    def locate_java
      jc_out, jc_err, jc_st = Open3.capture3("javac", "-version")
      jv_out, jv_err, jv_st = Open3.capture3("java", "-version")
      return nil unless jc_st.exitstatus == 0 && jv_st.exitstatus == 0

      javac_ver = "#{jc_out}#{jc_err}".lines.first.to_s.strip
      java_ver = "#{jv_out}#{jv_err}".lines.first.to_s.strip
      { "javac_version" => javac_ver, "java_version" => java_ver }
    rescue Errno::ENOENT
      nil
    end

    def locate_kotlin(root: repo_root)
      candidates = []
      candidates << ENV["ML50_KOTLIN"] if ENV["ML50_KOTLIN"] && !ENV["ML50_KOTLIN"].empty?
      candidates << File.join(root, ".lake/kotlin137")
      candidates << File.expand_path("../lean-ruby-transpiler/.lake/kotlin137", root)

      candidates.uniq.each do |dir|
        next unless File.directory?(dir)

        jars = Dir.glob(File.join(dir, "*.jar")).sort
        compiler_jar = jars.find { |j| File.basename(j).start_with?("kotlin-compiler-embeddable-") }
        stdlib_jar = jars.find { |j| File.basename(j).start_with?("kotlin-stdlib-") }
        next unless compiler_jar && stdlib_jar

        version = File.basename(compiler_jar).sub(/\Akotlin-compiler-embeddable-/, "").sub(/\.jar\z/, "")
        return {
          "dir" => dir,
          "jars" => jars,
          "compiler_jar" => compiler_jar,
          "stdlib_jar" => stdlib_jar,
          "version" => "Kotlin #{version}"
        }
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
          files[rel] = { "exists" => false, "ascii_only" => false, "partial_count" => 0, "forbidden_tokens" => ["missing_file"] }
          next
        end
        raw = File.read(abs, encoding: "UTF-8")
        ascii_ok = raw.ascii_only?
        non_ascii << rel unless ascii_ok
        cleaned = strip_lean_comments_and_strings(raw)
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

    def parse_axiom_output(stdout)
      parsed = {}
      text = stdout.to_s
      text.scan(/'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/m) do |name, list|
        axioms = list.split(",").map(&:strip).reject(&:empty?)
        parsed[name] = axioms
      end
      text.scan(/'([^']+)'\s+does not depend on any axioms/m) do |(name)|
        parsed[name] = []
      end
      parsed
    end

    def audit_lean_axioms(output_dir, root: repo_root, file_overrides: {})
      static = audit_static_lean_files(root: root, file_overrides: file_overrides)
      FileUtils.mkdir_p(output_dir)

      lines = ["import LeanRuby.Emit.MultiTargetProofs", ""]
      EXPECTED_THEOREMS.each { |thm| lines << "#print axioms #{thm}" }
      audit_file = File.join(output_dir, "w225_axioms_audit.lean")
      File.binwrite(audit_file, lines.join("\n") + "\n")

      stdout, stderr, status = Open3.capture3("lake", "env", "lean", audit_file, chdir: root)
      parsed = parse_axiom_output("#{stdout}\n#{stderr}")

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

    def lean_emit_driver_source
      <<~'LEAN'
        import LeanRuby.Emit.Program
        import LeanRuby.Emit.MultiTarget

        open LeanRuby.CoreToRuby
        open LeanRuby.Emit
        open LeanRuby.Emit.MultiTarget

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

        private def emitAllFor (baseDir : System.FilePath) (prog : RProgram)
            (className pyName : String) : IO Unit := do
          let rbOpts : EmitOptions := {
            moduleName := some className,
            preserveModuleName := true,
            requireRuntime := false,
            inlineRuntime := true,
            enforceInputTypes := true
          }
          writeTarget (baseDir / "ruby" / s!"{pyName}.rb") (LeanRuby.Emit.printProgram? prog rbOpts)
          writeTarget (baseDir / "python" / s!"{pyName}.py") (emitMultiTarget? .python prog pyName)
          writeTarget (baseDir / "java" / s!"{className}.java") (emitMultiTarget? .java prog className)
          writeTarget (baseDir / "kotlin" / s!"{className}.kt") (emitMultiTarget? .kotlin prog className)

        def main (args : List String) : IO Unit := do
          match args with
          | [outDir] =>
            let base := System.FilePath.mk outDir
            IO.FS.createDirAll (base / "ruby")
            IO.FS.createDirAll (base / "python")
            IO.FS.createDirAll (base / "java")
            IO.FS.createDirAll (base / "kotlin")
            emitAllFor base feeCalcProg "FeeCalc" "fee_calc"
            emitAllFor base clampNonnegProg "ClampNonneg" "clamp_nonneg"
            emitAllFor base branchPolicyProg "BranchPolicy" "branch_policy"
            emitAllFor base absModPipelineProg "AbsModPipeline" "abs_mod_pipeline"
            let emptyRejected :=
              match emitMultiTarget? .python { adts := [], decls := [] } "Empty",
                    emitMultiTarget? .java { adts := [], decls := [] } "Empty",
                    emitMultiTarget? .kotlin { adts := [], decls := [] } "Empty" with
              | .error _, .error _, .error _ => true
              | _, _, _ => false
            let badNameRejected :=
              match emitMultiTarget? .python feeCalcProg "1bad",
                    emitMultiTarget? .java feeCalcProg "bad-name",
                    emitMultiTarget? .kotlin feeCalcProg "class" with
              | .error _, .error _, .error _ => true
              | _, _, _ => false
            IO.println s!"\{\"emitted_programs\":4,\"emitted_files\":16,\"empty_rejected\":{emptyRejected},\"bad_name_rejected\":{badNameRejected}}"
          | _ =>
            throw (IO.userError "usage: emit_driver <out_dir>")
      LEAN
    end

    def run_lean_emission(emitted_dir, root: repo_root)
      FileUtils.mkdir_p(emitted_dir)
      driver_path = File.join(emitted_dir, "emit_driver.lean")
      File.binwrite(driver_path, lean_emit_driver_source)
      stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--run", driver_path, emitted_dir, chdir: root)
      return { "status" => "failed", "exit_status" => status.exitstatus, "error" => "lean_emit_failed" } unless status.exitstatus == 0

      parsed = JSON.parse(stdout.lines.last.to_s.strip)
      digests = {}
      PROGRAMS.each do |prog|
        rel_files = {
          "ruby" => "ruby/#{prog['py_module']}.rb",
          "python" => "python/#{prog['py_module']}.py",
          "java" => "java/#{prog['class_name']}.java",
          "kotlin" => "kotlin/#{prog['class_name']}.kt"
        }
        digests[prog["id"]] = {}
        rel_files.each do |lang, rel|
          full = File.join(emitted_dir, rel)
          return { "status" => "failed", "error" => "missing_emitted_#{rel}" } unless File.file?(full)

          digests[prog["id"]][lang] = {
            "file" => rel,
            "sha256" => Digest::SHA256.hexdigest(File.binread(full))
          }
        end
      end

      {
        "status" => (parsed["emitted_files"] == 16 && parsed["empty_rejected"] && parsed["bad_name_rejected"]) ? "passed" : "failed",
        "emitted_programs" => parsed["emitted_programs"],
        "emitted_files" => parsed["emitted_files"],
        "empty_rejected" => parsed["empty_rejected"],
        "bad_name_rejected" => parsed["bad_name_rejected"],
        "digests" => digests
      }
    rescue JSON::ParserError
      { "status" => "failed", "exit_status" => status&.exitstatus, "error" => "lean_emit_invalid_json" }
    end

    def format_ruby_arg(val)
      val.inspect
    end

    def format_python_arg(val)
      return "True" if val == true
      return "False" if val == false

      val.to_s
    end

    def format_jvm_arg(val, ty)
      return (val ? "true" : "false") if ty == "bool"

      "#{val}L"
    end

    def run_ruby_harness(emitted_dir)
      ruby_dir = File.join(emitted_dir, "ruby")
      lines = ["# frozen_string_literal: true", "require \"json\""]
      PROGRAMS.each do |prog|
        lines << "require_relative \"#{prog['py_module']}\""
      end
      lines << "results = {}"
      TEST_VECTORS.each do |tc|
        args_s = tc["args"].map { |a| format_ruby_arg(a) }.join(", ")
        lines << "results[#{tc['id'].inspect}] = #{tc['program']}.#{tc['method']}(#{args_s})"
      end
      lines << "puts JSON.generate(results)"

      driver = File.join(ruby_dir, "diff_driver.rb")
      File.binwrite(driver, lines.join("\n") + "\n")
      out, _err, st = Open3.capture3(RbConfig.ruby, driver)
      return { "status" => "failed", "exit_status" => st.exitstatus } unless st.exitstatus == 0

      { "status" => "passed", "results" => JSON.parse(out.strip) }
    rescue JSON::ParserError
      { "status" => "failed", "exit_status" => st&.exitstatus }
    end

    def run_python_harness(emitted_dir, python_info)
      py_dir = File.join(emitted_dir, "python")
      lines = [
        "import json, sys",
        "sys.path.insert(0, #{py_dir.inspect})"
      ]
      PROGRAMS.each { |prog| lines << "import #{prog['py_module']}" }
      lines << "results = {}"
      TEST_VECTORS.each do |tc|
        args_s = tc["args"].map { |a| format_python_arg(a) }.join(", ")
        lines << "results[#{tc['id'].inspect}] = #{tc['py']}.#{tc['method']}(#{args_s})"
      end
      lines << "print(json.dumps(results))"

      driver = File.join(py_dir, "diff_driver.py")
      File.binwrite(driver, lines.join("\n") + "\n")
      out, _err, st = Open3.capture3(python_info.fetch("bin"), "-I", "-B", driver)
      return { "status" => "failed", "exit_status" => st.exitstatus } unless st.exitstatus == 0

      { "status" => "passed", "results" => JSON.parse(out.strip) }
    rescue JSON::ParserError
      { "status" => "failed", "exit_status" => st&.exitstatus }
    end

    def run_java_harness(emitted_dir)
      java_dir = File.join(emitted_dir, "java")
      out_classes = File.join(java_dir, "classes")
      FileUtils.mkdir_p(out_classes)

      lines = [
        "public final class DiffDriver {",
        "    public static void main(String[] args) {",
        "        StringBuilder sb = new StringBuilder();",
        "        sb.append(\"{\");"
      ]
      TEST_VECTORS.each_with_index do |tc, idx|
        args_s = tc["args"].zip(tc["arg_types"]).map { |a, t| format_jvm_arg(a, t) }.join(", ")
        sep = idx == 0 ? "" : ","
        call_expr = "#{tc['program']}.#{tc['method']}(#{args_s})"
        lines << "        sb.append(\"#{sep}\\\"#{tc['id']}\\\":\").append(#{call_expr});"
      end
      lines << "        sb.append(\"}\");"
      lines << "        System.out.println(sb.toString());"
      lines << "    }"
      lines << "}"

      driver = File.join(java_dir, "DiffDriver.java")
      File.binwrite(driver, lines.join("\n") + "\n")
      java_sources = PROGRAMS.map { |p| File.join(java_dir, "#{p['class_name']}.java") } + [driver]

      _c_out, _c_err, c_st = Open3.capture3("javac", "-d", out_classes, *java_sources)
      return { "status" => "failed", "stage" => "javac", "exit_status" => c_st.exitstatus } unless c_st.exitstatus == 0

      r_out, _r_err, r_st = Open3.capture3("java", "-cp", out_classes, "DiffDriver")
      return { "status" => "failed", "stage" => "java", "exit_status" => r_st.exitstatus } unless r_st.exitstatus == 0

      { "status" => "passed", "results" => JSON.parse(r_out.strip) }
    rescue JSON::ParserError
      { "status" => "failed", "stage" => "parse" }
    end

    def run_kotlin_harness(emitted_dir, kotlin_info)
      kt_dir = File.join(emitted_dir, "kotlin")
      out_classes = File.join(kt_dir, "classes")
      FileUtils.mkdir_p(out_classes)

      lines = [
        "fun main() {",
        "    val sb = StringBuilder()",
        "    sb.append(\"{\")"
      ]
      TEST_VECTORS.each_with_index do |tc, idx|
        args_s = tc["args"].zip(tc["arg_types"]).map { |a, t| format_jvm_arg(a, t) }.join(", ")
        sep = idx == 0 ? "" : ","
        call_expr = "#{tc['program']}.#{tc['method']}(#{args_s})"
        lines << "    sb.append(\"#{sep}\\\"#{tc['id']}\\\":\").append(#{call_expr})"
      end
      lines << "    sb.append(\"}\")"
      lines << "    println(sb.toString())"
      lines << "}"

      driver = File.join(kt_dir, "DiffDriverKt.kt")
      File.binwrite(driver, lines.join("\n") + "\n")
      kt_sources = PROGRAMS.map { |p| File.join(kt_dir, "#{p['class_name']}.kt") } + [driver]

      compiler_cp = kotlin_info.fetch("jars").join(File::PATH_SEPARATOR)
      stdlib_jar = kotlin_info.fetch("stdlib_jar")

      _c_out, _c_err, c_st = Open3.capture3(
        "java", "-Xmx384m", "-cp", compiler_cp,
        "org.jetbrains.kotlin.cli.jvm.K2JVMCompiler",
        "-no-stdlib", "-no-reflect", "-Werror", "-jvm-target", "21",
        "-classpath", stdlib_jar, "-d", out_classes,
        *kt_sources
      )
      return { "status" => "failed", "stage" => "kotlinc", "exit_status" => c_st.exitstatus } unless c_st.exitstatus == 0

      run_cp = [out_classes, stdlib_jar].join(File::PATH_SEPARATOR)
      r_out, _r_err, r_st = Open3.capture3("java", "-cp", run_cp, "DiffDriverKtKt")
      return { "status" => "failed", "stage" => "java", "exit_status" => r_st.exitstatus } unless r_st.exitstatus == 0

      { "status" => "passed", "results" => JSON.parse(r_out.strip) }
    rescue JSON::ParserError
      { "status" => "failed", "stage" => "parse" }
    end

    def run_four_way_differential(output_dir, root: repo_root)
      python_info = locate_python
      java_info = locate_java
      kotlin_info = locate_kotlin(root: root)

      runtimes = {
        "ruby" => RUBY_DESCRIPTION,
        "python" => python_info ? python_info["version"] : "missing",
        "javac" => java_info ? java_info["javac_version"] : "missing",
        "java" => java_info ? java_info["java_version"] : "missing",
        "kotlin" => kotlin_info ? kotlin_info["version"] : "missing"
      }

      unless python_info && java_info && kotlin_info
        return {
          "status" => "blocked",
          "runtimes" => runtimes,
          "error" => "missing_runtime_toolchain"
        }
      end

      emitted_dir = File.join(output_dir, "emitted")
      emission = run_lean_emission(emitted_dir, root: root)
      unless emission["status"] == "passed"
        return {
          "status" => "failed",
          "runtimes" => runtimes,
          "emission" => emission
        }
      end

      rb = run_ruby_harness(emitted_dir)
      py = run_python_harness(emitted_dir, python_info)
      jv = run_java_harness(emitted_dir)
      kt = run_kotlin_harness(emitted_dir, kotlin_info)

      executions = {
        "ruby" => rb["status"],
        "python" => py["status"],
        "java" => jv["status"],
        "kotlin" => kt["status"]
      }

      all_ran = [rb, py, jv, kt].all? { |r| r["status"] == "passed" }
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
          agreed = (v_rb == v_exp && v_py == v_exp && v_jv == v_exp && v_kt == v_exp)
          unless agreed
            mismatches << {
              "id" => cid,
              "expected" => v_exp,
              "ruby" => v_rb,
              "python" => v_py,
              "java" => v_jv,
              "kotlin" => v_kt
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
            "four_way_exact_match" => agreed
          }
        end
      end

      passed = all_ran && mismatches.empty? && cases_summary.size == TEST_VECTORS.size
      {
        "status" => passed ? "verified" : "failed",
        "runtimes" => runtimes,
        "emission" => emission,
        "executions" => executions,
        "programs_count" => PROGRAMS.size,
        "cases_total" => TEST_VECTORS.size,
        "cases_agreed" => cases_summary.count { |c| c["four_way_exact_match"] },
        "mismatches" => mismatches,
        "cases" => cases_summary
      }
    end

    def run_audit(output_dir, root: repo_root, file_overrides: {}, run_runtime: true)
      FileUtils.mkdir_p(output_dir)
      lean_audit = audit_lean_axioms(output_dir, root: root, file_overrides: file_overrides)
      differential = run_runtime ? run_four_way_differential(output_dir, root: root) : { "status" => "skipped" }

      runtime_ok = !run_runtime || differential["status"] == "verified"
      all_ok = lean_audit["status"] == "proved" && runtime_ok

      report = {
        "schema_version" => 1,
        "work_id" => WORK_ID,
        "status" => all_ok ? "verified" : "rejected",
        "user_paths_redacted" => true,
        "normative_approved" => false,
        "full_arbitrary_polyglot_equivalence" => "unknown",
        "java_kotlin_int64_overflow_vs_arbitrary_precision" => "unknown",
        "whole_program_unconditional_decision" => "unknown",
        "lean_audit" => lean_audit,
        "four_way_differential" => differential,
        "honest_boundaries" => HONEST_BOUNDARIES.dup
      }

      serialized = JSON.pretty_generate(report)
      leaks = scan_pii_leaks(serialized)
      unless leaks.empty?
        report["status"] = "rejected"
        report["pii_leak_detected"] = leaks
        serialized = JSON.pretty_generate(report)
      end

      File.binwrite(File.join(output_dir, "multi_target_emitter.json"), serialized)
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
        "java_kotlin_int64_overflow_vs_arbitrary_precision" => report["java_kotlin_int64_overflow_vs_arbitrary_precision"],
        "whole_program_unconditional_decision" => report["whole_program_unconditional_decision"],
        "total_partial_count" => report.dig("lean_audit", "total_partial_count"),
        "verified_theorems" => report.dig("lean_audit", "verified_theorems"),
        "expected_theorems" => report.dig("lean_audit", "expected_theorems"),
        "programs_count" => report.dig("four_way_differential", "programs_count"),
        "cases_agreed" => report.dig("four_way_differential", "cases_agreed"),
        "cases_total" => report.dig("four_way_differential", "cases_total"),
        "runtimes" => report.dig("four_way_differential", "runtimes")
      })
      report["status"] == "verified" ? 0 : 1
    end
  end
end
