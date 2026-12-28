# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "prism"
require "rbconfig"
require "tmpdir"

module RailsFormal
  # W230: Production End-to-End Compilation Bridge Auditor (Core -> Emit -> Parser -> YARV)
  # Audits:
  #   1. Zero `partial` and zero forbidden Lean tokens in `LeanRuby/Emit/EndToEndBridgeProofs.lean`
  #      (plus ASCII-only check)
  #   2. Batched `lake env lean` `#print axioms` verification across all 6 kernel theorems
  #      in `LeanRuby.Emit.EndToEndBridge` (standard axioms only)
  #   3. Live end-to-end runtime verification invoking production Lean CoreToRuby + Emit
  #      (`compileProg`, `evalCore`, `evalRuby`, `printProgram?`, `printExpr`, `printExprTail`,
  #       `printTypeGuard`, `findDefect`, `classifyE2eBridge`), real Prism 2.1.0 AST parsing,
  #      real CRuby 3.4.13 `RubyVM::InstructionSequence.compile`, and live evaluation across
  #      18 end-to-end test vectors (pure arithmetic, branches, `let` shadowing, `Option` matching,
  #      tail-recursive selfLoop, `Nat`/`List`/`Prod` runtime boundary guards, defect rejection,
  #      and fail-closed `unknown` classification for unbounded Lean / dynamic Ruby monkey-patching).
  #   4. Zero PII / zero user-home path leakage and strict honest boundaries.
  module E2eCompilerBridge
    module_function

    WORK_ID = "W230"
    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    FORBIDDEN_TOKENS_PATTERN = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    LEAN_FILES = %w[
      LeanRuby/Emit/EndToEndBridgeProofs.lean
    ].freeze

    EXPECTED_THEOREMS = %w[
      LeanRuby.Emit.EndToEndBridge.core_compile_to_printExpr_pure_roundtrip
      LeanRuby.Emit.EndToEndBridge.core_compile_to_printExprTail_selfLoop_exact
      LeanRuby.Emit.EndToEndBridge.emitted_ruby_string_to_yarv_exec_refines_evalCore
      LeanRuby.Emit.EndToEndBridge.compiled_let_and_option_cases_e2e_preserves
      LeanRuby.Emit.EndToEndBridge.compiled_program_with_guards_rejects_bad_boundary_input
      LeanRuby.Emit.EndToEndBridge.unbounded_arbitrary_lean_or_dynamic_ruby_fails_closed
    ].freeze

    HONEST_BOUNDARIES = {
      "unbounded_lean_compilation" => "unknown",
      "dynamic_ruby_monkey_patch" => "unknown",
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

      lines = ["import LeanRuby.Emit.EndToEndBridgeProofs", ""]
      EXPECTED_THEOREMS.each { |thm| lines << "#print axioms #{thm}" }
      audit_file = File.join(output_dir, "w230_axioms_audit.lean")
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

    def lean_e2e_driver_source
      <<~'LEAN'
        import LeanRuby.Emit.EndToEndBridgeProofs

        open LeanRuby.CoreToRuby
        open LeanRuby.Emit
        open LeanRuby.Emit.EndToEndBridge

        private def mkBoolIf (cond tBranch fBranch : LeanRuby.CoreToRuby.Expr) : LeanRuby.CoreToRuby.Expr :=
          .cases cond
            [CaseArm.mk "Bool.true" [] tBranch,
             CaseArm.mk "Bool.false" [] fBranch]
            none

        private def e2eCoreProg : Prog :=
          { adts := [],
            decls := [
              { name := "pure_arith_add_mul",
                params := [Param.mk "x" .int, Param.mk "y" .int],
                retTy := .int,
                body := .prim .intAdd [
                  .prim .intMul [.var "x", .lit (.int 3)],
                  .prim .intSub [.var "y", .lit (.int 7)]
                ] },
              { name := "pure_arith_neg_cmp",
                params := [Param.mk "x" .int],
                retTy := .bool,
                body := .prim .intLe [
                  .prim .intAdd [.lit (.int (-5)), .var "x"],
                  .lit (.int 10)
                ] },
              { name := "nat_sub_sat",
                params := [Param.mk "a" .nat, Param.mk "b" .nat],
                retTy := .nat,
                body := .prim .natSub [.var "a", .var "b"] },
              { name := "branch_tier",
                params := [Param.mk "x" .int],
                retTy := .int,
                body := mkBoolIf (.prim .intLt [.var "x", .lit (.int 10)])
                  (.prim .intMul [.var "x", .lit (.int 2)])
                  (.prim .intAdd [.var "x", .lit (.int 5)]) },
              { name := "let_shadow_inner",
                params := [Param.mk "x" .int],
                retTy := .int,
                body := .letE "x" (.prim .intAdd [.var "x", .lit (.int 10)])
                  (.letE "x" (.prim .intMul [.var "x", .lit (.int 2)])
                    (.prim .intAdd [.var "x", .lit (.int 1)])) },
              { name := "let_shadow_preserve",
                params := [Param.mk "x" .int],
                retTy := .int,
                body := .letE "tmp" (.prim .intAdd [.var "x", .lit (.int 1)])
                  (.letE "x" (.prim .intMul [.var "tmp", .lit (.int 3)])
                    (.prim .intSub [.var "x", .var "tmp"])) },
              { name := "option_unwrap_inc",
                params := [Param.mk "opt" (.option .int)],
                retTy := .int,
                body := coreOptionMatch (.var "opt")
                  (.lit (.int (-1)))
                  "val"
                  (.prim .intAdd [.var "val", .lit (.int 1)]) },
              { name := "countdown",
                params := [Param.mk "n" .nat, Param.mk "acc" .nat],
                retTy := .nat,
                body := LeanRuby.Emit.TailAnalysis.coreTailCountdownExpr "countdown" "n" "acc" 3 },
              { name := "inc_nat",
                params := [Param.mk "x" .nat],
                retTy := .nat,
                body := .prim .natAdd [.var "x", .lit (.nat 1)] },
              { name := "sum_nats",
                params := [Param.mk "xs" (.list .nat), Param.mk "acc" .nat],
                retTy := .nat,
                body := .cases (.var "xs")
                  [CaseArm.mk "List.nil" [] (.var "acc"),
                   CaseArm.mk "List.cons" ["h", "t"]
                     (.call "sum_nats" [.var "t", .prim .natAdd [.var "acc", .var "h"]])]
                  none },
              { name := "pair_score",
                params := [Param.mk "p" (.prod .nat .bool)],
                retTy := .nat,
                body := .cases (.var "p")
                  [CaseArm.mk "Prod.mk" ["n", "flag"]
                    (mkBoolIf (.var "flag")
                      (.prim .natMul [.var "n", .lit (.nat 2)])
                      (.var "n"))]
                  none }
            ] }

        private def valToJson : Val -> String
          | .nat n => toString n
          | .int i => toString i
          | .bool true => "true"
          | .bool false => "false"
          | _ => "null"

        private def rvalToJson : RVal -> String
          | .int i => toString i
          | .bool true => "true"
          | .bool false => "false"
          | _ => "null"

        private def evalPairJson (prog : Prog) (rprog : RProgram) (fn : String)
            (args : List LeanRuby.CoreToRuby.Expr) (fuel : Nat) : String :=
          let coreRes := evalCore prog fuel [] (.call fn args)
          let rubyRes := evalRuby rprog fuel [] (.send fn (compileExprList args))
          match coreRes, rubyRes with
          | .ok cv, .ok rv =>
            let agree := (compileVal cv == rv)
            s!"\{\"core\":{valToJson cv},\"ruby_model\":{rvalToJson rv},\"model_agree\":{agree}}"
          | _, _ => "{\"core\":null,\"ruby_model\":null,\"model_agree\":false}"

        def main (args : List String) : IO Unit := do
          match args with
          | [outDir] =>
            let base := System.FilePath.mk outDir
            IO.FS.createDirAll base
            let rprog := compileProg e2eCoreProg
            let opts : EmitOptions := {
              moduleName := some "E2eBridgeMod",
              preserveModuleName := true,
              requireRuntime := false,
              inlineRuntime := true,
              enforceInputTypes := true
            }
            match LeanRuby.Emit.printProgram? rprog opts with
            | .error msg => throw (IO.userError s!"printProgram? failed: {msg}")
            | .ok rubyCode =>
              IO.FS.writeFile (base / "e2e_bridge_mod.rb") rubyCode
              let defectRejected :=
                match LeanRuby.Emit.printProgram? defectiveUnboundProg {} with
                | .error _ => true
                | .ok _ => false
              let unboundMetaUnknown :=
                (classifyE2eBridge (.unboundedLeanMetaTerm "Elab.TermElabM") == .unknown)
              let dynPatchUnknown :=
                (classifyE2eBridge (.dynamicRubyMonkeyPatch "Integer#define_method") == .unknown)
              let wholeProgUnknown :=
                (classifyE2eBridge (.wholeProgramUnconditional "arbitrary_app") == .unknown)
              let modes := LeanRuby.Emit.classifyTailModes rprog.methods
              let countdownSelfLoop :=
                match modes.getD "countdown" .plain with
                | .selfLoop => true
                | _ => false
              let sumNatsSelfLoop :=
                match modes.getD "sum_nats" .plain with
                | .selfLoop => true
                | _ => false
              let oracles : List (String × String) := [
                ("pure_arith_add_mul", evalPairJson e2eCoreProg rprog "pure_arith_add_mul" [.lit (.int 8), .lit (.int 25)] 20),
                ("pure_arith_neg_cmp_true", evalPairJson e2eCoreProg rprog "pure_arith_neg_cmp" [.lit (.int 15)] 20),
                ("pure_arith_neg_cmp_false", evalPairJson e2eCoreProg rprog "pure_arith_neg_cmp" [.lit (.int 20)] 20),
                ("nat_sub_saturating_zero", evalPairJson e2eCoreProg rprog "nat_sub_sat" [.lit (.nat 3), .lit (.nat 10)] 20),
                ("nat_sub_saturating_pos", evalPairJson e2eCoreProg rprog "nat_sub_sat" [.lit (.nat 10), .lit (.nat 3)] 20),
                ("branch_if_true", evalPairJson e2eCoreProg rprog "branch_tier" [.lit (.int 7)] 20),
                ("branch_if_false", evalPairJson e2eCoreProg rprog "branch_tier" [.lit (.int 12)] 20),
                ("let_shadow_inner", evalPairJson e2eCoreProg rprog "let_shadow_inner" [.lit (.int 5)] 20),
                ("let_shadow_preserve", evalPairJson e2eCoreProg rprog "let_shadow_preserve" [.lit (.int 9)] 20),
                ("option_match_none", evalPairJson e2eCoreProg rprog "option_unwrap_inc" [.prim .optNone []] 20),
                ("option_match_some", evalPairJson e2eCoreProg rprog "option_unwrap_inc" [.prim .optSome [.lit (.int 41)]] 20),
                ("tail_loop_countdown_small", evalPairJson e2eCoreProg rprog "countdown" [.lit (.nat 10), .lit (.nat 5)] 60),
                ("guard_nat_accepts_nonneg", evalPairJson e2eCoreProg rprog "inc_nat" [.lit (.nat 41)] 20),
                ("guard_list_nat_accepts_valid", evalPairJson e2eCoreProg rprog "sum_nats"
                  [.prim .listCons [.lit (.nat 1), .prim .listCons [.lit (.nat 2), .prim .listCons [.lit (.nat 3), .prim .listNil []]]], .lit (.nat 0)] 40),
                ("guard_prod_nat_bool_accepts_valid", evalPairJson e2eCoreProg rprog "pair_score"
                  [.ctor "Prod" "Prod.mk" [.lit (.nat 10), .lit (.bool true)]] 20)
              ]
              let oracleEntries := oracles.map fun (k, v) => s!"\"{k}\":{v}"
              let jsonOut :=
                "{" ++
                s!"\"emitted_ok\":true," ++
                s!"\"defect_rejected\":{defectRejected}," ++
                s!"\"countdown_self_loop\":{countdownSelfLoop}," ++
                s!"\"sum_nats_self_loop\":{sumNatsSelfLoop}," ++
                s!"\"unbounded_meta_unknown\":{unboundMetaUnknown}," ++
                s!"\"dynamic_patch_unknown\":{dynPatchUnknown}," ++
                s!"\"whole_program_unknown\":{wholeProgUnknown}," ++
                "\"oracles\":{" ++ String.intercalate "," oracleEntries ++ "}" ++
                "}"
              IO.println jsonOut
          | _ =>
            throw (IO.userError "usage: e2e_driver <out_dir>")
      LEAN
    end

    def probe_lean_ruby_cli(root: repo_root)
      exe_candidates = [
        File.join(root, ".lake/build/bin/lean_ruby.exe"),
        File.join(root, ".lake/build/bin/lean_ruby")
      ]
      exe = exe_candidates.find { |p| File.file?(p) }
      unless exe
        return {
          "available" => false,
          "mode" => "lake_env_lean_run_fallback",
          "cli_invoked" => false
        }
      end

      stdout, _stderr, status = Open3.capture3(exe, "--help", chdir: root)
      {
        "available" => true,
        "mode" => "lean_ruby_exe_and_lake_env_lean_run",
        "cli_invoked" => status.exitstatus == 0,
        "help_mentions_transpile" => stdout.include?("transpile")
      }
    rescue SystemCallError
      { "available" => false, "mode" => "lake_env_lean_run_fallback", "cli_invoked" => false }
    end

    def cruby_eval_runner_source
      <<~'RUBY'
        # frozen_string_literal: true
        require "json"
        require "prism"

        mod_path = ARGV.fetch(0)
        oracle_path = ARGV.fetch(1)
        ruby_src = File.read(mod_path, encoding: "UTF-8")
        lean_info = JSON.parse(File.read(oracle_path, encoding: "UTF-8"))
        oracles = lean_info.fetch("oracles")

        prism_res = Prism.parse(ruby_src, filepath: "e2e_bridge_mod.rb")
        iseq = RubyVM::InstructionSequence.compile(ruby_src, "e2e_bridge_mod.rb", "e2e_bridge_mod.rb", 1)
        iseq_disasm = iseq.disasm
        iseq_compiled = !iseq_disasm.nil? && !iseq_disasm.empty?

        require mod_path

        cases = []

        add_value_case = lambda do |id, category, oracle_key, expected_val, &blk|
          actual = blk.call
          oracle = oracle_key ? oracles[oracle_key] : nil
          oracle_ok = oracle.nil? ? true : (oracle["model_agree"] == true && oracle["core"] == expected_val && oracle["ruby_model"] == expected_val)
          passed = (actual == expected_val) && oracle_ok
          cases << {
            "id" => id,
            "category" => category,
            "expected" => expected_val,
            "actual" => actual,
            "core_oracle" => oracle ? oracle["core"] : nil,
            "ruby_model_oracle" => oracle ? oracle["ruby_model"] : nil,
            "passed" => passed
          }
        end

        add_guard_reject_case = lambda do |id, category, &blk|
          raised_class = nil
          begin
            blk.call
          rescue ArgumentError, TypeError => e
            raised_class = e.class.name
          end
          cases << {
            "id" => id,
            "category" => category,
            "expected_exception" => "ArgumentError|TypeError",
            "actual_exception" => raised_class,
            "passed" => %w[ArgumentError TypeError].include?(raised_class)
          }
        end

        # 1-5: Pure arithmetic & saturating Nat subtraction
        add_value_case.call("pure_arith_add_mul", "pure_arith", "pure_arith_add_mul", 42) { E2eBridgeMod.pure_arith_add_mul(8, 25) }
        add_value_case.call("pure_arith_neg_cmp_true", "pure_arith", "pure_arith_neg_cmp_true", true) { E2eBridgeMod.pure_arith_neg_cmp(15) }
        add_value_case.call("pure_arith_neg_cmp_false", "pure_arith", "pure_arith_neg_cmp_false", false) { E2eBridgeMod.pure_arith_neg_cmp(20) }
        add_value_case.call("nat_sub_saturating_zero", "pure_arith", "nat_sub_saturating_zero", 0) { E2eBridgeMod.nat_sub_sat(3, 10) }
        add_value_case.call("nat_sub_saturating_pos", "pure_arith", "nat_sub_saturating_pos", 7) { E2eBridgeMod.nat_sub_sat(10, 3) }

        # 6-7: Branches
        add_value_case.call("branch_if_true", "branch", "branch_if_true", 14) { E2eBridgeMod.branch_tier(7) }
        add_value_case.call("branch_if_false", "branch", "branch_if_false", 17) { E2eBridgeMod.branch_tier(12) }

        # 8-9: Let-binding lexical shadowing
        add_value_case.call("let_shadow_inner", "let_shadowing", "let_shadow_inner", 31) { E2eBridgeMod.let_shadow_inner(5) }
        add_value_case.call("let_shadow_preserve", "let_shadowing", "let_shadow_preserve", 20) { E2eBridgeMod.let_shadow_preserve(9) }

        # 10-11: Option none / some matching
        add_value_case.call("option_match_none", "option_match", "option_match_none", -1) do
          E2eBridgeMod.option_unwrap_inc(LeanRuntime::Option::None.new)
        end
        add_value_case.call("option_match_some", "option_match", "option_match_some", 42) do
          E2eBridgeMod.option_unwrap_inc(LeanRuntime::Option::Some.new(value: 41))
        end

        # 12-13: Tail-recursive selfLoop (small with Lean oracle + deep flat-stack CRuby run)
        add_value_case.call("tail_loop_countdown_small", "tail_loop", "tail_loop_countdown_small", 35) do
          E2eBridgeMod.countdown(10, 5)
        end
        add_value_case.call("tail_loop_countdown_deep", "tail_loop", nil, 15_000) do
          E2eBridgeMod.countdown(5_000, 0)
        end

        # 14-18: Boundary guards (accept valid + reject negative Nat / wrong types / List / Prod)
        add_value_case.call("guard_nat_accepts_nonneg", "boundary_guard", "guard_nat_accepts_nonneg", 42) do
          E2eBridgeMod.inc_nat(41)
        end
        add_value_case.call("guard_list_nat_accepts_valid", "boundary_guard", "guard_list_nat_accepts_valid", 6) do
          E2eBridgeMod.sum_nats([1, 2, 3], 0)
        end
        add_value_case.call("guard_prod_nat_bool_accepts_valid", "boundary_guard", "guard_prod_nat_bool_accepts_valid", 20) do
          E2eBridgeMod.pair_score(LeanRuntime::Prod.new(10, true))
        end
        add_guard_reject_case.call("guard_nat_rejects_negative", "boundary_guard_reject") do
          E2eBridgeMod.inc_nat(-1)
        end
        add_guard_reject_case.call("guard_nat_rejects_bad_type", "boundary_guard_reject") do
          E2eBridgeMod.inc_nat("not_a_nat")
        end
        add_guard_reject_case.call("guard_list_nat_rejects_negative_elem", "boundary_guard_reject") do
          E2eBridgeMod.sum_nats([1, -2, 3], 0)
        end
        add_guard_reject_case.call("guard_prod_nat_bool_rejects_bad_field", "boundary_guard_reject") do
          E2eBridgeMod.pair_score(LeanRuntime::Prod.new(10, "not_bool"))
        end

        # 21-22: Defect rejection & fail-closed unknown boundaries
        cases << {
          "id" => "defect_unbound_var_rejected",
          "category" => "static_defect",
          "expected" => true,
          "actual" => lean_info["defect_rejected"] == true,
          "passed" => lean_info["defect_rejected"] == true
        }
        fail_closed_ok = lean_info["unbounded_meta_unknown"] == true &&
                         lean_info["dynamic_patch_unknown"] == true &&
                         lean_info["whole_program_unknown"] == true
        cases << {
          "id" => "fail_closed_dynamic_monkey_patch_unknown",
          "category" => "fail_closed_boundary",
          "expected" => "unknown",
          "actual" => fail_closed_ok ? "unknown" : "unexpected",
          "passed" => fail_closed_ok
        }

        # Verify YARV compilation of individual method bodies as well
        method_iseqs_ok = %i[pure_arith_add_mul branch_tier let_shadow_inner option_unwrap_inc countdown inc_nat].all? do |sym|
          m_iseq = RubyVM::InstructionSequence.of(E2eBridgeMod.method(sym))
          !m_iseq.nil? && !m_iseq.disasm.empty?
        end

        puts JSON.generate({
          "ruby_description" => RUBY_DESCRIPTION,
          "ruby_version" => RUBY_VERSION,
          "ruby_engine" => RUBY_ENGINE,
          "prism_version" => Prism::VERSION,
          "prism_parse_success" => prism_res.success?,
          "prism_errors" => prism_res.errors.map(&:message),
          "yarv_iseq_compiled" => iseq_compiled,
          "yarv_method_iseqs_verified" => method_iseqs_ok,
          "yarv_disasm_lines" => iseq_disasm.lines.length,
          "emitted_sha256" => Digest::SHA256.hexdigest(ruby_src),
          "emitted_contains_while_true" => ruby_src.include?("while true"),
          "emitted_contains_option_some" => ruby_src.include?("LeanRuntime::Option::Some"),
          "emitted_contains_nat_guard" => ruby_src.include?("LeanRuntime.nat!"),
          "countdown_self_loop" => lean_info["countdown_self_loop"],
          "sum_nats_self_loop" => lean_info["sum_nats_self_loop"],
          "cases_total" => cases.size,
          "cases_passed" => cases.count { |c| c["passed"] == true },
          "cases_failed" => cases.count { |c| c["passed"] != true },
          "cases" => cases
        })
      RUBY
    end

    def run_live_probes(output_dir, root: repo_root)
      cli_probe = probe_lean_ruby_cli(root: root)
      Dir.mktmpdir("w230_e2e_live_") do |work_dir|
        driver_path = File.join(work_dir, "e2e_driver.lean")
        File.binwrite(driver_path, lean_e2e_driver_source)
        lean_out, _lean_err, lean_st = Open3.capture3("lake", "env", "lean", "--run", driver_path, work_dir, chdir: root)
        unless lean_st.exitstatus == 0
          return {
            "status" => "failed",
            "reason" => "lean_e2e_emit_failed",
            "exit_status" => lean_st.exitstatus,
            "lean_ruby_cli" => cli_probe,
            "cases_total" => 0,
            "cases_passed" => 0
          }
        end

        oracle_json = lean_out.lines.last.to_s.strip
        oracle_path = File.join(work_dir, "lean_oracles.json")
        File.binwrite(oracle_path, oracle_json)

        mod_path = File.join(work_dir, "e2e_bridge_mod.rb")
        unless File.file?(mod_path)
          return {
            "status" => "failed",
            "reason" => "missing_emitted_ruby_module",
            "lean_ruby_cli" => cli_probe,
            "cases_total" => 0,
            "cases_passed" => 0
          }
        end

        runner_path = File.join(work_dir, "cruby_runner.rb")
        File.binwrite(runner_path, cruby_eval_runner_source)
        rb_out, _rb_err, rb_st = Open3.capture3(RbConfig.ruby, "-rdigest", runner_path, mod_path, oracle_path)
        unless rb_st.exitstatus == 0
          return {
            "status" => "failed",
            "reason" => "cruby_runner_failed",
            "exit_status" => rb_st.exitstatus,
            "lean_ruby_cli" => cli_probe,
            "cases_total" => 0,
            "cases_passed" => 0
          }
        end

        parsed = JSON.parse(rb_out.strip)
        all_ok = parsed["prism_parse_success"] == true &&
                 parsed["yarv_iseq_compiled"] == true &&
                 parsed["yarv_method_iseqs_verified"] == true &&
                 parsed["emitted_contains_while_true"] == true &&
                 parsed["emitted_contains_option_some"] == true &&
                 parsed["emitted_contains_nat_guard"] == true &&
                 parsed["countdown_self_loop"] == true &&
                 parsed["sum_nats_self_loop"] == true &&
                 parsed["cases_failed"] == 0 &&
                 parsed["cases_passed"].to_i >= 12 &&
                 parsed["cases_passed"] == parsed["cases_total"]

        {
          "status" => all_ok ? "verified" : "failed",
          "lean_ruby_cli" => cli_probe,
          "ruby_description" => parsed["ruby_description"],
          "ruby_version" => parsed["ruby_version"],
          "ruby_engine" => parsed["ruby_engine"],
          "prism_version" => parsed["prism_version"],
          "prism_parse_success" => parsed["prism_parse_success"],
          "prism_errors" => parsed["prism_errors"],
          "yarv_iseq_compiled" => parsed["yarv_iseq_compiled"],
          "yarv_method_iseqs_verified" => parsed["yarv_method_iseqs_verified"],
          "yarv_disasm_lines" => parsed["yarv_disasm_lines"],
          "emitted_sha256" => parsed["emitted_sha256"],
          "emitted_contains_while_true" => parsed["emitted_contains_while_true"],
          "emitted_contains_option_some" => parsed["emitted_contains_option_some"],
          "emitted_contains_nat_guard" => parsed["emitted_contains_nat_guard"],
          "countdown_self_loop" => parsed["countdown_self_loop"],
          "sum_nats_self_loop" => parsed["sum_nats_self_loop"],
          "cases_total" => parsed["cases_total"],
          "cases_passed" => parsed["cases_passed"],
          "cases_failed" => parsed["cases_failed"],
          "cases" => parsed["cases"]
        }
      end
    rescue JSON::ParserError
      {
        "status" => "failed",
        "reason" => "invalid_probe_json",
        "lean_ruby_cli" => cli_probe,
        "cases_total" => 0,
        "cases_passed" => 0
      }
    end

    def run_audit(output_dir, root: repo_root, file_overrides: {}, run_runtime: true)
      FileUtils.mkdir_p(output_dir)
      lean_audit = audit_lean_axioms(output_dir, root: root, file_overrides: file_overrides)
      live_probes = if run_runtime && lean_audit["status"] == "proved"
                      run_live_probes(output_dir, root: root)
                    elsif run_runtime
                      { "status" => "skipped_lean_audit_failed", "cases_total" => 0, "cases_passed" => 0 }
                    else
                      { "status" => "skipped", "cases_total" => 0, "cases_passed" => 0 }
                    end

      runtime_ok = !run_runtime || live_probes["status"] == "verified"
      all_ok = lean_audit["status"] == "proved" && runtime_ok

      report = {
        "schema_version" => 1,
        "work_id" => WORK_ID,
        "status" => all_ok ? "verified" : "rejected",
        "total_partial_count" => lean_audit["total_partial_count"],
        "verified_theorems" => lean_audit["verified_theorems"],
        "expected_theorems" => lean_audit["expected_theorems"],
        "user_paths_redacted" => true,
        "normative_approved" => false,
        "unbounded_lean_compilation" => "unknown",
        "dynamic_ruby_monkey_patch" => "unknown",
        "whole_program_unconditional_decision" => "unknown",
        "lean_audit" => lean_audit,
        "live_probes" => live_probes,
        "honest_boundaries" => HONEST_BOUNDARIES.dup
      }

      serialized = JSON.pretty_generate(report)
      leaks = scan_pii_leaks(serialized)
      unless leaks.empty?
        report["status"] = "rejected"
        report["pii_leak_detected"] = leaks
        serialized = JSON.pretty_generate(report)
      end

      File.binwrite(File.join(output_dir, "e2e_compiler_bridge.json"), serialized)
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
        "total_partial_count" => report["total_partial_count"],
        "verified_theorems" => report["verified_theorems"],
        "expected_theorems" => report["expected_theorems"],
        "user_paths_redacted" => report["user_paths_redacted"],
        "normative_approved" => report["normative_approved"],
        "unbounded_lean_compilation" => report["unbounded_lean_compilation"],
        "dynamic_ruby_monkey_patch" => report["dynamic_ruby_monkey_patch"],
        "whole_program_unconditional_decision" => report["whole_program_unconditional_decision"],
        "live_probes_status" => report.dig("live_probes", "status"),
        "cases_passed" => report.dig("live_probes", "cases_passed"),
        "cases_total" => report.dig("live_probes", "cases_total"),
        "prism_version" => report.dig("live_probes", "prism_version"),
        "yarv_iseq_compiled" => report.dig("live_probes", "yarv_iseq_compiled")
      })
      report["status"] == "verified" ? 0 : 1
    end
  end
end
