# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "prism"
require "rbconfig"
require "tmpdir"

module RailsFormal
  # W204: Audit for completely totalized `LeanRuby.Emit.Expr` and
  # `LeanRuby.Emit.Tail` (zero `partial` anywhere in either file), direct
  # kernel proofs in `LeanRuby.Emit.TailAnalysis`, and end-to-end live
  # Prism + CRuby 3.4.13 probes across owned/aliased accumulators, trampoline
  # mutual recursion, and compiled Core arithmetic/branch expressions.
  module CapTailTotalE2e
    module_function

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    FORBIDDEN_LEAN_PATTERN = /\b(sorry|admit|axiom|native_decide|partial|unsafe|implemented_by|extern)\b/.freeze
    PARTIAL_PATTERN = /\bpartial\b/.freeze

    EXPR_REL_PATH = "LeanRuby/Emit/Expr.lean"
    TAIL_REL_PATH = "LeanRuby/Emit/Tail.lean"
    PROOFS_REL_PATH = "LeanRuby/Emit/TailAnalysisProofs.lean"
    RUNTIME_REL_PATH = "LeanRuby/Emit/lean_runtime.rb"

    CORE_THEOREMS = %w[
      LeanRuby.Emit.TailAnalysis.hasAnySelfCall_false_implies_isTailOnlySelfRec
      LeanRuby.Emit.TailAnalysis.isTailOnlySelfRec_send_self_tail
      LeanRuby.Emit.TailAnalysis.onlyReversed_arrayReverse_safe
      LeanRuby.Emit.TailAnalysis.countVar_lit_zero_and_var_exact
      LeanRuby.Emit.TailAnalysis.ownedAccumulatorParams_detects_safe_cons_loop
      LeanRuby.Emit.TailAnalysis.e2e_core_compile_to_ruby_printer_tail_exact
    ].freeze

    UNKNOWN_BOUNDARIES = {
      "full_arbitrary_ruby_tail_equivalence" => "unknown",
      "unbounded_recursion_termination" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    LEAN_PRELUDE = <<~'LEAN'
      def emptyMap : Std.HashMap String String := {}
      def emptySet : Std.HashSet String := {}

      def baseCtx : PrintCtx :=
        { adts := [],
          adtConsts := emptyMap,
          ctorConsts := emptyMap,
          adtGuards := emptyMap,
          methodNames := emptyMap,
          locals := emptyMap,
          usedLocals := emptySet,
          ownedAccs := emptySet }

      def emitOwnedAccumulatorSelfLoop : String :=
        let m := LeanRuby.Emit.TailAnalysis.safeConsLoopMethod "rev_copy" "xs" "acc" "h" "t" "consed"
        let modes := LeanRuby.Emit.classifyTailModes [m]
        let mode := modes.getD m.name .plain
        let worker := LeanRuby.Emit.printWorkerMethod [] emptyMap emptyMap emptyMap emptyMap mode m
        worker ++ "\n" ++
          "orig = [9]\n" ++
          "res_mut = _impl_rev_copy([1, 2, 3], orig)\n" ++
          "res_frozen = _impl_rev_copy([1, 2, 3, 4], [0].freeze)\n" ++
          "[res_mut, orig, res_frozen]"

      def emitUnownedAliasedAccumulator : String :=
        let m : RMethod :=
          { name := "collect_aliased",
            params := [Param.mk "xs" (.list .int), Param.mk "acc" (.list .int)],
            retTy := .list .int,
            body := RExpr.caseIn (.var "xs")
              [CaseArm.mk "List.nil" [] (.prim .arrayConcat [.var "acc", .var "acc"]),
               CaseArm.mk "List.cons" ["h", "t"]
                 (RExpr.localAssign "consed" (.prim .arrayCons [.var "h", .var "acc"])
                   (RExpr.send "collect_aliased" [.var "t", .var "consed"]))]
              none }
        let modes := LeanRuby.Emit.classifyTailModes [m]
        let mode := modes.getD m.name .plain
        let worker := LeanRuby.Emit.printWorkerMethod [] emptyMap emptyMap emptyMap emptyMap mode m
        worker ++ "\n" ++
          "orig = [9]\n" ++
          "res = _impl_collect_aliased([1, 2], orig)\n" ++
          "[res, orig]"

      def emitTrampolineMutualRec : String :=
        let evenM : RMethod :=
          { name := "even",
            params := [Param.mk "n" .nat],
            retTy := .bool,
            body := RExpr.caseIn (.prim .eq [.var "n", RExpr.litInt 0])
              [CaseArm.mk "Bool.true" [] (RExpr.litBool true),
               CaseArm.mk "Bool.false" []
                 (RExpr.send "odd" [.prim .maxZeroSub [.var "n", RExpr.litInt 1]])]
              none }
        let oddM : RMethod :=
          { name := "odd",
            params := [Param.mk "n" .nat],
            retTy := .bool,
            body := RExpr.caseIn (.prim .eq [.var "n", RExpr.litInt 0])
              [CaseArm.mk "Bool.true" [] (RExpr.litBool false),
               CaseArm.mk "Bool.false" []
                 (RExpr.send "even" [.prim .maxZeroSub [.var "n", RExpr.litInt 1]])]
              none }
        let modes := LeanRuby.Emit.classifyTailModes [evenM, oddM]
        let evenW := LeanRuby.Emit.printWorkerMethod [] emptyMap emptyMap emptyMap emptyMap
          (modes.getD "even" .plain) evenM
        let oddW := LeanRuby.Emit.printWorkerMethod [] emptyMap emptyMap emptyMap emptyMap
          (modes.getD "odd" .plain) oddM
        evenW ++ "\n\n" ++ oddW ++ "\n" ++
          "[_impl_even(2000), _impl_odd(2000), _impl_even(2001)]"

      def emitCoreCompiledArith : String :=
        let coreExpr : LeanRuby.CoreToRuby.Expr :=
          .prim .natAdd
            [.prim .natMul [.lit (.nat 6), .lit (.nat 7)],
             .prim .natSub [.lit (.nat 3), .lit (.nat 10)]]
        let compiled := LeanRuby.CoreToRuby.compileExpr coreExpr
        LeanRuby.Emit.printExpr baseCtx compiled false

      def emitCoreCompiledBranch : String :=
        let coreExpr : LeanRuby.CoreToRuby.Expr :=
          .cases (.prim .natLt [.lit (.nat 3), .lit (.nat 5)])
            [CaseArm.mk "Bool.true" [] (.prim .natDiv [.lit (.nat 85), .lit (.nat 2)]),
             CaseArm.mk "Bool.false" [] (.lit (.nat 0))]
            none
        let compiled := LeanRuby.CoreToRuby.compileExpr coreExpr
        LeanRuby.Emit.printExpr baseCtx compiled false

      def emitCoreCompiledTailCountdown : String :=
        let body := LeanRuby.CoreToRuby.compileExpr
          (LeanRuby.Emit.TailAnalysis.coreTailCountdownExpr "countdown" "n" "acc" 3)
        let m : RMethod :=
          { name := "countdown",
            params := [Param.mk "n" .nat, Param.mk "acc" .nat],
            retTy := .nat,
            body := body }
        let modes := LeanRuby.Emit.classifyTailModes [m]
        let mode := modes.getD m.name .plain
        let worker := LeanRuby.Emit.printWorkerMethod [] emptyMap emptyMap emptyMap emptyMap mode m
        worker ++ "\n_impl_countdown(10, 5)"
    LEAN

    RUNTIME_PROBES = [
      {
        "name" => "owned_accumulator_self_loop",
        "lean_code" => "emitOwnedAccumulatorSelfLoop",
        "expected" => [[9, 1, 2, 3], [9], [0, 1, 2, 3, 4]]
      },
      {
        "name" => "unowned_aliased_accumulator",
        "lean_code" => "emitUnownedAliasedAccumulator",
        "expected" => [[2, 1, 9, 2, 1, 9], [9]]
      },
      {
        "name" => "trampoline_mutual_recursion",
        "lean_code" => "emitTrampolineMutualRec",
        "expected" => [true, false, false]
      },
      {
        "name" => "core_compiled_arith",
        "lean_code" => "emitCoreCompiledArith",
        "expected" => 42
      },
      {
        "name" => "core_compiled_branch",
        "lean_code" => "emitCoreCompiledBranch",
        "expected" => 42
      },
      {
        "name" => "core_compiled_tail_countdown",
        "lean_code" => "emitCoreCompiledTailCountdown",
        "expected" => 35
      }
    ].freeze

    def repo_root
      File.expand_path("../..", __dir__)
    end

    def boundary_fields
      fields = {}
      UNKNOWN_BOUNDARIES.each { |key, value| fields[key] = value }
      fields["unknown_boundaries"] = UNKNOWN_BOUNDARIES.dup
      fields
    end

    def strip_lean_comments(source)
      without_blocks = source.gsub(%r{/-.*?\-/}m, "")
      without_blocks.each_line.map { |line| line.sub(/--.*$/, "") }.join("\n")
    end

    def forbidden_token_hits(label, source)
      hits = []
      strip_lean_comments(source).each_line.with_index(1) do |line, lineno|
        line.scan(FORBIDDEN_LEAN_PATTERN) do
          hits << "#{label}:#{lineno}:#{Regexp.last_match(1)}"
        end
      end
      hits
    end

    def axiom_audit_script(theorems)
      imports = ["import LeanRuby.Emit.TailAnalysisProofs", ""]
      prints = theorems.map { |name| "#print axioms #{name}" }
      (imports + prints + [""]).join("\n")
    end

    def runtime_script
      lines = []
      lines << "import LeanRuby.Emit.TailAnalysisProofs"
      lines << "import LeanRuby.Emit.Program"
      lines << ""
      lines << "open LeanRuby.Emit"
      lines << "open LeanRuby.CoreToRuby"
      lines << ""
      lines << LEAN_PRELUDE
      RUNTIME_PROBES.each do |probe|
        name = probe.fetch("name")
        lines << "#eval IO.println \"<<<BEGIN #{name}>>>\""
        lines << "#eval IO.println (#{probe.fetch('lean_code')})"
        lines << "#eval IO.println \"<<<END #{name}>>>\""
      end
      lines << ""
      lines.join("\n")
    end

    def parse_axioms_map(text)
      parsed = {}
      text.scan(/'([^']+)'\s+does not depend on any axioms/m) do |(name)|
        parsed[name] = []
      end
      text.scan(/'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/m) do |(name, list)|
        parsed[name] = list.split(",").map(&:strip).reject(&:empty?).sort
      end
      parsed
    end

    def parse_axiom_output(stdout, theorems)
      parsed_map = parse_axioms_map(stdout)
      axioms_by_theorem = {}
      missing = []
      unapproved = {}

      theorems.each do |name|
        unless parsed_map.key?(name)
          missing << name
          next
        end
        axioms = parsed_map[name]
        axioms_by_theorem[name] = axioms
        bad = axioms - ALLOWED_AXIOMS
        unapproved[name] = bad unless bad.empty?
      end

      ok = missing.empty? && unapproved.empty? && axioms_by_theorem.size == theorems.size
      {
        "status" => ok ? "proved" : "unknown",
        "theorem_count" => theorems.size,
        "verified_theorems" => axioms_by_theorem.size,
        "axioms_by_theorem" => axioms_by_theorem,
        "missing_theorems" => missing,
        "unapproved_axioms" => unapproved,
        "allowed_axioms" => ALLOWED_AXIOMS
      }
    end

    def run_axiom_audit(root, theorems)
      Dir.mktmpdir("cap_tail_total_e2e_axioms") do |dir|
        script = axiom_audit_script(theorems)
        audit_file = File.join(dir, "tail_total_e2e_axioms.lean")
        File.binwrite(audit_file, script)
        stdout, stderr, status = Open3.capture3("lake", "env", "lean", audit_file, chdir: root)
        unless status.success?
          return {
            "status" => "unknown",
            "reason" => "lean_axiom_check_failed",
            "exit_status" => status.exitstatus,
            "stderr" => stderr[0, 2000],
            "stdout" => stdout[0, 2000],
            "audit_sha256" => Digest::SHA256.hexdigest(script)
          }
        end
        result = parse_axiom_output(stdout, theorems)
        result["audit_sha256"] = Digest::SHA256.hexdigest(script)
        result
      end
    rescue SystemCallError => e
      { "status" => "unknown", "reason" => e.message }
    end

    def parse_emitted_probes(stdout)
      emitted = {}
      current = nil
      lines = stdout.gsub("\r\n", "\n").split("\n", -1)
      lines.each do |line|
        stripped = line.strip
        if (match = stripped.match(/\A<<<BEGIN (\w+)>>>\z/))
          current = match[1]
          emitted[current] = []
        elsif (match = stripped.match(/\A<<<END (\w+)>>>\z/))
          name = match[1]
          if current == name
            emitted[name] = emitted[name].join("\n")
            current = nil
          end
        elsif current
          emitted[current] << line
        end
      end
      emitted
    end

    def eval_runner_script
      <<~RUBY
        # frozen_string_literal: true
        require "json"

        runtime_path = ARGV.fetch(0)
        input_path = ARGV.fetch(1)
        require runtime_path
        probes = JSON.parse(File.read(input_path, encoding: "UTF-8"))

        class Sandbox
          def clean_binding
            binding
          end
        end

        def canonical(value)
          if defined?(Data) && value.is_a?(Data)
            {
              "__data__" => value.class.name,
              "fields" => LeanRuntime::DATA_DECONSTRUCT.bind_call(value).map { |item| canonical(item) }
            }
          elsif value.is_a?(Array)
            value.map { |item| canonical(item) }
          elsif value.is_a?(Hash)
            value.each_with_object({}) { |(key, item), out| out[key.to_s] = canonical(item) }
          else
            value
          end
        end

        results = {}
        probes.each do |probe|
          name = probe.fetch("name")
          begin
            bind = Sandbox.new.clean_binding
            value = eval(probe.fetch("emitted_ruby"), bind, "(probe \#{name} emitted)", 1)
            actual = canonical(value)
            expected = probe.fetch("expected")
            results[name] = {
              "eval_ok" => true,
              "actual" => actual,
              "expected" => expected,
              "matched" => actual == expected,
              "ruby_class" => value.class.name
            }
          rescue Exception => e
            results[name] = {
              "eval_ok" => false,
              "matched" => false,
              "error" => "\#{e.class}: \#{e.message}",
              "backtrace" => (e.backtrace || []).first(5)
            }
          end
        end

        puts JSON.generate({
          "ruby_version" => RUBY_VERSION,
          "ruby_engine" => RUBY_ENGINE,
          "ruby_description" => RUBY_DESCRIPTION,
          "runtime_loaded" => defined?(::LeanRuntime) && ::LeanRuntime::RUNTIME_VERSION == 3,
          "runtime_version" => (defined?(::LeanRuntime) ? ::LeanRuntime::RUNTIME_VERSION : nil),
          "results" => results
        })
      RUBY
    end

    def prism_parse(code, name)
      parsed = Prism.parse(code, filepath: "#{name}.rb")
      {
        "success" => parsed.success?,
        "errors" => parsed.errors.map(&:message),
        "version" => Prism::VERSION
      }
    rescue StandardError => e
      {
        "success" => false,
        "errors" => ["#{e.class}: #{e.message}"],
        "version" => (defined?(Prism::VERSION) ? Prism::VERSION : nil)
      }
    end

    def failed_runtime_probes(reason, extra = {})
      {
        "status" => "failed",
        "reason" => reason,
        "runtime" => RUBY_DESCRIPTION,
        "ruby_version" => RUBY_VERSION,
        "ruby_engine" => RUBY_ENGINE,
        "cruby_3_4_13" => RUBY_VERSION == "3.4.13" && RUBY_ENGINE == "ruby",
        "runtime_loaded" => false,
        "runtime_path" => RUNTIME_REL_PATH,
        "prism_version" => Prism::VERSION,
        "prism_parse_count" => 0,
        "prism_parsed_count" => 0,
        "prism_all_parsed" => false,
        "probe_count" => RUNTIME_PROBES.size,
        "verified_probes" => 0,
        "probes" => {}
      }.merge(extra)
    end

    def run_runtime_probes(root)
      Dir.mktmpdir("cap_tail_total_e2e_runtime") do |dir|
        script = runtime_script
        script_file = File.join(dir, "tail_total_e2e_runtime.lean")
        File.binwrite(script_file, script)
        stdout, stderr, status = Open3.capture3("lake", "env", "lean", script_file, chdir: root)
        unless status.success?
          return failed_runtime_probes(
            "lean_runtime_eval_failed",
            "exit_status" => status.exitstatus,
            "stderr" => stderr[0, 2000],
            "stdout" => stdout[0, 2000]
          )
        end

        emitted = parse_emitted_probes(stdout)
        prism_by_name = {}
        eval_input = []
        RUNTIME_PROBES.each do |probe|
          name = probe.fetch("name")
          ruby_code = emitted[name]
          if ruby_code.is_a?(String)
            prism_by_name[name] = prism_parse(ruby_code, name)
            eval_input << {
              "name" => name,
              "emitted_ruby" => ruby_code,
              "expected" => probe["expected"]
            }
          end
        end

        input_file = File.join(dir, "runtime_probes.json")
        runner_file = File.join(dir, "runtime_runner.rb")
        runtime_path = File.join(root, RUNTIME_REL_PATH)
        File.binwrite(input_file, JSON.generate(eval_input))
        File.binwrite(runner_file, eval_runner_script)
        eval_stdout, eval_stderr, eval_status =
          Open3.capture3(RbConfig.ruby, runner_file, runtime_path, input_file, chdir: root)
        unless eval_status.success?
          return failed_runtime_probes(
            "cruby_eval_failed",
            "exit_status" => eval_status.exitstatus,
            "stderr" => eval_stderr[0, 2000],
            "stdout" => eval_stdout[0, 2000]
          )
        end

        runner = JSON.parse(eval_stdout)
        eval_results = runner.fetch("results")
        probes = {}
        RUNTIME_PROBES.each do |probe|
          name = probe.fetch("name")
          ruby_code = emitted[name]
          unless ruby_code.is_a?(String)
            probes[name] = {
              "status" => "failed",
              "reason" => "missing_emitted_code",
              "emitted_ruby" => nil,
              "prism_parse_success" => false,
              "expected" => probe.fetch("expected"),
              "matched" => false
            }
            next
          end

          prism = prism_by_name.fetch(name)
          eval_result = eval_results[name]
          if !prism["success"]
            probes[name] = {
              "status" => "failed",
              "reason" => "prism_parse_failed",
              "emitted_ruby" => ruby_code,
              "prism_parse_success" => false,
              "prism_errors" => prism["errors"],
              "expected" => probe.fetch("expected"),
              "matched" => false
            }
            next
          end

          unless eval_result && eval_result["eval_ok"]
            probes[name] = {
              "status" => "failed",
              "emitted_ruby" => ruby_code,
              "prism_parse_success" => true,
              "expected" => probe.fetch("expected"),
              "actual" => eval_result && eval_result["actual"],
              "reason" => (eval_result && eval_result["error"]) || "missing_cruby_eval_result",
              "backtrace" => eval_result && eval_result["backtrace"],
              "matched" => false
            }
            next
          end

          matched = eval_result["matched"] == true
          probes[name] = {
            "status" => matched ? "verified" : "failed",
            "emitted_ruby" => ruby_code,
            "prism_parse_success" => true,
            "expected" => probe.fetch("expected"),
            "actual" => eval_result["actual"],
            "matched" => matched,
            "eval_ok" => true,
            "ruby_class" => eval_result["ruby_class"]
          }
          probes[name]["reason"] = "cruby_value_mismatch" unless matched
        end

        prism_count = prism_by_name.size
        prism_parsed_count = prism_by_name.values.count { |p| p["success"] == true }
        ruby_version = runner["ruby_version"]
        ruby_engine = runner["ruby_engine"]
        runtime_loaded = runner["runtime_loaded"] == true
        cruby_ok = ruby_version == "3.4.13" && ruby_engine == "ruby"
        ok = probes.size == RUNTIME_PROBES.size &&
             probes.values.all? { |p| p["status"] == "verified" } &&
             prism_count == RUNTIME_PROBES.size &&
             prism_parsed_count == RUNTIME_PROBES.size &&
             runtime_loaded && cruby_ok

        {
          "status" => ok ? "verified" : "failed",
          "runtime" => runner["ruby_description"] || RUBY_DESCRIPTION,
          "ruby_description" => runner["ruby_description"] || RUBY_DESCRIPTION,
          "ruby_version" => ruby_version,
          "ruby_engine" => ruby_engine,
          "cruby_3_4_13" => cruby_ok,
          "runtime_loaded" => runtime_loaded,
          "runtime_version" => runner["runtime_version"],
          "runtime_path" => RUNTIME_REL_PATH,
          "prism_version" => Prism::VERSION,
          "prism_parse_count" => prism_count,
          "prism_parsed_count" => prism_parsed_count,
          "prism_all_parsed" => prism_count == RUNTIME_PROBES.size && prism_parsed_count == prism_count,
          "probe_count" => RUNTIME_PROBES.size,
          "verified_probes" => probes.values.count { |p| p["status"] == "verified" },
          "probes" => probes
        }
      end
    rescue SystemCallError => e
      failed_runtime_probes("runtime_probe_system_error: #{e.message}")
    rescue JSON::ParserError => e
      failed_runtime_probes("runtime_probe_json_error: #{e.message}")
    end

    def audit(repo_root: nil, expr_path: nil, tail_path: nil, proofs_path: nil, run_runtime: true)
      root = File.expand_path(repo_root || self.repo_root)
      expr_file = expr_path || File.join(root, EXPR_REL_PATH)
      tail_file = tail_path || File.join(root, TAIL_REL_PATH)
      proofs_file = proofs_path || File.join(root, PROOFS_REL_PATH)

      missing_files = []
      missing_files << expr_file unless File.file?(expr_file)
      missing_files << tail_file unless File.file?(tail_file)
      missing_files << proofs_file unless File.file?(proofs_file)
      unless missing_files.empty?
        return {
          "schema_version" => 1,
          "work_id" => "W204",
          "status" => "failed",
          "normative_approved" => false,
          "reason" => "missing_lean_file",
          "missing_files" => missing_files,
          "partial_count_in_expr_lean" => nil,
          "partial_count_in_tail_lean" => nil,
          "total_partial_count" => nil,
          "forbidden_tokens" => [],
          "core_theorems" => CORE_THEOREMS,
          "runtime" => RUBY_DESCRIPTION,
          "ruby_version" => RUBY_VERSION,
          "ruby_engine" => RUBY_ENGINE,
          "prism_version" => Prism::VERSION
        }.merge(boundary_fields)
      end

      expr_source = File.read(expr_file, encoding: "UTF-8")
      tail_source = File.read(tail_file, encoding: "UTF-8")
      proofs_source = File.read(proofs_file, encoding: "UTF-8")

      partial_expr = strip_lean_comments(expr_source).scan(PARTIAL_PATTERN).length
      partial_tail = strip_lean_comments(tail_source).scan(PARTIAL_PATTERN).length
      total_partial = partial_expr + partial_tail
      forbidden = forbidden_token_hits(File.basename(proofs_file), proofs_source)
      static_ok = total_partial.zero? && forbidden.empty?

      report = {
        "schema_version" => 1,
        "work_id" => "W204",
        "status" => "failed",
        "normative_approved" => false,
        "runtime" => RUBY_DESCRIPTION,
        "ruby_description" => RUBY_DESCRIPTION,
        "ruby_version" => RUBY_VERSION,
        "ruby_engine" => RUBY_ENGINE,
        "prism_version" => Prism::VERSION,
        "repo_root" => root,
        "expr_path" => expr_file,
        "tail_path" => tail_file,
        "proofs_path" => proofs_file,
        "runtime_path" => File.join(root, RUNTIME_REL_PATH),
        "expr_sha256" => Digest::SHA256.hexdigest(expr_source),
        "tail_sha256" => Digest::SHA256.hexdigest(tail_source),
        "proofs_sha256" => Digest::SHA256.hexdigest(proofs_source),
        "partial_count_in_expr_lean" => partial_expr,
        "partial_count_in_tail_lean" => partial_tail,
        "total_partial_count" => total_partial,
        "forbidden_tokens" => forbidden,
        "core_theorems" => CORE_THEOREMS,
        "core_theorem_count" => CORE_THEOREMS.size,
        "runtime_checked" => run_runtime
      }.merge(boundary_fields)

      unless static_ok
        report["reason"] = if partial_expr.positive?
                             "partial_in_expr_lean"
                           elsif partial_tail.positive?
                             "partial_in_tail_lean"
                           else
                             "forbidden_lean_token"
                           end
        report["axiom_audit"] = { "status" => "skipped_static_check_failed", "theorems" => {} }
        report["axioms_by_theorem"] = {}
        report["runtime_probes"] = {
          "status" => "skipped_static_check_failed",
          "probes" => {},
          "probe_count" => RUNTIME_PROBES.size
        }
        report["prism_parse"] = { "status" => "skipped_static_check_failed", "parsed_count" => 0 }
        report["status"] = "rejected"
        return report
      end

      axiom_audit = run_axiom_audit(root, CORE_THEOREMS)
      runtime_probes = if run_runtime
                         run_runtime_probes(root)
                       else
                         {
                           "status" => "skipped",
                           "probes" => {},
                           "probe_count" => RUNTIME_PROBES.size
                         }
                       end

      axioms_ok = axiom_audit["status"] == "proved" &&
                  axiom_audit["verified_theorems"] == CORE_THEOREMS.size &&
                  axiom_audit["missing_theorems"].empty? &&
                  axiom_audit["unapproved_axioms"].empty?
      runtime_ok = !run_runtime || runtime_probes["status"] == "verified"

      report["axiom_audit"] = axiom_audit
      report["axioms_by_theorem"] = axiom_audit["axioms_by_theorem"] || {}
      report["runtime_probes"] = runtime_probes
      report["prism_parse"] = if run_runtime
                                {
                                  "status" => runtime_probes["prism_all_parsed"] == true ? "verified" : "failed",
                                  "version" => Prism::VERSION,
                                  "parsed_count" => runtime_probes["prism_parsed_count"],
                                  "probe_count" => runtime_probes["prism_parse_count"],
                                  "all_parsed" => runtime_probes["prism_all_parsed"] == true
                                }
                              else
                                { "status" => "skipped", "version" => Prism::VERSION, "parsed_count" => 0 }
                              end
      report["status"] = (static_ok && axioms_ok && runtime_ok) ? "verified" : "failed"
      report["reason"] = "axiom_audit_failed" unless axioms_ok
      report["reason"] = "runtime_probe_failed" if axioms_ok && !runtime_ok
      report
    rescue StandardError => e
      {
        "schema_version" => 1,
        "work_id" => "W204",
        "status" => "failed",
        "normative_approved" => false,
        "reason" => "audit_error: #{e.class}: #{e.message}",
        "partial_count_in_expr_lean" => nil,
        "partial_count_in_tail_lean" => nil,
        "total_partial_count" => nil,
        "forbidden_tokens" => [],
        "core_theorems" => CORE_THEOREMS,
        "runtime" => RUBY_DESCRIPTION,
        "ruby_version" => RUBY_VERSION,
        "ruby_engine" => RUBY_ENGINE,
        "prism_version" => (defined?(Prism::VERSION) ? Prism::VERSION : nil)
      }.merge(boundary_fields)
    end

    def cli(argv)
      return 2 unless argv.length <= 1

      output_dir = argv[0]
      report = audit

      unless output_dir.nil? || output_dir.empty?
        FileUtils.mkdir_p(output_dir)
        File.binwrite(File.join(output_dir, "tail_total_e2e_audit.json"), JSON.pretty_generate(report))
      end

      puts JSON.generate(report)
      report["status"] == "verified" ? 0 : 1
    end
  end
end
