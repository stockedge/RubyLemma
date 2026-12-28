# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "prism"
require "rbconfig"
require "tmpdir"

module RailsFormal
  # W211: Audit for zero `partial` and zero forbidden proof tokens across the
  # entire `LeanRuby/Emit/` directory, direct kernel proofs in
  # `LeanRuby.Emit.EmitterTotal`, and live Prism + CRuby 3.4.13 probes over
  # programs emitted by production `LeanRuby.Emit.printProgram?` (including
  # scalar/container guards, recursive ADT `GUARD_SCHEMA`, and defect rejection).
  module CapEmitZeroPartial
    module_function

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    FORBIDDEN_LEAN_PATTERN = /\b(sorry|admit|axiom|native_decide|partial|unsafe|implemented_by|extern)\b/.freeze
    PARTIAL_PATTERN = /\bpartial\b/.freeze

    EMIT_DIR_REL_PATH = "LeanRuby/Emit"
    ADT_REL_PATH = "LeanRuby/Emit/Adt.lean"
    PROGRAM_REL_PATH = "LeanRuby/Emit/Program.lean"
    PROOFS_REL_PATH = "LeanRuby/Emit/EmitterTotalProofs.lean"
    RUNTIME_REL_PATH = "LeanRuby/Emit/lean_runtime.rb"

    CORE_THEOREMS = %w[
      LeanRuby.Emit.EmitterTotal.printTypeGuard_scalars_exact
      LeanRuby.Emit.EmitterTotal.printTypeGuard_list_option_prod_exact
      LeanRuby.Emit.EmitterTotal.adtsReachableFrom_zero_fuel_and_empty_exact
      LeanRuby.Emit.EmitterTotal.findDefect_unbound_var_rejected
      LeanRuby.Emit.EmitterTotal.findDefect_prim_arity_mismatch_rejected
      LeanRuby.Emit.EmitterTotal.printProgram_valid_ok_and_invalid_error
    ].freeze

    UNKNOWN_BOUNDARIES = {
      "full_arbitrary_ruby_grammar_roundtrip" => "unknown",
      "unbounded_recursion_termination" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    LEAN_PRELUDE = <<~'LEAN'
      def expectOkRuby (res : Except String String) : String :=
        match res with
        | .ok ruby => ruby
        | .error msg => s!"raise \"EMIT_ERROR: {msg}\""

      def emitGuardListNat : String :=
        let prog : RProgram :=
          { adts := [],
            decls :=
              [{ name := "count_nats",
                 params := [Param.mk "xs" (.list .nat)],
                 retTy := .nat,
                 body := .prim .arrayLen [.var "xs"] }] }
        let opts : EmitOptions :=
          { moduleName := some "GuardListNat",
            preserveModuleName := true,
            requireRuntime := false,
            enforceInputTypes := true }
        let ruby := expectOkRuby (LeanRuby.Emit.printProgram? prog opts)
        ruby ++ "\n" ++
          "ok_val = GuardListNat.count_nats([0, 1, 42])\n" ++
          "bad_neg = begin; GuardListNat.count_nats([1, -2, 3]); 'UNEXPECTED'; rescue ArgumentError; 'ArgumentError'; end\n" ++
          "bad_type = begin; GuardListNat.count_nats('not_list'); 'UNEXPECTED'; rescue ArgumentError; 'ArgumentError'; end\n" ++
          "[ok_val, bad_neg, bad_type]"

      def emitGuardOptionInt : String :=
        let prog : RProgram :=
          { adts := [],
            decls :=
              [{ name := "bump_opt",
                 params := [Param.mk "x" (.option .int)],
                 retTy := .int,
                 body := RExpr.caseIn (.var "x")
                   [CaseArm.mk "Option.none" [] (RExpr.litInt 0),
                    CaseArm.mk "Option.some" ["v"] (.prim .add [.var "v", RExpr.litInt 10])]
                   none }] }
        let opts : EmitOptions :=
          { moduleName := some "GuardOptionInt",
            preserveModuleName := true,
            requireRuntime := false,
            enforceInputTypes := true }
        let ruby := expectOkRuby (LeanRuby.Emit.printProgram? prog opts)
        ruby ++ "\n" ++
          "ok_nil = GuardOptionInt.bump_opt(nil)\n" ++
          "ok_none = GuardOptionInt.bump_opt(LeanRuntime::Option::None.new)\n" ++
          "ok_some = GuardOptionInt.bump_opt(LeanRuntime::Option::Some.new(value: -3))\n" ++
          "bad_inner = begin; GuardOptionInt.bump_opt(LeanRuntime::Option::Some.new(value: 'bad')); 'UNEXPECTED'; rescue ArgumentError; 'ArgumentError'; end\n" ++
          "bad_outer = begin; GuardOptionInt.bump_opt(99); 'UNEXPECTED'; rescue ArgumentError; 'ArgumentError'; end\n" ++
          "[ok_nil, ok_none, ok_some, bad_inner, bad_outer]"

      def emitGuardProdNatBool : String :=
        let prog : RProgram :=
          { adts := [],
            decls :=
              [{ name := "pick_pair",
                 params := [Param.mk "p" (.prod .nat .bool)],
                 retTy := .nat,
                 body := RExpr.caseIn (.var "p")
                   [CaseArm.mk "Prod.mk" ["a", "b"]
                     (RExpr.caseIn (.var "b")
                       [CaseArm.mk "Bool.true" [] (.prim .add [.var "a", RExpr.litInt 1]),
                        CaseArm.mk "Bool.false" [] (.var "a")]
                       none)]
                   none }] }
        let opts : EmitOptions :=
          { moduleName := some "GuardProdNatBool",
            preserveModuleName := true,
            requireRuntime := false,
            enforceInputTypes := true }
        let ruby := expectOkRuby (LeanRuby.Emit.printProgram? prog opts)
        ruby ++ "\n" ++
          "ok_t = GuardProdNatBool.pick_pair(LeanRuntime::Prod.new(10, true))\n" ++
          "ok_f = GuardProdNatBool.pick_pair(LeanRuntime::Prod.new(10, false))\n" ++
          "bad_fst = begin; GuardProdNatBool.pick_pair(LeanRuntime::Prod.new(-1, true)); 'UNEXPECTED'; rescue ArgumentError; 'ArgumentError'; end\n" ++
          "bad_snd = begin; GuardProdNatBool.pick_pair(LeanRuntime::Prod.new(10, 'yes')); 'UNEXPECTED'; rescue ArgumentError; 'ArgumentError'; end\n" ++
          "[ok_t, ok_f, bad_fst, bad_snd]"

      def emitGuardRecursiveExprTree : String :=
        let exprTreeAdt : AdtInfo :=
          { name := "ExprTree",
            isStruct := false,
            ctors :=
              [{ name := "ExprTree.lit",
                 fields := [FieldInfo.mk "val" .nat] },
               { name := "ExprTree.add",
                 fields := [FieldInfo.mk "left" (.adt "ExprTree"), FieldInfo.mk "right" (.adt "ExprTree")] }] }
        let evalTree : RMethod :=
          { name := "eval_tree",
            params := [Param.mk "t" (.adt "ExprTree")],
            retTy := .nat,
            body := RExpr.caseIn (.var "t")
              [CaseArm.mk "ExprTree.lit" ["v"] (.var "v"),
               CaseArm.mk "ExprTree.add" ["l", "r"]
                 (.prim .add [RExpr.send "eval_tree" [.var "l"], RExpr.send "eval_tree" [.var "r"]])]
              none }
        let prog : RProgram := { adts := [exprTreeAdt], decls := [evalTree] }
        let opts : EmitOptions :=
          { moduleName := some "GuardExprTree",
            preserveModuleName := true,
            requireRuntime := false,
            enforceInputTypes := true }
        let ruby := expectOkRuby (LeanRuby.Emit.printProgram? prog opts)
        ruby ++ "\n" ++
          "t_ok = GuardExprTree::ExprTree::Add.new(GuardExprTree::ExprTree::Lit.new(10), GuardExprTree::ExprTree::Add.new(GuardExprTree::ExprTree::Lit.new(20), GuardExprTree::ExprTree::Lit.new(12)))\n" ++
          "ok_val = GuardExprTree.eval_tree(t_ok)\n" ++
          "t_bad_leaf = GuardExprTree::ExprTree::Add.new(GuardExprTree::ExprTree::Lit.new(1), GuardExprTree::ExprTree::Lit.new(-5))\n" ++
          "bad_leaf = begin; GuardExprTree.eval_tree(t_bad_leaf); 'UNEXPECTED'; rescue ArgumentError; 'ArgumentError'; end\n" ++
          "bad_root = begin; GuardExprTree.eval_tree('not_a_tree'); 'UNEXPECTED'; rescue ArgumentError; 'ArgumentError'; end\n" ++
          "[ok_val, bad_leaf, bad_root]"

      def emitPrintProgramRejectsDefects : String :=
        let resUnbound := LeanRuby.Emit.printProgram?
          LeanRuby.Emit.EmitterTotal.invalidUnboundVarProgram {}
        let resBadMod := LeanRuby.Emit.printProgram?
          LeanRuby.Emit.EmitterTotal.validSampleProgram
          { moduleName := some "A:B", preserveModuleName := true }
        let tag1 := match resUnbound with
          | .error msg => s!"'error:' + {repr msg}"
          | .ok _ => "'unexpected_ok'"
        let tag2 := match resBadMod with
          | .error msg => s!"'error:' + {repr msg}"
          | .ok _ => "'unexpected_ok'"
        s!"[{tag1}, {tag2}]"
    LEAN

    RUNTIME_PROBES = [
      {
        "name" => "guard_list_nat",
        "lean_code" => "emitGuardListNat",
        "expected" => [3, "ArgumentError", "ArgumentError"]
      },
      {
        "name" => "guard_option_int",
        "lean_code" => "emitGuardOptionInt",
        "expected" => [0, 0, 7, "ArgumentError", "ArgumentError"]
      },
      {
        "name" => "guard_prod_nat_bool",
        "lean_code" => "emitGuardProdNatBool",
        "expected" => [11, 10, "ArgumentError", "ArgumentError"]
      },
      {
        "name" => "guard_recursive_expr_tree",
        "lean_code" => "emitGuardRecursiveExprTree",
        "expected" => [42, "ArgumentError", "ArgumentError"]
      },
      {
        "name" => "print_program_rejects_defects",
        "lean_code" => "emitPrintProgramRejectsDefects",
        "expected" => [
          "error:bad: unbound variable `missing`",
          "error:invalid Ruby module name `A:B` (expected e.g. `Payroll` or `Outer::Inner`)"
        ]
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

    # Strips Lean block comments `/- ... -/` (including nested block comments)
    # and line comments `-- ...` while respecting string literals and preserving
    # newlines so reported line numbers remain exact.
    def strip_lean_comments(source)
      out = +""
      i = 0
      len = source.length
      block_depth = 0
      in_string = false
      escaped = false

      while i < len
        ch = source[i]
        nxt = (i + 1 < len) ? source[i + 1] : nil

        if block_depth > 0
          if ch == "/" && nxt == "-"
            block_depth += 1
            out << "  "
            i += 2
          elsif ch == "-" && nxt == "/"
            block_depth -= 1
            out << "  "
            i += 2
          else
            out << (ch == "\n" ? "\n" : " ")
            i += 1
          end
        elsif in_string
          out << ch
          if escaped
            escaped = false
          elsif ch == "\\"
            escaped = true
          elsif ch == "\""
            in_string = false
          end
          i += 1
        elsif ch == "\""
          in_string = true
          out << ch
          i += 1
        elsif ch == "/" && nxt == "-"
          block_depth = 1
          out << "  "
          i += 2
        elsif ch == "-" && nxt == "-"
          while i < len && source[i] != "\n"
            out << " "
            i += 1
          end
        else
          out << ch
          i += 1
        end
      end

      out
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
      imports = ["import LeanRuby.Emit.EmitterTotalProofs", ""]
      prints = theorems.map { |name| "#print axioms #{name}" }
      (imports + prints + [""]).join("\n")
    end

    def runtime_script
      lines = []
      lines << "import LeanRuby.Emit.EmitterTotalProofs"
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
      Dir.mktmpdir("cap_emit_zero_partial_axioms") do |dir|
        script = axiom_audit_script(theorems)
        audit_file = File.join(dir, "emit_zero_partial_axioms.lean")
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
      Dir.mktmpdir("cap_emit_zero_partial_runtime") do |dir|
        script = runtime_script
        script_file = File.join(dir, "emit_zero_partial_runtime.lean")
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

    def collect_emit_files(emit_dir, overrides = {})
      files = {}
      Dir.glob(File.join(emit_dir, "**", "*.lean")).sort.each do |abs_path|
        rel = abs_path.delete_prefix("#{emit_dir}/")
        files[rel] = abs_path
      end
      overrides.each do |rel, override_path|
        next if override_path.nil?

        files[rel] = override_path
      end
      files.sort.to_h
    end

    def audit(repo_root: nil, emit_dir: nil, adt_path: nil, program_path: nil, proofs_path: nil, run_runtime: true)
      root = File.expand_path(repo_root || self.repo_root)
      emit_root = File.expand_path(emit_dir || File.join(root, EMIT_DIR_REL_PATH))
      adt_file = adt_path || File.join(emit_root, "Adt.lean")
      program_file = program_path || File.join(emit_root, "Program.lean")
      proofs_file = proofs_path || File.join(emit_root, "EmitterTotalProofs.lean")

      missing_files = []
      missing_files << emit_root unless File.directory?(emit_root)
      missing_files << adt_file unless File.file?(adt_file)
      missing_files << program_file unless File.file?(program_file)
      missing_files << proofs_file unless File.file?(proofs_file)
      unless missing_files.empty?
        return {
          "schema_version" => 1,
          "work_id" => "W211",
          "status" => "failed",
          "normative_approved" => false,
          "reason" => "missing_lean_file",
          "missing_files" => missing_files,
          "emit_file_count" => 0,
          "emit_files_scanned" => [],
          "partial_count_in_adt_lean" => nil,
          "partial_count_in_program_lean" => nil,
          "partial_counts_by_file" => {},
          "total_partial_count" => nil,
          "forbidden_tokens" => [],
          "core_theorems" => CORE_THEOREMS,
          "runtime" => RUBY_DESCRIPTION,
          "ruby_version" => RUBY_VERSION,
          "ruby_engine" => RUBY_ENGINE,
          "prism_version" => Prism::VERSION
        }.merge(boundary_fields)
      end

      overrides = {
        "Adt.lean" => adt_file,
        "Program.lean" => program_file,
        "EmitterTotalProofs.lean" => proofs_file
      }
      emit_files = collect_emit_files(emit_root, overrides)

      partial_counts_by_file = {}
      forbidden_tokens_by_file = {}
      all_forbidden = []
      sha256_by_file = {}

      emit_files.each do |rel, abs_path|
        source = File.read(abs_path, encoding: "UTF-8")
        sha256_by_file[rel] = Digest::SHA256.hexdigest(source)
        stripped = strip_lean_comments(source)
        partial_counts_by_file[rel] = stripped.scan(PARTIAL_PATTERN).length
        hits = forbidden_token_hits(rel, source)
        forbidden_tokens_by_file[rel] = hits unless hits.empty?
        all_forbidden.concat(hits)
      end

      partial_adt = partial_counts_by_file.fetch("Adt.lean")
      partial_program = partial_counts_by_file.fetch("Program.lean")
      total_partial = partial_counts_by_file.values.sum
      static_ok = !emit_files.empty? && total_partial.zero? && all_forbidden.empty?

      report = {
        "schema_version" => 1,
        "work_id" => "W211",
        "status" => "failed",
        "normative_approved" => false,
        "runtime" => RUBY_DESCRIPTION,
        "ruby_description" => RUBY_DESCRIPTION,
        "ruby_version" => RUBY_VERSION,
        "ruby_engine" => RUBY_ENGINE,
        "prism_version" => Prism::VERSION,
        "repo_root" => root,
        "emit_dir" => emit_root,
        "adt_path" => adt_file,
        "program_path" => program_file,
        "proofs_path" => proofs_file,
        "runtime_path" => File.join(root, RUNTIME_REL_PATH),
        "emit_file_count" => emit_files.size,
        "emit_files_scanned" => emit_files.keys,
        "sha256_by_file" => sha256_by_file,
        "adt_sha256" => sha256_by_file["Adt.lean"],
        "program_sha256" => sha256_by_file["Program.lean"],
        "proofs_sha256" => sha256_by_file["EmitterTotalProofs.lean"],
        "partial_count_in_adt_lean" => partial_adt,
        "partial_count_in_program_lean" => partial_program,
        "partial_counts_by_file" => partial_counts_by_file,
        "total_partial_count" => total_partial,
        "forbidden_tokens" => all_forbidden,
        "forbidden_tokens_by_file" => forbidden_tokens_by_file,
        "core_theorems" => CORE_THEOREMS,
        "core_theorem_count" => CORE_THEOREMS.size,
        "runtime_checked" => run_runtime
      }.merge(boundary_fields)

      unless static_ok
        report["reason"] = if partial_adt.positive?
                             "partial_in_adt_lean"
                           elsif partial_program.positive?
                             "partial_in_program_lean"
                           elsif total_partial.positive?
                             "partial_in_emit_dir"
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
        "work_id" => "W211",
        "status" => "failed",
        "normative_approved" => false,
        "reason" => "audit_error: #{e.class}: #{e.message}",
        "emit_file_count" => 0,
        "emit_files_scanned" => [],
        "partial_count_in_adt_lean" => nil,
        "partial_count_in_program_lean" => nil,
        "partial_counts_by_file" => {},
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
        File.binwrite(File.join(output_dir, "emit_zero_partial_audit.json"), JSON.pretty_generate(report))
      end

      puts JSON.generate(report)
      report["status"] == "verified" ? 0 : 1
    end
  end
end
