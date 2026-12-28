# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "prism"
require "rbconfig"
require "tmpdir"
require_relative "gen05"

module RailsFormal
  # W193: Audit for the full expression printer and module emission.
  #
  # Checks static proof hygiene, runs one batched Lean kernel axiom audit over
  # all 7 `LeanRuby.Emit.FullPrintExpr` theorems, then evaluates live Ruby
  # emitted by the production `LeanRuby.Emit.printExpr` and
  # `LeanRuby.Emit.printProgramUnchecked` definitions. Every emitted snippet
  # is parsed by live Prism and executed on live CRuby 3.4.13 with the real
  # `LeanRuby/Emit/lean_runtime.rb` loaded.
  module CapFullPrintExpr
    module_function

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    FORBIDDEN_LEAN_PATTERN = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/.freeze
    PARTIAL_PATTERN = /\bpartial\b/.freeze

    EXPR_REL_PATH = "LeanRuby/Emit/Expr.lean"
    PROOFS_REL_PATH = "LeanRuby/Emit/FullPrintExprProofs.lean"
    RUNTIME_REL_PATH = "LeanRuby/Emit/lean_runtime.rb"

    CORE_THEOREMS = %w[
      LeanRuby.Emit.FullPrintExpr.printExpr_comparisons_and_logic_exact
      LeanRuby.Emit.FullPrintExpr.printExpr_string_and_option_prims_exact
      LeanRuby.Emit.FullPrintExpr.printExpr_arrayCons_owned_vs_unowned
      LeanRuby.Emit.FullPrintExpr.printExpr_dataNew_and_dataField_exact
      LeanRuby.Emit.FullPrintExpr.printExpr_send_and_general_caseIn_exact
      LeanRuby.Emit.FullPrintExpr.bindLocal_fresh_no_collision
      LeanRuby.Emit.FullPrintExpr.printProgram_emits_module_and_def
    ].freeze

    UNKNOWN_BOUNDARIES = {
      "full_arbitrary_ruby_grammar_roundtrip" => "unknown",
      "full_cruby_c_vm_equivalence" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    LEAN_PRELUDE = <<~LEAN
      def baseCtx : PrintCtx :=
        { adts := [],
          adtConsts := ({} : Std.HashMap String String),
          ctorConsts := ({} : Std.HashMap String String),
          adtGuards := ({} : Std.HashMap String String),
          methodNames := ({} : Std.HashMap String String),
          locals := ({} : Std.HashMap String String),
          usedLocals := ({} : Std.HashSet String),
          ownedAccs := ({} : Std.HashSet String) }

      def ctxAB : PrintCtx :=
        { baseCtx with
            locals := ((({} : Std.HashMap String String).insert "a" "a").insert "b" "b") }

      def ctxXS : PrintCtx :=
        { baseCtx with
            locals := (({} : Std.HashMap String String).insert "xs" "xs") }

      def ctxXSOwned : PrintCtx :=
        { ctxXS with ownedAccs := Std.HashSet.ofList ["xs"] }

      def colorAdt : AdtInfo :=
        { name := "Color", isStruct := false,
          ctors := [
            { name := "Color.red", fields := [] },
            { name := "Color.rgb", fields := [
                { name := "r", ty := .nat },
                { name := "g", ty := .nat },
                { name := "b", ty := .nat } ] } ] }

      def ctxColor : PrintCtx :=
        { baseCtx with
            adts := [colorAdt],
            locals := (({} : Std.HashMap String String).insert "c" "c") }

      def printProg : RProgram :=
        { adts := [],
          decls := [
            { name := "answer", params := [], retTy := .nat, body := RExpr.litInt 42 } ] }
    LEAN

    COLOR_SETUP = <<~RUBY
      module Color
        Red = Data.define
        Rgb = Data.define(:r, :g, :b)
      end
    RUBY

    RUNTIME_PROBES = [
      {
        "name" => "lt",
        "lean_code" => 'LeanRuby.Emit.printExpr ctxAB (.prim .lt [.var "a", .var "b"]) false',
        "setup" => "a = 1\nb = 2\n",
        "expected" => true
      },
      {
        "name" => "le",
        "lean_code" => 'LeanRuby.Emit.printExpr ctxAB (.prim .le [.var "a", .var "b"]) false',
        "setup" => "a = 2\nb = 2\n",
        "expected" => true
      },
      {
        "name" => "eq",
        "lean_code" => 'LeanRuby.Emit.printExpr ctxAB (.prim .eq [.var "a", .var "b"]) false',
        "setup" => "a = 5\nb = 5\n",
        "expected" => true
      },
      {
        "name" => "bool_not",
        "lean_code" => 'LeanRuby.Emit.printExpr ctxAB (.prim .boolNot [.var "a"]) false',
        "setup" => "a = false\n",
        "expected" => true
      },
      {
        "name" => "bool_and",
        "lean_code" => 'LeanRuby.Emit.printExpr ctxAB (.prim .boolAnd [.var "a", .var "b"]) false',
        "setup" => "a = true\nb = false\n",
        "expected" => false
      },
      {
        "name" => "bool_or",
        "lean_code" => 'LeanRuby.Emit.printExpr ctxAB (.prim .boolOr [.var "a", .var "b"]) false',
        "setup" => "a = false\nb = true\n",
        "expected" => true
      },
      {
        "name" => "str_append",
        "lean_code" => 'LeanRuby.Emit.printExpr baseCtx (.prim .strAppend [RExpr.litStr "ab", RExpr.litStr "cd"]) false',
        "setup" => "",
        "expected" => "abcd"
      },
      {
        "name" => "str_len",
        "lean_code" => 'LeanRuby.Emit.printExpr baseCtx (.prim .strLen [RExpr.litStr "abcd"]) false',
        "setup" => "",
        "expected" => 4
      },
      {
        "name" => "str_contains",
        "lean_code" => 'LeanRuby.Emit.printExpr baseCtx (.prim .strContains [RExpr.litStr "abcdef", RExpr.litStr "cde"]) false',
        "setup" => "",
        "expected" => true
      },
      {
        "name" => "array_cons_unowned",
        "lean_code" => 'LeanRuby.Emit.printExpr ctxXS (.prim .arrayCons [RExpr.litInt 1, .var "xs"]) false',
        "setup" => "xs = [2, 3]\n",
        "expected" => [1, 2, 3]
      },
      {
        "name" => "array_cons_owned",
        "lean_code" => 'LeanRuby.Emit.printExpr ctxXSOwned (.prim .arrayCons [RExpr.litInt 1, .var "xs"]) false',
        "setup" => "xs = [2, 3]\n",
        "expected" => [1, 2, 3]
      },
      {
        "name" => "prod_new",
        "lean_code" => 'LeanRuby.Emit.printExpr baseCtx (RExpr.dataNew "Prod" "Prod.mk" [RExpr.litInt 1, RExpr.litStr "two"]) false',
        "setup" => "",
        "expected" => { "__data__" => "LeanRuntime::Prod", "fields" => [1, "two"] }
      },
      {
        "name" => "data_field",
        "lean_code" => 'LeanRuby.Emit.printExpr baseCtx (RExpr.dataField 1 (RExpr.dataNew "Prod" "Prod.mk" [RExpr.litInt 1, RExpr.litStr "two"])) false',
        "setup" => "",
        "expected" => "two"
      },
      {
        "name" => "general_adt_case_in",
        "lean_code" => 'LeanRuby.Emit.printExpr ctxColor (RExpr.caseIn (.var "c") [CaseArm.mk "Color.red" [] (RExpr.litStr "red"), CaseArm.mk "Color.rgb" ["r", "g", "b"] (.var "r")] none) false',
        "setup" => "#{COLOR_SETUP}c = Color::Rgb.new(5, 6, 7)\n",
        "expected" => 5
      },
      {
        "name" => "send",
        "lean_code" => 'LeanRuby.Emit.printExpr baseCtx (RExpr.send "add" [RExpr.litInt 1, RExpr.litInt 2]) false',
        "setup" => "define_singleton_method(:_impl_add) { |x, y| x + y }\n",
        "expected" => 3
      },
      {
        "name" => "print_program_module",
        "lean_code" => 'LeanRuby.Emit.printProgramUnchecked printProg { moduleName := some "FullPrintDemo", preserveModuleName := true, requireRuntime := false, inlineRuntime := false, enforceInputTypes := false, erasedTheorems := [], unverifiedTheorems := [] }',
        "setup" => "",
        "post_eval" => "FullPrintDemo.answer",
        "expected" => 42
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
      imports = ["import LeanRuby.Emit.FullPrintExprProofs", ""]
      prints = theorems.map { |name| "#print axioms #{name}" }
      (imports + prints + [""]).join("\n")
    end

    def runtime_script
      lines = []
      lines << "import LeanRuby.Emit.FullPrintExprProofs"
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

    def parse_axiom_output(stdout, theorems)
      axioms_by_theorem = {}
      missing = []
      unapproved = {}

      theorems.each do |name|
        parsed = Gen05.parse_axioms(stdout, name)
        if parsed.nil?
          missing << name
          next
        end
        axioms_by_theorem[name] = parsed
        bad = parsed - ALLOWED_AXIOMS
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
      Dir.mktmpdir("cap_full_print_expr_axioms") do |dir|
        script = axiom_audit_script(theorems)
        audit_file = File.join(dir, "full_print_expr_axioms.lean")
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
            setup = probe["setup"]
            unless setup.nil? || setup.empty?
              eval(setup, bind, "(probe \#{name} setup)", 1)
            end
            value = eval(probe.fetch("emitted_ruby"), bind, "(probe \#{name} emitted)", 1)
            post = probe["post_eval"]
            unless post.nil? || post.empty?
              value = eval(post, bind, "(probe \#{name} post)", 1)
            end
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
      Dir.mktmpdir("cap_full_print_expr_runtime") do |dir|
        script = runtime_script
        script_file = File.join(dir, "full_print_expr_runtime.lean")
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
              "setup" => probe["setup"],
              "post_eval" => probe["post_eval"],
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
              "reason" => eval_result && eval_result["error"] || "missing_cruby_eval_result",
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

    def audit(repo_root: nil, expr_path: nil, proofs_path: nil, run_runtime: true)
      root = File.expand_path(repo_root || self.repo_root)
      expr_file = expr_path || File.join(root, EXPR_REL_PATH)
      proofs_file = proofs_path || File.join(root, PROOFS_REL_PATH)

      missing_files = []
      missing_files << expr_file unless File.file?(expr_file)
      missing_files << proofs_file unless File.file?(proofs_file)
      unless missing_files.empty?
        return {
          "schema_version" => 1,
          "work_id" => "W193",
          "status" => "failed",
          "reason" => "missing_lean_file",
          "missing_files" => missing_files,
          "partial_count_in_expr_lean" => nil,
          "forbidden_tokens" => [],
          "core_theorems" => CORE_THEOREMS,
          "runtime" => RUBY_DESCRIPTION,
          "ruby_version" => RUBY_VERSION,
          "ruby_engine" => RUBY_ENGINE,
          "prism_version" => Prism::VERSION
        }.merge(boundary_fields)
      end

      expr_source = File.read(expr_file, encoding: "UTF-8")
      proofs_source = File.read(proofs_file, encoding: "UTF-8")

      stripped_expr = strip_lean_comments(expr_source)
      partial_count = stripped_expr.scan(PARTIAL_PATTERN).length
      forbidden = forbidden_token_hits(File.basename(expr_file), expr_source) +
                  forbidden_token_hits(File.basename(proofs_file), proofs_source)
      static_ok = partial_count.zero? && forbidden.empty?

      report = {
        "schema_version" => 1,
        "work_id" => "W193",
        "status" => "failed",
        "normative_approved" => false,
        "runtime" => RUBY_DESCRIPTION,
        "ruby_description" => RUBY_DESCRIPTION,
        "ruby_version" => RUBY_VERSION,
        "ruby_engine" => RUBY_ENGINE,
        "prism_version" => Prism::VERSION,
        "repo_root" => root,
        "expr_path" => expr_file,
        "proofs_path" => proofs_file,
        "runtime_path" => File.join(root, RUNTIME_REL_PATH),
        "expr_sha256" => Digest::SHA256.hexdigest(expr_source),
        "proofs_sha256" => Digest::SHA256.hexdigest(proofs_source),
        "partial_count_in_expr_lean" => partial_count,
        "forbidden_tokens" => forbidden,
        "core_theorems" => CORE_THEOREMS,
        "core_theorem_count" => CORE_THEOREMS.size,
        "runtime_checked" => run_runtime
      }.merge(boundary_fields)

      unless static_ok
        report["reason"] = partial_count.positive? ? "partial_in_expr_lean" : "forbidden_lean_token"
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
        "work_id" => "W193",
        "status" => "failed",
        "reason" => "audit_error: #{e.class}: #{e.message}",
        "partial_count_in_expr_lean" => nil,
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
        File.binwrite(File.join(output_dir, "full_print_expr_audit.json"), JSON.pretty_generate(report))
      end

      puts JSON.generate(report)
      report["status"] == "verified" ? 0 : 1
    end
  end
end
