# frozen_string_literal: true
require "digest"
require "fileutils"
require "json"
require "open3"
require "tmpdir"
require_relative "gen05"

module RailsFormal
  # W182: Audit for the totalized production expression printer
  # `LeanRuby.Emit.printExpr` and its 10 direct kernel theorems in
  # `LeanRuby.Emit.TotalPrintExpr`.
  module CapTotalPrintExpr
    module_function

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    FORBIDDEN_LEAN_PATTERN = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/.freeze
    PARTIAL_PATTERN = /\bpartial\b/.freeze

    EXPR_REL_PATH = "LeanRuby/Emit/Expr.lean"
    PROOFS_REL_PATH = "LeanRuby/Emit/TotalPrintExprProofs.lean"

    CORE_THEOREMS = %w[
      LeanRuby.Emit.TotalPrintExpr.printExpr_litInt_nonneg_exact
      LeanRuby.Emit.TotalPrintExpr.printExpr_litBool_exact
      LeanRuby.Emit.TotalPrintExpr.printExpr_litStr_exact
      LeanRuby.Emit.TotalPrintExpr.printExpr_var_exact
      LeanRuby.Emit.TotalPrintExpr.printExpr_prim_binop_exact
      LeanRuby.Emit.TotalPrintExpr.printExpr_localAssign_identity_elim
      LeanRuby.Emit.TotalPrintExpr.printExpr_caseIn_bool_if_else
      LeanRuby.Emit.TotalPrintExpr.printExpr_agrees_printPureExpr
      LeanRuby.Emit.TotalPrintExpr.exprMentionsVar_var_iff
      LeanRuby.Emit.TotalPrintExpr.exprMentionsVar_localAssign_shadow
    ].freeze

    UNKNOWN_BOUNDARIES = {
      "full_arbitrary_ruby_printer_roundtrip" => "unknown",
      "full_cruby_vm_semantics_refinement" => "unknown",
      "arbitrary_host_ffi_effects" => "unknown"
    }.freeze

    STRING_PROBE = "hi\"there\\\n"
    BOOL_CASE_ARMS = "[CaseArm.mk \"Bool.true\" [] (RExpr.litInt 1), " \
                     "CaseArm.mk \"Bool.false\" [] (RExpr.litInt 2)]"

    RUNTIME_PROBES = [
      {
        "name" => "lit_int",
        "ctx" => "baseCtx",
        "expr" => "RExpr.litInt 42",
        "need_parens" => "false",
        "bindings" => {},
        "expected" => 42
      },
      {
        "name" => "lit_int_negative_parens",
        "ctx" => "baseCtx",
        "expr" => "RExpr.litInt (-7)",
        "need_parens" => "true",
        "bindings" => {},
        "expected" => -7
      },
      {
        "name" => "lit_bool",
        "ctx" => "baseCtx",
        "expr" => "RExpr.litBool false",
        "need_parens" => "false",
        "bindings" => {},
        "expected" => false
      },
      {
        "name" => "lit_str",
        "ctx" => "baseCtx",
        "expr" => "RExpr.litStr #{JSON.generate(STRING_PROBE)}",
        "need_parens" => "false",
        "bindings" => {},
        "expected" => STRING_PROBE
      },
      {
        "name" => "add",
        "ctx" => "ctxX",
        "expr" => "(.prim .add [.var \"x\", RExpr.litInt 2])",
        "need_parens" => "false",
        "bindings" => { "x" => 40 },
        "expected" => 42
      },
      {
        "name" => "sub",
        "ctx" => "ctxX",
        "expr" => "(.prim .sub [.var \"x\", RExpr.litInt 2])",
        "need_parens" => "false",
        "bindings" => { "x" => 40 },
        "expected" => 38
      },
      {
        "name" => "mul",
        "ctx" => "ctxX",
        "expr" => "(.prim .mul [.var \"x\", RExpr.litInt 2])",
        "need_parens" => "false",
        "bindings" => { "x" => 40 },
        "expected" => 80
      },
      {
        "name" => "local_assign_identity_elim",
        "ctx" => "ctxX",
        "expr" => "RExpr.localAssign \"y\" (.prim .add [.var \"x\", RExpr.litInt 1]) (.var \"y\")",
        "need_parens" => "false",
        "bindings" => { "x" => 40 },
        "expected" => 41
      },
      {
        "name" => "bool_case_in_true",
        "ctx" => "ctxX",
        "expr" => "RExpr.caseIn (.var \"x\") #{BOOL_CASE_ARMS} none",
        "need_parens" => "false",
        "bindings" => { "x" => true },
        "expected" => 1
      },
      {
        "name" => "bool_case_in_false",
        "ctx" => "ctxX",
        "expr" => "RExpr.caseIn (.var \"x\") #{BOOL_CASE_ARMS} none",
        "need_parens" => "false",
        "bindings" => { "x" => false },
        "expected" => 2
      }
    ].freeze

    SANDBOX_CLASS = Class.new do
      def clean_binding
        binding
      end
    end

    def repo_root
      File.expand_path("../..", __dir__)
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
      imports = ["import LeanRuby.Emit.TotalPrintExprProofs", ""]
      prints = theorems.map { |name| "#print axioms #{name}" }
      (imports + prints + [""]).join("\n")
    end

    def runtime_script
      lines = []
      lines << "import LeanRuby.Emit.TotalPrintExprProofs"
      lines << ""
      lines << "open LeanRuby.Emit"
      lines << "open LeanRuby.CoreToRuby"
      lines << ""
      lines << "def baseCtx : PrintCtx :="
      lines << "  { adts := [],"
      lines << "    adtConsts := ({} : Std.HashMap String String),"
      lines << "    ctorConsts := ({} : Std.HashMap String String),"
      lines << "    adtGuards := ({} : Std.HashMap String String),"
      lines << "    methodNames := ({} : Std.HashMap String String),"
      lines << "    locals := ({} : Std.HashMap String String),"
      lines << "    usedLocals := ({} : Std.HashSet String),"
      lines << "    ownedAccs := ({} : Std.HashSet String) }"
      lines << ""
      lines << "def ctxX : PrintCtx :="
      lines << "  { baseCtx with locals := (({} : Std.HashMap String String).insert \"x\" \"x\") }"
      lines << ""
      RUNTIME_PROBES.each do |probe|
        name = probe.fetch("name")
        lines << "#eval IO.println \"<<<BEGIN #{name}>>>\""
        lines << "#eval IO.println (LeanRuby.Emit.printExpr #{probe.fetch('ctx')} " \
                 "(#{probe.fetch('expr')}) #{probe.fetch('need_parens')})"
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
      Dir.mktmpdir("cap_total_print_expr_axioms") do |dir|
        script = axiom_audit_script(theorems)
        audit_file = File.join(dir, "total_print_expr_axioms.lean")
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

    def run_runtime_probes(root)
      Dir.mktmpdir("cap_total_print_expr_runtime") do |dir|
        script = runtime_script
        script_file = File.join(dir, "total_print_expr_runtime.lean")
        File.binwrite(script_file, script)
        stdout, stderr, status = Open3.capture3("lake", "env", "lean", script_file, chdir: root)
        unless status.success?
          return {
            "status" => "failed",
            "reason" => "lean_runtime_eval_failed",
            "exit_status" => status.exitstatus,
            "stderr" => stderr[0, 2000],
            "stdout" => stdout[0, 2000],
            "probes" => {}
          }
        end

        emitted = parse_emitted_probes(stdout)
        probes = {}
        RUNTIME_PROBES.each do |probe|
          name = probe.fetch("name")
          ruby_code = emitted[name]
          unless ruby_code.is_a?(String)
            probes[name] = {
              "status" => "failed",
              "reason" => "missing_emitted_code",
              "expected" => probe.fetch("expected"),
              "matched" => false
            }
            next
          end

          begin
            bind = SANDBOX_CLASS.new.clean_binding
            probe.fetch("bindings").each do |var_name, value|
              bind.local_variable_set(var_name.to_sym, value)
            end
            actual = eval(ruby_code, bind)
            matched = actual == probe.fetch("expected") && actual.class == probe.fetch("expected").class
            probes[name] = {
              "status" => matched ? "verified" : "failed",
              "emitted_ruby" => ruby_code,
              "expected" => probe.fetch("expected"),
              "actual" => actual,
              "matched" => matched
            }
          rescue StandardError, ScriptError => e
            probes[name] = {
              "status" => "failed",
              "emitted_ruby" => ruby_code,
              "expected" => probe.fetch("expected"),
              "reason" => "cruby_eval_error: #{e.class}: #{e.message}",
              "matched" => false
            }
          end
        end

        ok = probes.size == RUNTIME_PROBES.size && probes.values.all? { |p| p["status"] == "verified" }
        {
          "status" => ok ? "verified" : "failed",
          "runtime" => RUBY_DESCRIPTION,
          "ruby_version" => RUBY_VERSION,
          "probe_count" => RUNTIME_PROBES.size,
          "verified_probes" => probes.values.count { |p| p["status"] == "verified" },
          "probes" => probes
        }
      end
    rescue SystemCallError => e
      { "status" => "failed", "reason" => e.message, "probes" => {} }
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
          "work_id" => "W182",
          "status" => "failed",
          "reason" => "missing_lean_file",
          "missing_files" => missing_files,
          "partial_count_in_expr_lean" => nil,
          "forbidden_tokens" => [],
          "core_theorems" => CORE_THEOREMS,
          "unknown_boundaries" => UNKNOWN_BOUNDARIES.dup
        }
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
        "work_id" => "W182",
        "status" => "failed",
        "normative_approved" => false,
        "runtime" => RUBY_DESCRIPTION,
        "ruby_version" => RUBY_VERSION,
        "repo_root" => root,
        "expr_path" => expr_file,
        "proofs_path" => proofs_file,
        "expr_sha256" => Digest::SHA256.hexdigest(expr_source),
        "proofs_sha256" => Digest::SHA256.hexdigest(proofs_source),
        "partial_count_in_expr_lean" => partial_count,
        "forbidden_tokens" => forbidden,
        "core_theorems" => CORE_THEOREMS,
        "core_theorem_count" => CORE_THEOREMS.size,
        "runtime_checked" => run_runtime,
        "unknown_boundaries" => UNKNOWN_BOUNDARIES.dup
      }

      unless static_ok
        report["reason"] = partial_count.positive? ? "partial_in_expr_lean" : "forbidden_lean_token"
        report["axiom_audit"] = { "status" => "skipped_static_check_failed", "theorems" => {} }
        report["runtime_probes"] = { "status" => "skipped_static_check_failed", "probes" => {} }
        report["status"] = "rejected"
        return report
      end

      axiom_audit = run_axiom_audit(root, CORE_THEOREMS)
      runtime_probes = if run_runtime
                         run_runtime_probes(root)
                       else
                         { "status" => "skipped", "probes" => {}, "probe_count" => RUNTIME_PROBES.size }
                       end

      axioms_ok = axiom_audit["status"] == "proved" &&
                  axiom_audit["verified_theorems"] == CORE_THEOREMS.size &&
                  axiom_audit["missing_theorems"].empty? &&
                  axiom_audit["unapproved_axioms"].empty?
      runtime_ok = !run_runtime || runtime_probes["status"] == "verified"

      report["axiom_audit"] = axiom_audit
      report["axioms_by_theorem"] = axiom_audit["axioms_by_theorem"] || {}
      report["runtime_probes"] = runtime_probes
      report["status"] = (static_ok && axioms_ok && runtime_ok) ? "verified" : "failed"
      report["reason"] = "axiom_audit_failed" unless axioms_ok
      report["reason"] = "runtime_probe_failed" if axioms_ok && !runtime_ok
      report
    rescue StandardError => e
      {
        "schema_version" => 1,
        "work_id" => "W182",
        "status" => "failed",
        "reason" => "audit_error: #{e.class}: #{e.message}",
        "partial_count_in_expr_lean" => nil,
        "forbidden_tokens" => [],
        "core_theorems" => CORE_THEOREMS,
        "unknown_boundaries" => UNKNOWN_BOUNDARIES.dup
      }
    end

    def cli(argv)
      return 2 unless argv.length <= 1

      output_dir = argv[0]
      report = audit

      unless output_dir.nil? || output_dir.empty?
        FileUtils.mkdir_p(output_dir)
        File.binwrite(File.join(output_dir, "total_print_expr_audit.json"), JSON.pretty_generate(report))
      end

      puts JSON.generate(report)
      report["status"] == "verified" ? 0 : 1
    end
  end
end
