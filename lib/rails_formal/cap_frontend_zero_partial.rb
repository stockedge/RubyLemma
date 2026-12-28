# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "prism"
require "rbconfig"
require "tmpdir"

module RailsFormal
  # W217: Audit for completely totalized `LeanRuby/Frontend/` and `LeanRuby/IR/`
  # (zero `partial` outside comments and string literals across every `.lean`
  # file in both directories), direct kernel proofs in
  # `LeanRuby.Frontend.FrontendTotal`, and live `lean_ruby` CLI compilation +
  # Prism 2.1.0 + CRuby 3.4.13 execution probes.
  module CapFrontendZeroPartial
    module_function

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    PARTIAL_PATTERN = /\bpartial\b/.freeze
    # Dot-prefixed Lean constructors such as `.unsafe` (`DefinitionSafety.unsafe`)
    # and `.extern` (`DeclValue.extern`) are input-rejection matches in Collect/Lower,
    # not Lean declaration modifiers.
    FORBIDDEN_PROOF_PATTERN =
      /(?<!\.)\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/.freeze
    STRICT_PROOF_FILE_PATTERN =
      /\b(sorry|admit|axiom|native_decide|partial|unsafe|implemented_by|extern)\b/.freeze

    FRONTEND_DIR_REL = "LeanRuby/Frontend"
    IR_DIR_REL = "LeanRuby/IR"
    PROOFS_REL_PATH = "LeanRuby/Frontend/FrontendTotalProofs.lean"
    LOWER_REL_PATH = "LeanRuby/Frontend/Lower.lean"
    RUNTIME_REL_PATH = "LeanRuby/Emit/lean_runtime.rb"

    CORE_THEOREMS = %w[
      LeanRuby.Frontend.FrontendTotal.peelArrowN_zero_eq_self
      LeanRuby.Frontend.FrontendTotal.peelArrowN_succ_forallE_peels
      LeanRuby.Frontend.FrontendTotal.lowerTyChecked_scalars_exact
      LeanRuby.Frontend.FrontendTotal.collectAdtsFromTy_scalars_preserves_acc
      LeanRuby.Frontend.FrontendTotal.collectAdtsFromTy_adt_inserts_name
      LeanRuby.Frontend.FrontendTotal.isCompilerGeneratedName_clean_simple_false
    ].freeze

    UNKNOWN_BOUNDARIES = {
      "unbounded_lean_meta_elaboration" => "unknown",
      "full_unrestricted_lean_compilation" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    ALIAS_ADT_PROBE_LEAN = <<~'LEAN'
      namespace ProbeAliasAdt

      abbrev Score := Nat

      structure Entry where
        tag : String
        score : Score
        bonus : Option Score

      def totalScore (e : Entry) (pair : Score × Score) : Nat :=
        let base :=
          match e.bonus with
          | none => e.score
          | some b => e.score + b
        let extra :=
          match pair with
          | (a, b) => a + b
        base + extra

      end ProbeAliasAdt
    LEAN

    CLI_PROBES = [
      {
        "name" => "examples_recursion",
        "kind" => "repo_example",
        "source_rel" => "Examples/Recursion.lean",
        "module" => "Examples.Recursion",
        "ruby_module" => "ProbeRecursion",
        "eval_expr" => <<~'RUBY',
          [
            ProbeRecursion.is_even(200),
            ProbeRecursion.is_odd(200),
            ProbeRecursion.sum_list([1, 2, 3, 4, 5]),
            ProbeRecursion.opt_loop(5, nil).value,
            ProbeRecursion.tree_sum(
              ProbeRecursion.left_spine(3, ProbeRecursion::Tree::Leaf.new(10))
            ),
            ProbeRecursion.rev_onto([1, 2, 3], [9])
          ]
        RUBY
        "expected" => [true, false, 15, 5, 13, [3, 2, 1, 9]]
      },
      {
        "name" => "examples_list_and_option",
        "kind" => "repo_example",
        "source_rel" => "Examples/ListAndOption.lean",
        "module" => "Examples.ListAndOption",
        "ruby_module" => "ProbeListOpt",
        "eval_expr" => <<~'RUBY',
          [
            ProbeListOpt.sum_list([10, 20, 30]),
            ProbeListOpt.increment_all([1, 2, 3]),
            ProbeListOpt.filter_positive([-2, 0, 3, -1, 5]),
            ProbeListOpt.option_add(LeanRuntime::Option::Some.new(value: 7), 5),
            ProbeListOpt.nat_div_mod_sum(10, 0),
            ProbeListOpt.greet_user("Ada", true)
          ]
        RUBY
        "expected" => [60, [2, 3, 4], [3, 5], 12, 10, "VIP:Ada"]
      },
      {
        "name" => "alias_adt_join_probe",
        "kind" => "inline_source",
        "source_code" => ALIAS_ADT_PROBE_LEAN,
        "module" => "ProbeAliasAdt",
        "ruby_module" => "ProbeAliasAdt",
        "eval_expr" => <<~'RUBY',
          [
            ProbeAliasAdt.total_score(
              ProbeAliasAdt::Entry.new("a", 10, LeanRuntime::Option::Some.new(value: 5)),
              LeanRuntime::Prod.new(2, 3)
            ),
            ProbeAliasAdt.total_score(
              ProbeAliasAdt::Entry.new("b", 10, LeanRuntime::Option::None.new),
              LeanRuntime::Prod.new(4, 6)
            )
          ]
        RUBY
        "expected" => [20, 20]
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

    # Strips Lean nested block comments (`/- ... -/`), line comments (`-- ...`),
    # double-quoted string literals (`"..."`, respecting `\"` / `\\`), and
    # single-character literals (`'x'`, `'\n'`, `'"'`) while preserving newlines
    # so line numbers remain accurate for diagnostics.
    def strip_lean_comments_and_strings(source)
      out = +""
      i = 0
      len = source.length
      block_depth = 0
      in_line_comment = false
      in_string = false

      while i < len
        ch = source[i]
        nxt = i + 1 < len ? source[i + 1] : nil

        if in_line_comment
          if ch == "\n"
            in_line_comment = false
            out << "\n"
          else
            out << " "
          end
          i += 1
        elsif block_depth > 0
          if ch == "/" && nxt == "-"
            block_depth += 1
            out << "  "
            i += 2
          elsif ch == "-" && nxt == "/"
            block_depth -= 1
            out << "  "
            i += 2
          elsif ch == "\n"
            out << "\n"
            i += 1
          else
            out << " "
            i += 1
          end
        elsif in_string
          if ch == "\\" && !nxt.nil?
            out << " " << (nxt == "\n" ? "\n" : " ")
            i += 2
          elsif ch == '"'
            in_string = false
            out << " "
            i += 1
          elsif ch == "\n"
            out << "\n"
            i += 1
          else
            out << " "
            i += 1
          end
        elsif ch == "/" && nxt == "-"
          block_depth = 1
          out << "  "
          i += 2
        elsif ch == "-" && nxt == "-"
          in_line_comment = true
          out << "  "
          i += 2
        elsif ch == '"'
          in_string = true
          out << " "
          i += 1
        elsif ch == "'" && i + 3 < len && nxt == "\\" && source[i + 3] == "'"
          out << "    "
          i += 4
        elsif ch == "'" && i + 2 < len && nxt != "'" && nxt != "\n" && source[i + 2] == "'"
          out << "   "
          i += 3
        else
          out << ch
          i += 1
        end
      end

      out
    end

    def scan_target_files(root, file_overrides: {})
      frontend_dir = File.join(root, FRONTEND_DIR_REL)
      ir_dir = File.join(root, IR_DIR_REL)
      paths = []
      [
        [FRONTEND_DIR_REL, frontend_dir],
        [IR_DIR_REL, ir_dir]
      ].each do |rel_dir, abs_dir|
        next unless File.directory?(abs_dir)

        Dir.glob(File.join(abs_dir, "**", "*.lean")).sort.each do |abs_path|
          rel = abs_path.delete_prefix("#{root}/").tr("\\", "/")
          rel = File.join(rel_dir, File.basename(abs_path)).tr("\\", "/") if rel == abs_path
          paths << [rel, file_overrides.fetch(rel, abs_path)]
        end
      end
      paths.sort_by(&:first)
    end

    def scan_lean_file(rel_path, abs_path)
      source = File.read(abs_path, encoding: "UTF-8")
      stripped = strip_lean_comments_and_strings(source)
      partial_hits = []
      forbidden_hits = []
      strict_proof_file = (rel_path == PROOFS_REL_PATH)
      forbidden_re = strict_proof_file ? STRICT_PROOF_FILE_PATTERN : FORBIDDEN_PROOF_PATTERN

      stripped.each_line.with_index(1) do |line, lineno|
        line.scan(PARTIAL_PATTERN) do
          partial_hits << "#{rel_path}:#{lineno}:partial"
        end
        line.scan(forbidden_re) do
          forbidden_hits << "#{rel_path}:#{lineno}:#{Regexp.last_match(1)}"
        end
      end

      {
        "rel_path" => rel_path,
        "abs_path" => abs_path,
        "sha256" => Digest::SHA256.hexdigest(source),
        "partial_count" => partial_hits.length,
        "partial_hits" => partial_hits,
        "forbidden_hits" => forbidden_hits
      }
    end

    def axiom_audit_script(theorems)
      imports = ["import LeanRuby.Frontend.FrontendTotalProofs", ""]
      prints = theorems.map { |name| "#print axioms #{name}" }
      (imports + prints + [""]).join("\n")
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
      Dir.mktmpdir("cap_frontend_zero_partial_axioms") do |dir|
        script = axiom_audit_script(theorems)
        audit_file = File.join(dir, "frontend_zero_partial_axioms.lean")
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

    def eval_runner_script
      <<~'RUBY'
        # frozen_string_literal: true
        require "json"

        input_path = ARGV.fetch(0)
        probes = JSON.parse(File.read(input_path, encoding: "UTF-8"))

        results = {}
        probes.each do |probe|
          name = probe.fetch("name")
          begin
            require probe.fetch("ruby_path")
            actual = eval(probe.fetch("eval_expr"), TOPLEVEL_BINDING, "(probe #{name})", 1)
            expected = probe.fetch("expected")
            results[name] = {
              "eval_ok" => true,
              "actual" => actual,
              "expected" => expected,
              "matched" => actual == expected
            }
          rescue Exception => e
            results[name] = {
              "eval_ok" => false,
              "matched" => false,
              "error" => "#{e.class}: #{e.message}",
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

    def failed_runtime_probes(reason, extra = {})
      {
        "status" => "failed",
        "reason" => reason,
        "runtime" => RUBY_DESCRIPTION,
        "ruby_version" => RUBY_VERSION,
        "ruby_engine" => RUBY_ENGINE,
        "cruby_3_4_13" => RUBY_VERSION == "3.4.13" && RUBY_ENGINE == "ruby",
        "runtime_loaded" => false,
        "prism_version" => Prism::VERSION,
        "prism_parse_count" => 0,
        "prism_parsed_count" => 0,
        "prism_all_parsed" => false,
        "probe_count" => CLI_PROBES.size,
        "verified_probes" => 0,
        "probes" => {}
      }.merge(extra)
    end

    def run_cli_probes(root)
      Dir.mktmpdir("cap_frontend_zero_partial_cli") do |dir|
        olean_dir = File.join(dir, "oleans")
        out_dir = File.join(dir, "ruby_out")
        FileUtils.mkdir_p(olean_dir)
        FileUtils.mkdir_p(out_dir)

        prism_by_name = {}
        emitted_paths = {}
        compile_errors = {}
        eval_input = []

        CLI_PROBES.each do |probe|
          name = probe.fetch("name")
          mod_name = probe.fetch("module")
          mod_rel_parts = mod_name.split(".")
          olean_path = File.join(olean_dir, *mod_rel_parts[0...-1], "#{mod_rel_parts.last}.olean")
          FileUtils.mkdir_p(File.dirname(olean_path))

          if probe.fetch("kind") == "repo_example"
            lean_file = File.join(root, probe.fetch("source_rel"))
            root_arg = root
          else
            lean_file = File.join(olean_dir, "#{mod_rel_parts.last}.lean")
            File.binwrite(lean_file, probe.fetch("source_code"))
            root_arg = olean_dir
          end

          _l_out, l_err, l_status = Open3.capture3(
            "lake", "env", "lean", "-R", root_arg, "-o", olean_path, lean_file,
            chdir: root
          )
          unless l_status.success?
            compile_errors[name] = "lean_compile_failed (exit #{l_status.exitstatus}): #{l_err[0, 1000]}"
            next
          end

          ruby_out_path = File.join(out_dir, "#{name}.rb")
          t_out, t_err, t_status = Open3.capture3(
            { "LEAN_PATH" => olean_dir },
            "lake", "exe", "lean_ruby", "transpile",
            "--module", mod_name,
            "--ruby-module", probe.fetch("ruby_module"),
            "--standalone",
            "--out", ruby_out_path,
            chdir: root
          )
          unless t_status.success? && File.file?(ruby_out_path)
            compile_errors[name] = "lean_ruby_transpile_failed (exit #{t_status.exitstatus}): #{(t_out + t_err)[0, 1000]}"
            next
          end

          emitted_ruby = File.read(ruby_out_path, encoding: "UTF-8")
          emitted_paths[name] = {
            "path" => ruby_out_path,
            "sha256" => Digest::SHA256.hexdigest(emitted_ruby),
            "bytes" => emitted_ruby.bytesize
          }
          prism_by_name[name] = prism_parse(emitted_ruby, name)
          if prism_by_name[name]["success"]
            eval_input << {
              "name" => name,
              "ruby_path" => ruby_out_path,
              "eval_expr" => probe.fetch("eval_expr"),
              "expected" => probe.fetch("expected")
            }
          end
        end

        eval_results = {}
        runner = {}
        unless eval_input.empty?
          input_file = File.join(dir, "cli_probes.json")
          runner_file = File.join(dir, "cli_runner.rb")
          File.binwrite(input_file, JSON.generate(eval_input))
          File.binwrite(runner_file, eval_runner_script)
          eval_stdout, eval_stderr, eval_status =
            Open3.capture3(RbConfig.ruby, runner_file, input_file, chdir: root)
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
        end

        probes = {}
        CLI_PROBES.each do |probe|
          name = probe.fetch("name")
          if compile_errors.key?(name)
            probes[name] = {
              "status" => "failed",
              "reason" => compile_errors[name],
              "prism_parse_success" => false,
              "matched" => false
            }
            next
          end

          prism = prism_by_name.fetch(name)
          unless prism["success"]
            probes[name] = {
              "status" => "failed",
              "reason" => "prism_parse_failed",
              "prism_parse_success" => false,
              "prism_errors" => prism["errors"],
              "matched" => false
            }
            next
          end

          eval_result = eval_results[name]
          unless eval_result && eval_result["eval_ok"]
            probes[name] = {
              "status" => "failed",
              "prism_parse_success" => true,
              "reason" => (eval_result && eval_result["error"]) || "missing_cruby_eval_result",
              "backtrace" => eval_result && eval_result["backtrace"],
              "matched" => false
            }
            next
          end

          matched = eval_result["matched"] == true
          probes[name] = {
            "status" => matched ? "verified" : "failed",
            "module" => probe.fetch("module"),
            "ruby_module" => probe.fetch("ruby_module"),
            "emitted_sha256" => emitted_paths.fetch(name).fetch("sha256"),
            "emitted_bytes" => emitted_paths.fetch(name).fetch("bytes"),
            "prism_parse_success" => true,
            "expected" => probe.fetch("expected"),
            "actual" => eval_result["actual"],
            "matched" => matched,
            "eval_ok" => true
          }
          probes[name]["reason"] = "cruby_value_mismatch" unless matched
        end

        prism_count = prism_by_name.size
        prism_parsed_count = prism_by_name.values.count { |p| p["success"] == true }
        ruby_version = runner["ruby_version"] || RUBY_VERSION
        ruby_engine = runner["ruby_engine"] || RUBY_ENGINE
        runtime_loaded = runner["runtime_loaded"] == true
        cruby_ok = ruby_version == "3.4.13" && ruby_engine == "ruby"
        ok = probes.size == CLI_PROBES.size &&
             probes.values.all? { |p| p["status"] == "verified" } &&
             prism_count == CLI_PROBES.size &&
             prism_parsed_count == CLI_PROBES.size &&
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
          "prism_version" => Prism::VERSION,
          "prism_parse_count" => prism_count,
          "prism_parsed_count" => prism_parsed_count,
          "prism_all_parsed" => prism_count == CLI_PROBES.size && prism_parsed_count == prism_count,
          "probe_count" => CLI_PROBES.size,
          "verified_probes" => probes.values.count { |p| p["status"] == "verified" },
          "probes" => probes
        }
      end
    rescue SystemCallError => e
      failed_runtime_probes("cli_probe_system_error: #{e.message}")
    rescue JSON::ParserError => e
      failed_runtime_probes("cli_probe_json_error: #{e.message}")
    end

    def audit(repo_root: nil, lower_path: nil, proofs_path: nil, file_overrides: {}, run_runtime: true)
      root = File.expand_path(repo_root || self.repo_root)
      overrides = file_overrides.dup
      overrides[LOWER_REL_PATH] = lower_path unless lower_path.nil?
      overrides[PROOFS_REL_PATH] = proofs_path unless proofs_path.nil?

      targets = scan_target_files(root, file_overrides: overrides)
      missing_files = []
      [LOWER_REL_PATH, PROOFS_REL_PATH].each do |req_rel|
        abs = overrides.fetch(req_rel, File.join(root, req_rel))
        missing_files << abs unless File.file?(abs)
      end
      targets.each do |_rel, abs|
        missing_files << abs unless File.file?(abs)
      end
      missing_files.uniq!

      unless missing_files.empty?
        return {
          "schema_version" => 1,
          "work_id" => "W217",
          "status" => "failed",
          "normative_approved" => false,
          "reason" => "missing_lean_file",
          "missing_files" => missing_files,
          "scanned_file_count" => 0,
          "scanned_files" => [],
          "total_partial_count" => nil,
          "partial_hits" => [],
          "forbidden_tokens" => [],
          "core_theorems" => CORE_THEOREMS,
          "runtime" => RUBY_DESCRIPTION,
          "ruby_version" => RUBY_VERSION,
          "ruby_engine" => RUBY_ENGINE,
          "prism_version" => Prism::VERSION
        }.merge(boundary_fields)
      end

      scanned = targets.map { |rel, abs| scan_lean_file(rel, abs) }
      frontend_scanned = scanned.select { |entry| entry["rel_path"].start_with?("#{FRONTEND_DIR_REL}/") }
      ir_scanned = scanned.select { |entry| entry["rel_path"].start_with?("#{IR_DIR_REL}/") }

      partial_hits = scanned.flat_map { |entry| entry["partial_hits"] }
      forbidden = scanned.flat_map { |entry| entry["forbidden_hits"] }
      frontend_partial_count = frontend_scanned.sum { |entry| entry["partial_count"] }
      ir_partial_count = ir_scanned.sum { |entry| entry["partial_count"] }
      total_partial_count = frontend_partial_count + ir_partial_count

      static_ok = total_partial_count.zero? &&
                  forbidden.empty? &&
                  !frontend_scanned.empty? &&
                  !ir_scanned.empty?

      report = {
        "schema_version" => 1,
        "work_id" => "W217",
        "status" => "failed",
        "normative_approved" => false,
        "runtime" => RUBY_DESCRIPTION,
        "ruby_description" => RUBY_DESCRIPTION,
        "ruby_version" => RUBY_VERSION,
        "ruby_engine" => RUBY_ENGINE,
        "prism_version" => Prism::VERSION,
        "repo_root" => root,
        "scanned_directories" => [FRONTEND_DIR_REL, IR_DIR_REL],
        "scanned_file_count" => scanned.size,
        "frontend_file_count" => frontend_scanned.size,
        "ir_file_count" => ir_scanned.size,
        "scanned_files" => scanned.map { |e| e["rel_path"] },
        "partial_count_by_file" => scanned.each_with_object({}) { |e, h| h[e["rel_path"]] = e["partial_count"] },
        "frontend_partial_count" => frontend_partial_count,
        "ir_partial_count" => ir_partial_count,
        "total_partial_count" => total_partial_count,
        "partial_hits" => partial_hits,
        "forbidden_tokens" => forbidden,
        "core_theorems" => CORE_THEOREMS,
        "core_theorem_count" => CORE_THEOREMS.size,
        "runtime_checked" => run_runtime
      }.merge(boundary_fields)

      unless static_ok
        report["reason"] = if total_partial_count.positive?
                             "partial_in_frontend_or_ir"
                           elsif !forbidden.empty?
                             "forbidden_lean_token"
                           else
                             "empty_scan_directory"
                           end
        report["axiom_audit"] = { "status" => "skipped_static_check_failed", "theorems" => {} }
        report["axioms_by_theorem"] = {}
        report["runtime_probes"] = {
          "status" => "skipped_static_check_failed",
          "probes" => {},
          "probe_count" => CLI_PROBES.size
        }
        report["prism_parse"] = { "status" => "skipped_static_check_failed", "parsed_count" => 0 }
        report["status"] = "rejected"
        return report
      end

      axiom_audit = run_axiom_audit(root, CORE_THEOREMS)
      runtime_probes = if run_runtime
                         run_cli_probes(root)
                       else
                         {
                           "status" => "skipped",
                           "probes" => {},
                           "probe_count" => CLI_PROBES.size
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
        "work_id" => "W217",
        "status" => "failed",
        "normative_approved" => false,
        "reason" => "audit_error: #{e.class}: #{e.message}",
        "total_partial_count" => nil,
        "partial_hits" => [],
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
        File.binwrite(
          File.join(output_dir, "frontend_zero_partial_audit.json"),
          JSON.pretty_generate(report)
        )
      end

      puts JSON.generate(report)
      report["status"] == "verified" ? 0 : 1
    end
  end
end
