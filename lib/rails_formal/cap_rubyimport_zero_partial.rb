# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "gen05"

module RailsFormal
  # W218: Audit for zero `partial` across all files in `LeanRuby/RubyImport/`,
  # 6 direct kernel theorems in `LeanRuby.RubyImport.RubyImportTotal`, and a
  # live `lean_ruby import-ruby` round-trip smoke probe against CRuby.
  module CapRubyImportZeroPartial
    module_function

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    FORBIDDEN_LEAN_PATTERN = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/.freeze
    PARTIAL_PATTERN = /\bpartial\b/.freeze

    RUBY_IMPORT_REL_DIR = "LeanRuby/RubyImport"
    PROOFS_REL_PATH = "LeanRuby/RubyImport/RubyImportTotalProofs.lean"

    CORE_THEOREMS = %w[
      LeanRuby.RubyImport.RubyImportTotal.rbs_type_parse_scalars_sound
      LeanRuby.RubyImport.RubyImportTotal.lift_zero_fuel_or_lit_sound
      LeanRuby.RubyImport.RubyImportTotal.lean_printer_lit_exact
      LeanRuby.RubyImport.RubyImportTotal.parse_prism_zero_fuel_safe
      LeanRuby.RubyImport.RubyImportTotal.elaborate_zero_fuel_safe
      LeanRuby.RubyImport.RubyImportTotal.effect_import_zero_fuel_safe
    ].freeze

    UNKNOWN_BOUNDARIES = {
      "unbounded_ruby_ast_nesting" => "unknown",
      "arbitrary_ruby_import_soundness" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    SMOKE_RUBY = <<~RUBY
      module SmokeCalc
        def self.add_capped(a, b, limit)
          total = a + b
          if total > limit
            limit
          else
            total
          end
        end

        def self.greeting_len(name)
          ("hi " + name).size
        end
      end
    RUBY

    SMOKE_RBS = <<~RBS
      module SmokeCalc
        def self.add_capped: (Integer a, Integer b, Integer limit) -> Integer
        def self.greeting_len: (String name) -> Integer
      end
    RBS

    SMOKE_CASES = [
      { "name" => "add_capped_clamped", "lean_expr" => "SmokeCalc.add_capped 7 8 10", "ruby_expr" => "SmokeCalc.add_capped(7, 8, 10)", "expected" => "10" },
      { "name" => "add_capped_uncapped", "lean_expr" => "SmokeCalc.add_capped 3 4 10", "ruby_expr" => "SmokeCalc.add_capped(3, 4, 10)", "expected" => "7" },
      { "name" => "greeting_len", "lean_expr" => "SmokeCalc.greeting_len \"ruby\"", "ruby_expr" => "SmokeCalc.greeting_len(\"ruby\")", "expected" => "7" }
    ].freeze

    def repo_root
      File.expand_path("../..", __dir__)
    end

    # Strip Lean line comments (`-- ...`), nested block comments (`/- ... -/`),
    # and double-quoted string literals (`"..."`), preserving newlines so line
    # numbers remain exact.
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
          else
            out << (ch == "\n" ? "\n" : " ")
            i += 1
          end
        elsif in_string
          if ch == "\\" && !nxt.nil?
            out << " "
            out << (nxt == "\n" ? "\n" : " ")
            i += 2
          elsif ch == "\""
            in_string = false
            out << " "
            i += 1
          else
            out << (ch == "\n" ? "\n" : " ")
            i += 1
          end
        elsif ch == "-" && nxt == "-"
          in_line_comment = true
          out << "  "
          i += 2
        elsif ch == "/" && nxt == "-"
          block_depth = 1
          out << "  "
          i += 2
        elsif ch == "\""
          in_string = true
          out << " "
          i += 1
        else
          out << ch
          i += 1
        end
      end
      out
    end

    def scan_lean_file(label, source)
      stripped = strip_lean_comments_and_strings(source)
      partial_hits = []
      forbidden_hits = []

      stripped.each_line.with_index(1) do |line, lineno|
        line.scan(PARTIAL_PATTERN) do
          partial_hits << "#{label}:#{lineno}:partial"
        end
        line.scan(FORBIDDEN_LEAN_PATTERN) do
          forbidden_hits << "#{label}:#{lineno}:#{Regexp.last_match(1)}"
        end
      end

      {
        "file" => label,
        "sha256" => Digest::SHA256.hexdigest(source),
        "partial_count" => partial_hits.size,
        "partial_hits" => partial_hits,
        "forbidden_hits" => forbidden_hits
      }
    end

    def axiom_audit_script(theorems)
      imports = ["import LeanRuby.RubyImport.RubyImportTotalProofs", ""]
      prints = theorems.map { |name| "#print axioms #{name}" }
      (imports + prints + [""]).join("\n")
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
      Dir.mktmpdir("cap_rubyimport_zero_partial_axioms") do |dir|
        script = axiom_audit_script(theorems)
        audit_file = File.join(dir, "rubyimport_total_axioms.lean")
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

    def lean_ruby_command(root)
      exe_candidates = [
        File.join(root, ".lake", "build", "bin", "lean_ruby.exe"),
        File.join(root, ".lake", "build", "bin", "lean_ruby")
      ]
      found = exe_candidates.find { |path| File.file?(path) }
      found ? [found] : ["lake", "exe", "lean_ruby"]
    end

    def parse_smoke_outputs(stdout)
      results = {}
      current = nil
      stdout.gsub("\r\n", "\n").split("\n").each do |line|
        stripped = line.strip
        if (m = stripped.match(/\A<<<SMOKE_BEGIN (\w+)>>>\z/))
          current = m[1]
          results[current] = []
        elsif (m = stripped.match(/\A<<<SMOKE_END (\w+)>>>\z/))
          if current == m[1]
            results[current] = results[current].join("\n").strip
            current = nil
          end
        elsif current
          results[current] << line
        end
      end
      results
    end

    def run_smoke_probe(root)
      Dir.mktmpdir("cap_rubyimport_zero_partial_smoke") do |dir|
        rb_file = File.join(dir, "smoke_calc.rb")
        rbs_file = File.join(dir, "smoke_calc.rbs")
        lean_file = File.join(dir, "SmokeCalc.lean")
        File.binwrite(rb_file, SMOKE_RUBY)
        File.binwrite(rbs_file, SMOKE_RBS)

        cmd = lean_ruby_command(root) + [
          "import-ruby",
          "--source", rb_file,
          "--rbs", rbs_file,
          "--ruby", RbConfig.ruby,
          "--out", lean_file
        ]
        stdout, stderr, status = Open3.capture3(*cmd, chdir: root)
        unless status.success? && File.file?(lean_file)
          return {
            "status" => "failed",
            "reason" => "lean_ruby_import_failed",
            "exit_status" => status.exitstatus,
            "stdout" => stdout[0, 2000],
            "stderr" => stderr[0, 2000],
            "cases" => {}
          }
        end

        generated_lean = File.read(lean_file, encoding: "UTF-8")
        eval_lines = ["", ""]
        SMOKE_CASES.each do |c|
          eval_lines << "#eval IO.println \"<<<SMOKE_BEGIN #{c.fetch('name')}>>>\""
          eval_lines << "#eval IO.println (#{c.fetch('lean_expr')})"
          eval_lines << "#eval IO.println \"<<<SMOKE_END #{c.fetch('name')}>>>\""
        end
        eval_lines << ""
        File.binwrite(lean_file, generated_lean + eval_lines.join("\n"))

        lean_out, lean_err, lean_status = Open3.capture3("lake", "env", "lean", lean_file, chdir: root)
        unless lean_status.success?
          return {
            "status" => "failed",
            "reason" => "generated_lean_eval_failed",
            "exit_status" => lean_status.exitstatus,
            "stdout" => lean_out[0, 2000],
            "stderr" => lean_err[0, 2000],
            "cases" => {}
          }
        end

        lean_values = parse_smoke_outputs(lean_out)

        # Evaluate the same Ruby module in an isolated anonymous namespace.
        sandbox = Module.new
        sandbox.module_eval(SMOKE_RUBY, rb_file, 1)

        cases = {}
        SMOKE_CASES.each do |c|
          name = c.fetch("name")
          lean_val = lean_values[name]
          ruby_val = sandbox.module_eval(c.fetch("ruby_expr")).to_s
          expected = c.fetch("expected")
          matched = (lean_val == ruby_val && ruby_val == expected)
          cases[name] = {
            "status" => matched ? "verified" : "failed",
            "lean_value" => lean_val,
            "ruby_value" => ruby_val,
            "expected" => expected,
            "matched" => matched
          }
        end

        ok = cases.size == SMOKE_CASES.size && cases.values.all? { |c| c["status"] == "verified" }
        {
          "status" => ok ? "verified" : "failed",
          "runtime" => RUBY_DESCRIPTION,
          "ruby_version" => RUBY_VERSION,
          "case_count" => SMOKE_CASES.size,
          "verified_cases" => cases.values.count { |c| c["status"] == "verified" },
          "generated_lean_sha256" => Digest::SHA256.hexdigest(generated_lean),
          "cases" => cases
        }
      end
    rescue StandardError => e
      { "status" => "failed", "reason" => "#{e.class}: #{e.message}", "cases" => {} }
    end

    def audit(repo_root: nil, ruby_import_dir: nil, file_overrides: {}, run_runtime: true)
      root = File.expand_path(repo_root || self.repo_root)
      import_dir = ruby_import_dir || File.join(root, RUBY_IMPORT_REL_DIR)

      unless File.directory?(import_dir)
        return {
          "schema_version" => 1,
          "work_id" => "W218",
          "status" => "failed",
          "normative_approved" => false,
          "reason" => "missing_ruby_import_dir",
          "ruby_import_dir" => import_dir,
          "total_partial_count" => nil,
          "forbidden_tokens" => [],
          "core_theorems" => CORE_THEOREMS,
          "unknown_boundaries" => UNKNOWN_BOUNDARIES.dup
        }
      end

      lean_files = Dir.glob(File.join(import_dir, "*.lean")).sort
      if lean_files.empty?
        return {
          "schema_version" => 1,
          "work_id" => "W218",
          "status" => "failed",
          "normative_approved" => false,
          "reason" => "no_lean_files_found",
          "ruby_import_dir" => import_dir,
          "total_partial_count" => nil,
          "forbidden_tokens" => [],
          "core_theorems" => CORE_THEOREMS,
          "unknown_boundaries" => UNKNOWN_BOUNDARIES.dup
        }
      end

      file_scans = {}
      partial_hits = []
      forbidden_hits = []

      lean_files.each do |file_path|
        base = File.basename(file_path)
        actual_path = file_overrides[base] || file_overrides[base.to_sym] || file_path
        unless File.file?(actual_path)
          return {
            "schema_version" => 1,
            "work_id" => "W218",
            "status" => "failed",
            "normative_approved" => false,
            "reason" => "missing_lean_file",
            "missing_file" => actual_path,
            "total_partial_count" => nil,
            "forbidden_tokens" => [],
            "core_theorems" => CORE_THEOREMS,
            "unknown_boundaries" => UNKNOWN_BOUNDARIES.dup
          }
        end

        source = File.read(actual_path, encoding: "UTF-8")
        scan = scan_lean_file(base, source)
        file_scans[base] = scan
        partial_hits.concat(scan["partial_hits"])
        forbidden_hits.concat(scan["forbidden_hits"])
      end

      proofs_present = file_scans.key?("RubyImportTotalProofs.lean")
      total_partial_count = partial_hits.size
      static_ok = proofs_present && total_partial_count.zero? && forbidden_hits.empty?

      report = {
        "schema_version" => 1,
        "work_id" => "W218",
        "status" => "failed",
        "normative_approved" => false,
        "runtime" => RUBY_DESCRIPTION,
        "ruby_version" => RUBY_VERSION,
        "repo_root" => root,
        "ruby_import_dir" => import_dir,
        "scanned_file_count" => file_scans.size,
        "scanned_files" => file_scans.keys.sort,
        "file_scans" => file_scans,
        "total_partial_count" => total_partial_count,
        "partial_hits" => partial_hits,
        "forbidden_tokens" => forbidden_hits,
        "core_theorems" => CORE_THEOREMS,
        "core_theorem_count" => CORE_THEOREMS.size,
        "runtime_checked" => run_runtime,
        "unknown_boundaries" => UNKNOWN_BOUNDARIES.dup
      }

      unless static_ok
        report["reason"] = if !proofs_present
                             "missing_ruby_import_total_proofs"
                           elsif total_partial_count.positive?
                             "partial_in_ruby_import"
                           else
                             "forbidden_lean_token"
                           end
        report["axiom_audit"] = { "status" => "skipped_static_check_failed", "theorems" => {} }
        report["smoke_probe"] = { "status" => "skipped_static_check_failed", "cases" => {} }
        report["status"] = "rejected"
        return report
      end

      axiom_audit = run_axiom_audit(root, CORE_THEOREMS)
      smoke_probe = if run_runtime
                      run_smoke_probe(root)
                    else
                      { "status" => "skipped", "cases" => {}, "case_count" => SMOKE_CASES.size }
                    end

      axioms_ok = axiom_audit["status"] == "proved" &&
                  axiom_audit["verified_theorems"] == CORE_THEOREMS.size &&
                  axiom_audit["missing_theorems"].empty? &&
                  axiom_audit["unapproved_axioms"].empty?
      smoke_ok = !run_runtime || smoke_probe["status"] == "verified"

      report["axiom_audit"] = axiom_audit
      report["axioms_by_theorem"] = axiom_audit["axioms_by_theorem"] || {}
      report["smoke_probe"] = smoke_probe
      report["status"] = (static_ok && axioms_ok && smoke_ok) ? "verified" : "failed"
      report["reason"] = "axiom_audit_failed" unless axioms_ok
      report["reason"] = "smoke_probe_failed" if axioms_ok && !smoke_ok
      report
    rescue StandardError => e
      {
        "schema_version" => 1,
        "work_id" => "W218",
        "status" => "failed",
        "normative_approved" => false,
        "reason" => "audit_error: #{e.class}: #{e.message}",
        "total_partial_count" => nil,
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
        File.binwrite(
          File.join(output_dir, "rubyimport_zero_partial_audit.json"),
          JSON.pretty_generate(report)
        )
      end

      puts JSON.generate(report)
      report["status"] == "verified" ? 0 : 1
    end
  end
end
