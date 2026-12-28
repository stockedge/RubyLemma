# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "tmpdir"
require_relative "cap_frontend_zero_partial"
require_relative "multi_target_emitter"
require_relative "python_deep_verification"
require_relative "java_deep_verification"
require_relative "kotlin_deep_verification"

module RailsFormal
  # W229: Unified Polyglot (Python 3.12 / Java 21 / Kotlin 2.2.21) Verification Auditor (W225-W229).
  # Audits:
  #   1. Zero `partial` and zero proof-escape tokens across ALL `.lean` files in `LeanRuby/`
  #      (all 54 files, including `MultiTarget.lean` & `MultiTargetProofs.lean`) plus zero
  #      forbidden tokens across all 5 new W225-W228 Lean files
  #   2. Batched `lake env lean` `#print axioms` audit across all 24 new core theorems
  #      (6 W225 + 6 W226 + 6 W227 + 6 W228), standard axioms only
  #   3. Live runtime probes across all 4 polyglot tracks:
  #      - W225: 0-partial multi-target emitter + 4-way live differential (CRuby 3.4.13, CPython 3.12, OpenJDK 21, Kotlin 2.2.21)
  #      - W226: Live CPython 3.12 (`dis` 140 opcodes, `ast`, `pytest`, `gcc` `ctypes.CDLL`, `sqlite3` WAL, `threading.Lock`)
  #      - W227: Live OpenJDK 21 (`javac`, `javap -c`, `java`, `int32` overflow/div-zero, Reflection/JNI fail-closed)
  #      - W228: Live Kotlin 2.2.21 (`K2JVMCompiler`, `kotlinx-coroutines 1.8.0` `Mutex`, `javap -c`, null-safety/platform-type fail-closed)
  #   4. Zero PII/Account-ID/token/user-home-path leaks and strict honest boundaries.
  module PolyglotPyJavaKtAudit
    module_function

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    FORBIDDEN_PROOF_PATTERN = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze
    FORBIDDEN_LEANRUBY_CODE_PATTERN = /\b(sorry|admit|axiom|native_decide|implemented_by|partial)\b/.freeze

    PII_PATTERNS = {
      "email" => /[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/,
      "uuid" => /[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}/,
      "account_id_32hex" => /(?<![0-9a-fA-F])[0-9a-fA-F]{32}(?![0-9a-fA-F])/,
      "workers_dev" => /workers\.dev/i,
      "bearer_token" => /Bearer\s+[A-Za-z0-9._-]+/i,
      "win_user_path" => %r{[A-Za-z]:[/\\]Users[/\\][^/\\\s]+},
      "unix_user_path" => %r{/(?:home|Users)/[^/\s]+}
    }.freeze

    STRICT_NEW_FILES = %w[
      LeanRuby/Emit/MultiTarget.lean
      LeanRuby/Emit/MultiTargetProofs.lean
      Rails/PythonDeepVerification.lean
      Rails/JavaDeepVerification.lean
      Rails/KotlinDeepVerification.lean
    ].freeze

    AREA_MODULES = [
      {
        "area_id" => "W225",
        "title" => "Total (0 partial) Lean 4 -> Python 3.12 / Java 21 / Kotlin 2.2.21 Multi-Target Emitter",
        "lean_module" => "LeanRuby.Emit.MultiTargetProofs",
        "lean_file" => "LeanRuby/Emit/MultiTargetProofs.lean",
        "theorems" => %w[
          LeanRuby.Emit.MultiTarget.emitPythonExpr_arith_and_cmp_exact
          LeanRuby.Emit.MultiTarget.emitJavaExpr_arith_and_cmp_exact
          LeanRuby.Emit.MultiTarget.emitKotlinExpr_arith_and_cmp_exact
          LeanRuby.Emit.MultiTarget.emitPython_java_kotlin_branch_exact
          LeanRuby.Emit.MultiTarget.emitMultiTarget_cross_language_agreement_on_core_arith
          LeanRuby.Emit.MultiTarget.emitMultiTarget_rejects_empty_program_or_bad_name
        ]
      },
      {
        "area_id" => "W226",
        "title" => "Python 3.12 Deep Verification Stack (CPython dis, ast, pytest, ctypes, sqlite3 WAL, threading)",
        "lean_module" => "Rails.PythonDeepVerification",
        "lean_file" => "Rails/PythonDeepVerification.lean",
        "theorems" => %w[
          PythonDeepVerification.cpython_bytecode_stack_delta_and_arith_sound
          PythonDeepVerification.python_ast_to_cpython_dis_branch_refines
          PythonDeepVerification.python_floor_div_mod_and_zero_div_fault_sound
          PythonDeepVerification.python_monkey_patch_and_eval_counterexample_or_unknown
          PythonDeepVerification.python_lock_cycle_deadlock_and_sqlite_tx_invariant
          PythonDeepVerification.python_unmodeled_c_ext_or_arbitrary_eval_fails_closed
        ]
      },
      {
        "area_id" => "W227",
        "title" => "Java 21 Deep Verification Stack (OpenJDK 21 javac, javap -c, int32 overflow, locks, JNI fail-closed)",
        "lean_module" => "Rails.JavaDeepVerification",
        "lean_file" => "Rails/JavaDeepVerification.lean",
        "theorems" => %w[
          JavaDeepVerification.jvm_bytecode_stack_delta_exact
          JavaDeepVerification.jvm_compiled_arith_branch_refines_source
          JavaDeepVerification.java_int32_overflow_wrap_counterexample_vs_addExact
          JavaDeepVerification.java_div_zero_throws_arithmetic_exception
          JavaDeepVerification.java_synchronized_lock_cycle_deadlock_vs_ordered_safe
          JavaDeepVerification.java_reflection_or_opaque_jni_fails_closed
        ]
      },
      {
        "area_id" => "W228",
        "title" => "Kotlin 2.2.21 Deep Verification Stack (K2JVMCompiler, coroutines Mutex, null-safety, platform-type fail-closed)",
        "lean_module" => "Rails.KotlinDeepVerification",
        "lean_file" => "Rails/KotlinDeepVerification.lean",
        "theorems" => %w[
          KotlinDeepVerification.kotlin_null_safety_elvis_and_bang_npe_counterexample
          KotlinDeepVerification.kotlin_sealed_when_exhaustive_and_smart_cast_sound
          KotlinDeepVerification.kotlin_tailrec_loop_and_int32_wrap_sound
          KotlinDeepVerification.kotlin_jvm_bytecode_instanceof_checkcast_refines
          KotlinDeepVerification.kotlin_coroutine_mutex_conserves_vs_unsync_race_counterexample
          KotlinDeepVerification.kotlin_java_platform_type_or_reflection_fails_closed
        ]
      }
    ].freeze

    HONEST_BOUNDARIES = {
      "full_arbitrary_polyglot_equivalence" => "unknown",
      "java_kotlin_int64_overflow_vs_arbitrary_precision" => "unknown",
      "arbitrary_python_eval_exec" => "unknown",
      "cpython_c_vm_unmodeled_subsystems" => "unknown",
      "opaque_c_extension_without_source" => "unknown",
      "hotspot_jit_c2_compiler_tcb" => "unknown",
      "arbitrary_java_reflection_classloading" => "unknown",
      "opaque_jni_native_library" => "unknown",
      "kotlin_k2_compiler_and_jvm_tcb" => "unknown",
      "java_platform_type_nullability_escape" => "unknown",
      "arbitrary_kotlin_reflection_and_bytecode_weaving" => "unknown",
      "human_understanding_evaluation" => "not_run",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    def repo_root
      File.expand_path("../..", __dir__)
    end

    def strip_lean_comments_and_strings(source)
      CapFrontendZeroPartial.strip_lean_comments_and_strings(source)
    end

    def audit_static_lean_files(root: repo_root, file_overrides: {})
      checked = {}
      forbidden = []

      # Scan EVERY .lean file under LeanRuby/ (all 54 files!) + all 5 strict W225-W228 files
      leanruby_rel = Dir.glob(File.join(root, "LeanRuby/**/*.lean")).sort.map do |p|
        p.sub(%r{\A#{Regexp.escape(File.expand_path(root).tr("\\", "/"))}/}, "")
      end
      strict_files = (leanruby_rel + STRICT_NEW_FILES).uniq

      strict_files.each do |rel|
        abs_path = file_overrides.fetch(rel, File.join(root, rel))
        unless File.file?(abs_path)
          forbidden << "#{rel}:missing_file"
          checked[rel] = { "exists" => false, "forbidden_tokens" => ["missing_file"] }
          next
        end
        raw = File.read(abs_path, encoding: "UTF-8")
        cleaned = strip_lean_comments_and_strings(raw)
        pattern = STRICT_NEW_FILES.include?(rel) ? FORBIDDEN_PROOF_PATTERN : FORBIDDEN_LEANRUBY_CODE_PATTERN
        f_tokens = cleaned.scan(pattern).flatten.uniq
        f_tokens.each { |tok| forbidden << "#{rel}:#{tok}" }
        checked[rel] = {
          "exists" => true,
          "sha256" => Digest::SHA256.hexdigest(raw),
          "forbidden_tokens" => f_tokens
        }
      end

      {
        "status" => forbidden.empty? ? "passed" : "failed",
        "leanruby_files_scanned" => leanruby_rel.size,
        "forbidden_tokens" => forbidden,
        "files" => checked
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
      all_theorems = AREA_MODULES.flat_map { |m| m.fetch("theorems") }

      lines = AREA_MODULES.map { |m| "import #{m.fetch('lean_module')}" }
      lines << ""
      all_theorems.each { |thm| lines << "#print axioms #{thm}" }
      audit_lean = File.join(output_dir, "polyglot_py_java_kt_axioms_audit.lean")
      File.binwrite(audit_lean, lines.join("\n") + "\n")

      stdout, stderr, status = Open3.capture3("lake", "env", "lean", audit_lean, chdir: root)
      parsed = parse_axiom_output("#{stdout}\n#{stderr}")

      theorem_results = {}
      nonstandard = []
      missing = []
      all_theorems.each do |thm|
        if parsed.key?(thm)
          axioms = parsed[thm]
          bad = axioms - ALLOWED_AXIOMS
          nonstandard << "#{thm}:#{bad.join(',')}" unless bad.empty?
          theorem_results[thm] = { "axioms" => axioms, "standard_only" => bad.empty? }
        else
          missing << thm
          theorem_results[thm] = { "axioms" => nil, "standard_only" => false }
        end
      end

      proved = status.exitstatus == 0 &&
               static["status"] == "passed" &&
               missing.empty? &&
               nonstandard.empty? &&
               theorem_results.size == all_theorems.size

      {
        "status" => proved ? "proved" : "rejected",
        "exit_status" => status.exitstatus,
        "module_count" => AREA_MODULES.size,
        "leanruby_files_scanned" => static["leanruby_files_scanned"],
        "expected_theorems" => all_theorems.size,
        "verified_theorems" => theorem_results.values.count { |r| r["standard_only"] },
        "forbidden_tokens" => static["forbidden_tokens"],
        "missing_theorems" => missing,
        "nonstandard_axioms" => nonstandard,
        "static_files" => static["files"],
        "theorems" => theorem_results
      }
    end

    def scan_pii_leaks(text)
      str = text.to_s
      leaks = []
      PII_PATTERNS.each do |label, pattern|
        leaks << label if str.match?(pattern)
      end
      leaks
    end

    def run_runtime_probes(output_dir, root: repo_root)
      probes = {}

      # W225: Multi-target 0-partial emitter + 4-way live differential (CRuby, CPython, OpenJDK 21, Kotlin 2.2.21)
      w225_dir = File.join(output_dir, "probe_w225")
      FileUtils.mkdir_p(w225_dir)
      w225_res = MultiTargetEmitter.run_audit(w225_dir, root: root, run_runtime: true)
      diff = w225_res.fetch("four_way_differential", {})
      probes["W225_multi_target_emitter"] = {
        "status" => (w225_res["status"] == "verified" &&
                     w225_res.dig("lean_audit", "total_partial_count") == 0 &&
                     diff["status"] == "verified" &&
                     diff["cases_agreed"].to_i == 28 &&
                     diff["mismatches"] == []) ? "verified" : "unknown",
        "total_partial_count" => w225_res.dig("lean_audit", "total_partial_count"),
        "programs_count" => diff["programs_count"],
        "cases_agreed" => diff["cases_agreed"],
        "cases_total" => diff["cases_total"],
        "runtimes" => diff["runtimes"]
      }

      # W226: Live CPython 3.12 deep verification (positive, refuted, fail-closed)
      w226_ok_dir = File.join(output_dir, "probe_w226_ok")
      w226_ref_dir = File.join(output_dir, "probe_w226_ref")
      w226_unk_dir = File.join(output_dir, "probe_w226_unk")
      [w226_ok_dir, w226_ref_dir, w226_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w226_ok = PythonDeepVerification.analyze({ "scenario" => "cpython_ast_dis_and_pytest_verification" }, w226_ok_dir)
      w226_ref = PythonDeepVerification.analyze({ "scenario" => "python_monkey_patch_and_zero_div_counterexample" }, w226_ref_dir)
      w226_unk = PythonDeepVerification.analyze({ "scenario" => "python_arbitrary_eval_and_opaque_c_ext_fail_closed" }, w226_unk_dir)
      probes["W226_python_deep_verification"] = {
        "status" => (w226_ok["status"] == "checked" &&
                     w226_ok.dig("certificate", "status") == "proved" &&
                     w226_ref["status"] == "refuted" &&
                     w226_ref.dig("certificate", "status") == "proved" &&
                     w226_unk["status"] == "unknown" &&
                     w226_unk.dig("certificate", "status") == "proved") ? "verified" : "unknown",
        "positive_status" => w226_ok["status"],
        "counterexample_status" => w226_ref["status"],
        "fail_closed_status" => w226_unk["status"]
      }

      # W227: Live OpenJDK 21 deep verification (positive, refuted, fail-closed)
      w227_ok_dir = File.join(output_dir, "probe_w227_ok")
      w227_ref_dir = File.join(output_dir, "probe_w227_ref")
      w227_unk_dir = File.join(output_dir, "probe_w227_unk")
      [w227_ok_dir, w227_ref_dir, w227_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w227_ok = JavaDeepVerification.run({ "scenario" => "jvm_javac_javap_bytecode_refinement" }, w227_ok_dir)
      w227_ref = JavaDeepVerification.run({ "scenario" => "java_int32_overflow_and_div_zero_counterexample" }, w227_ref_dir)
      w227_unk = JavaDeepVerification.run({ "scenario" => "java_reflection_and_opaque_jni_fail_closed" }, w227_unk_dir)
      probes["W227_java_deep_verification"] = {
        "status" => (w227_ok["status"] == "checked" &&
                     w227_ok.dig("certificate", "status") == "proved" &&
                     w227_ref["status"] == "refuted" &&
                     w227_ref.dig("certificate", "status") == "proved" &&
                     w227_unk["status"] == "unknown" &&
                     w227_unk.dig("certificate", "status") == "proved") ? "verified" : "unknown",
        "positive_status" => w227_ok["status"],
        "counterexample_status" => w227_ref["status"],
        "fail_closed_status" => w227_unk["status"]
      }

      # W228: Live Kotlin 2.2.21 + kotlinx-coroutines 1.8.0 deep verification (positive, refuted, fail-closed)
      w228_ok_dir = File.join(output_dir, "probe_w228_ok")
      w228_ref_dir = File.join(output_dir, "probe_w228_ref")
      w228_unk_dir = File.join(output_dir, "probe_w228_unk")
      [w228_ok_dir, w228_ref_dir, w228_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w228_ok = KotlinDeepVerification.analyze({ "scenario" => "kotlin_coroutines_mutex_conservation" }, w228_ok_dir)
      w228_ref = KotlinDeepVerification.analyze({ "scenario" => "kotlin_bang_npe_and_int32_wrap_counterexample" }, w228_ref_dir)
      w228_unk = KotlinDeepVerification.analyze({ "scenario" => "kotlin_java_platform_type_and_reflection_fail_closed" }, w228_unk_dir)
      probes["W228_kotlin_deep_verification"] = {
        "status" => (w228_ok["status"] == "checked" &&
                     w228_ok.dig("certificate", "status") == "proved" &&
                     w228_ref["status"] == "refuted" &&
                     w228_ref.dig("certificate", "status") == "proved" &&
                     w228_unk["status"] == "unknown" &&
                     w228_unk.dig("certificate", "status") == "proved") ? "verified" : "unknown",
        "positive_status" => w228_ok["status"],
        "counterexample_status" => w228_ref["status"],
        "fail_closed_status" => w228_unk["status"]
      }

      probes
    end

    def run_audit(output_dir, root: repo_root, file_overrides: {}, run_runtime: true)
      FileUtils.mkdir_p(output_dir)
      lean_audit = audit_lean_axioms(output_dir, root: root, file_overrides: file_overrides)
      runtime_probes = run_runtime ? run_runtime_probes(output_dir, root: root) : {}

      runtime_ok = !run_runtime || (runtime_probes.size == 4 &&
                                    runtime_probes.values.all? { |p| p["status"] == "verified" })
      all_ok = lean_audit["status"] == "proved" && runtime_ok

      report = {
        "schema_version" => 1,
        "audit_scope" => "polyglot_py_java_kt_w225_w229",
        "status" => all_ok ? "verified_bounded" : "rejected",
        "account_id_redacted" => true,
        "user_paths_redacted" => true,
        "normative_approved" => false,
        "human_understanding_evaluation" => "not_run",
        "whole_program_unconditional_decision" => "unknown",
        "runtime" => RUBY_DESCRIPTION,
        "lean_axiom_audit" => lean_audit,
        "runtime_probes" => runtime_probes,
        "areas" => AREA_MODULES,
        "honest_boundaries" => HONEST_BOUNDARIES.dup
      }

      serialized = JSON.pretty_generate(report)
      leaks = scan_pii_leaks(serialized)
      unless leaks.empty?
        report["status"] = "rejected"
        report["pii_leak_detected"] = leaks
        serialized = JSON.pretty_generate(report)
      end

      File.binwrite(File.join(output_dir, "polyglot_py_java_kt_audit.json"), serialized)
      report
    end

    def cli(argv)
      return 2 unless argv.length == 1
      return 2 if argv[0].nil? || argv[0].strip.empty? || argv[0].start_with?("-")

      output_dir = argv[0]
      report = run_audit(output_dir)
      puts JSON.generate({
        "status" => report["status"],
        "account_id_redacted" => report["account_id_redacted"],
        "user_paths_redacted" => report["user_paths_redacted"],
        "normative_approved" => report["normative_approved"],
        "human_understanding_evaluation" => report["human_understanding_evaluation"],
        "whole_program_unconditional_decision" => report["whole_program_unconditional_decision"],
        "leanruby_files_scanned" => report.dig("lean_axiom_audit", "leanruby_files_scanned"),
        "lean_modules" => report.dig("lean_axiom_audit", "module_count"),
        "lean_theorems" => report.dig("lean_axiom_audit", "verified_theorems"),
        "areas_verified" => report.fetch("runtime_probes").values.count { |p| p["status"] == "verified" },
        "areas_total" => report.fetch("runtime_probes").size
      })
      report["status"] == "verified_bounded" ? 0 : 1
    end
  end
end
