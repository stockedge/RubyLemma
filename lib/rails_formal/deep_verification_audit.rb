# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "tmpdir"
require_relative "deep_monkey_patch"
require_relative "deep_cext_ffi"
require_relative "deep_cruby_cvm"
require_relative "deep_rails_fullstack"

module RailsFormal
  # W192: Unified Deep Verification Auditor (W188-W192).
  # Audits:
  #   1. Zero forbidden tokens (sorry/admit/axiom/native_decide/unsafe/implemented_by/extern/partial)
  #      across Rails/DeepMonkeyPatch.lean, Rails/DeepCExtFfi.lean,
  #      Rails/DeepCrubyCVm.lean, and Rails/DeepRailsFullstack.lean
  #   2. Batched `lake env lean` `#print axioms` audit on all 24 core theorems
  #      confirming standard axioms only (propext, Classical.choice, Quot.sound, or none)
  #   3. Live runtime probes across all 4 areas on CRuby 3.4.13, real gcc + Fiddle 1.1.6 DLL,
  #      RubyVM::InstructionSequence.compile traces, and Rails 8.0.5.2 7-layer SQLite WAL stack
  #   4. Strict enforcement that mathematically undecidable / open-world / normative boundaries
  #      stay "unknown" and `normative_approved` stays `false`.
  module DeepVerificationAudit
    module_function

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    FORBIDDEN_LEAN_PATTERN = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    AREA_MODULES = [
      {
        "area_id" => "W188",
        "title" => "Closed-World Dynamic Monkey-Patching, MRO, IC Invalidation & BOP Semantics",
        "lean_module" => "Rails.DeepMonkeyPatch",
        "lean_file" => "Rails/DeepMonkeyPatch.lean",
        "theorems" => %w[
          DeepMonkeyPatch.mro_precedence_singleton_prepend_class_include
          DeepMonkeyPatch.alias_method_preserves_old_impl_after_reopen
          DeepMonkeyPatch.inline_cache_invalidated_on_monkeypatch
          DeepMonkeyPatch.bop_fastpath_sound_when_intact
          DeepMonkeyPatch.bop_redefinition_invalidates_fastpath_witness
          DeepMonkeyPatch.unbounded_external_eval_patch_fails_closed
        ]
      },
      {
        "area_id" => "W189",
        "title" => "Source-Available C Extension / FFI & Ruby C API Contract Verification (gcc + Fiddle)",
        "lean_module" => "Rails.DeepCExtFfi",
        "lean_file" => "Rails/DeepCExtFfi.lean",
        "theorems" => %w[
          DeepCExtFfi.value_fixnum_tag_untag_roundtrip
          DeepCExtFfi.rb_gc_guard_preserves_live_object
          DeepCExtFfi.unguarded_pointer_gc_uaf_counterexample
          DeepCExtFfi.bounded_c_array_access_memory_safe
          DeepCExtFfi.rb_raise_cleanup_preserves_resource_balance
          DeepCExtFfi.opaque_binary_without_source_fails_closed
        ]
      },
      {
        "area_id" => "W190",
        "title" => "CRuby C VM (insns.def) Direct C-to-YARV Refinement & Live InstructionSequence Traces",
        "lean_module" => "Rails.DeepCrubyCVm",
        "lean_file" => "Rails/DeepCrubyCVm.lean",
        "theorems" => %w[
          DeepCrubyCVm.c_vm_step_preserves_sp_invariant
          DeepCrubyCVm.c_vm_insn_refines_yarv_step
          DeepCrubyCVm.c_vm_run_refines_yarv_run
          DeepCrubyCVm.c_vm_bop_fallback_preserves_refinement
          DeepCrubyCVm.c_vm_stack_underflow_counterexample
          DeepCrubyCVm.unmodeled_cvm_subsystem_fails_closed
        ]
      },
      {
        "area_id" => "W191",
        "title" => "Fixed Rails 8 Application 7-Layer Assume-Guarantee Full-Stack Verification",
        "lean_module" => "Rails.DeepRailsFullstack",
        "lean_file" => "Rails/DeepRailsFullstack.lean",
        "theorems" => %w[
          DeepRailsFullstack.seven_layer_assume_guarantee_end_to_end_safe
          DeepRailsFullstack.missing_csrf_or_auth_bypass_counterexample
          DeepRailsFullstack.mass_assignment_privilege_escalation_counterexample
          DeepRailsFullstack.db_trigger_defense_in_depth_blocks_raw_sql_bypass
          DeepRailsFullstack.outbox_job_idempotent_under_duplicate_dispatch
          DeepRailsFullstack.arbitrary_unseen_rails_app_without_spec_fails_closed
        ]
      }
    ].freeze

    STRICT_UNKNOWN_BOUNDARIES = {
      "unbounded_external_eval_patching" => "unknown",
      "arbitrary_monkeypatch_equivalence" => "unknown",
      "opaque_binary_shared_library" => "unknown",
      "arbitrary_c_pointer_aliasing" => "unknown",
      "os_kernel_and_hardware_syscalls" => "unknown",
      "full_cruby_c_codebase_unmodeled_subsystems" => "unknown",
      "c_compiler_tcb_gcc_clang" => "unknown",
      "gc_compaction_and_native_thread_gvl" => "unknown",
      "arbitrary_unseen_rails_app_without_spec" => "unknown",
      "unbounded_third_party_gem_internals" => "unknown",
      "normative_business_intent_auto_approval" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    def repo_root
      File.expand_path("../..", __dir__)
    end

    def strip_lean_comments(source)
      out = +""
      i = 0
      len = source.length
      block_depth = 0
      in_str = false
      while i < len
        ch = source[i]
        nxt = source[i + 1]
        if block_depth > 0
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
        elsif in_str
          out << ch
          if ch == "\\" && i + 1 < len
            out << nxt
            i += 2
          elsif ch == "\""
            in_str = false
            i += 1
          else
            i += 1
          end
        else
          if ch == "/" && nxt == "-"
            block_depth = 1
            i += 2
          elsif ch == "-" && nxt == "-"
            while i < len && source[i] != "\n"
              i += 1
            end
          elsif ch == "\""
            in_str = true
            out << ch
            i += 1
          else
            out << ch
            i += 1
          end
        end
      end
      out
    end

    def audit_static_lean_files(root: repo_root, file_overrides: {})
      checked = {}
      forbidden = []

      AREA_MODULES.each do |mod|
        rel = mod.fetch("lean_file")
        abs_path = file_overrides.fetch(rel, File.join(root, rel))
        unless File.file?(abs_path)
          forbidden << "#{rel}:missing_file"
          checked[rel] = { "exists" => false, "forbidden_tokens" => ["missing_file"] }
          next
        end
        raw = File.read(abs_path, encoding: "UTF-8")
        cleaned = strip_lean_comments(raw)
        f_tokens = cleaned.scan(FORBIDDEN_LEAN_PATTERN).flatten.uniq
        f_tokens.each { |tok| forbidden << "#{rel}:#{tok}" }
        checked[rel] = {
          "exists" => true,
          "sha256" => Digest::SHA256.hexdigest(raw),
          "forbidden_tokens" => f_tokens
        }
      end

      {
        "status" => forbidden.empty? ? "passed" : "failed",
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
      audit_lean = File.join(output_dir, "deep_verification_axioms_audit.lean")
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
        "expected_theorems" => all_theorems.size,
        "verified_theorems" => theorem_results.values.count { |r| r["standard_only"] },
        "forbidden_tokens" => static["forbidden_tokens"],
        "missing_theorems" => missing,
        "nonstandard_axioms" => nonstandard,
        "static_files" => static["files"],
        "theorems" => theorem_results
      }
    end

    def run_runtime_probes(output_dir)
      probes = {}

      # W188: Closed-world dynamic monkey-patching, MRO, IC invalidation, BOP child process
      w188_mro_dir = File.join(output_dir, "probe_w188_mro")
      w188_bop_dir = File.join(output_dir, "probe_w188_bop")
      w188_unk_dir = File.join(output_dir, "probe_w188_unk")
      [w188_mro_dir, w188_bop_dir, w188_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w188_mro = DeepMonkeyPatch.evaluate({ "scenario" => "mro_precedence_hierarchy" }, w188_mro_dir)
      w188_bop = DeepMonkeyPatch.evaluate({ "scenario" => "bop_integer_plus_redefinition_witness" }, w188_bop_dir)
      w188_unk = DeepMonkeyPatch.evaluate(
        { "scenario" => "external_eval_patch_fail_closed", "has_external_eval_patch" => true, "source" => "eval('1')" },
        w188_unk_dir
      )
      probes["W188_deep_monkey_patch"] = {
        "status" => (w188_mro["status"] == "checked" &&
                     w188_mro.dig("certificate", "status") == "proved" &&
                     w188_bop["status"] == "checked" &&
                     w188_bop.dig("certificate", "status") == "proved" &&
                     w188_unk["status"] == "unknown" &&
                     w188_mro["unbounded_external_eval_patching"] == "unknown") ? "verified" : "unknown",
        "mro_status" => w188_mro["status"],
        "bop_witness_status" => w188_bop["status"],
        "external_eval_fail_closed" => w188_unk["status"],
        "unbounded_external_eval_patching" => w188_mro["unbounded_external_eval_patching"]
      }

      # W189: Source-available C extension / FFI with real gcc -O2 -shared DLL & Fiddle 1.1.6
      w189_ok_dir = File.join(output_dir, "probe_w189_ok")
      w189_uaf_dir = File.join(output_dir, "probe_w189_uaf")
      w189_unk_dir = File.join(output_dir, "probe_w189_unk")
      [w189_ok_dir, w189_uaf_dir, w189_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w189_ok = DeepCExtFfi.analyze({ "scenario" => "fixnum_tagging_and_safe_arith_ffi" }, w189_ok_dir)
      w189_uaf = DeepCExtFfi.analyze({ "scenario" => "unguarded_gc_uaf_detected" }, w189_uaf_dir)
      w189_unk = DeepCExtFfi.analyze({ "scenario" => "opaque_binary_dll_fail_closed", "has_c_source" => false }, w189_unk_dir)
      probes["W189_deep_cext_ffi"] = {
        "status" => (w189_ok["status"] == "checked_proved" &&
                     w189_ok.dig("certificate", "status") == "proved" &&
                     w189_uaf["status"] == "refuted" &&
                     w189_uaf.dig("certificate", "status") == "proved" &&
                     w189_unk["status"] == "unknown" &&
                     w189_unk.dig("certificate", "status") == "proved" &&
                     w189_ok["opaque_binary_shared_library"] == "unknown") ? "verified" : "unknown",
        "fixnum_ffi_status" => w189_ok["status"],
        "uaf_counterexample" => w189_uaf["status"],
        "opaque_binary_fail_closed" => w189_unk["status"],
        "opaque_binary_shared_library" => w189_ok["opaque_binary_shared_library"]
      }

      # W190: CRuby insns.def C-to-YARV refinement across real RubyVM::InstructionSequence traces
      w190_ok_dir = File.join(output_dir, "probe_w190_ok")
      w190_trap_dir = File.join(output_dir, "probe_w190_trap")
      w190_unk_dir = File.join(output_dir, "probe_w190_unk")
      [w190_ok_dir, w190_trap_dir, w190_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w190_ok = DeepCrubyCVm.analyze({ "scenario" => "arithmetic_and_locals_refinement" }, w190_ok_dir)
      w190_trap = DeepCrubyCVm.analyze({ "scenario" => "stack_underflow_trap_witness" }, w190_trap_dir)
      w190_unk = DeepCrubyCVm.analyze({ "scenario" => "unmodeled_gc_compaction_fail_closed" }, w190_unk_dir)
      probes["W190_deep_cruby_cvm"] = {
        "status" => (w190_ok["status"] == "checked" &&
                     w190_ok.dig("certificate", "status") == "proved" &&
                     w190_trap["status"] == "refuted" &&
                     w190_trap.dig("certificate", "status") == "proved" &&
                     w190_unk["status"] == "unknown" &&
                     w190_unk.dig("certificate", "status") == "proved" &&
                     w190_ok["full_cruby_c_codebase_unmodeled_subsystems"] == "unknown") ? "verified" : "unknown",
        "arith_locals_status" => w190_ok["status"],
        "stack_underflow_counterexample" => w190_trap["status"],
        "gc_compaction_fail_closed" => w190_unk["status"],
        "full_cruby_c_codebase_unmodeled_subsystems" => w190_ok["full_cruby_c_codebase_unmodeled_subsystems"]
      }

      # W191: Fixed Rails 8 7-layer Assume-Guarantee fullstack verification on real SQLite WAL
      w191_ok_dir = File.join(output_dir, "probe_w191_ok")
      w191_csrf_dir = File.join(output_dir, "probe_w191_csrf")
      w191_unk_dir = File.join(output_dir, "probe_w191_unk")
      [w191_ok_dir, w191_csrf_dir, w191_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w191_ok = DeepRailsFullstack.run({ "scenario" => "full_seven_layer_safe_request" }, w191_ok_dir)
      w191_csrf = DeepRailsFullstack.run({ "scenario" => "csrf_auth_bypass_counterexample" }, w191_csrf_dir)
      w191_unk = DeepRailsFullstack.run(
        { "scenario" => "arbitrary_unseen_rails_app_fail_closed", "has_explicit_spec" => false },
        w191_unk_dir
      )
      probes["W191_deep_rails_fullstack"] = {
        "status" => (w191_ok["status"] == "checked" &&
                     w191_ok.dig("certificate", "status") == "proved" &&
                     w191_ok["normative_approved"] == false &&
                     w191_csrf["status"] == "refuted" &&
                     w191_csrf.dig("certificate", "status") == "proved" &&
                     w191_unk["status"] == "unknown" &&
                     w191_ok["arbitrary_unseen_rails_app_without_spec"] == "unknown") ? "verified" : "unknown",
        "seven_layer_safe_status" => w191_ok["status"],
        "csrf_bypass_counterexample" => w191_csrf["status"],
        "unseen_rails_app_fail_closed" => w191_unk["status"],
        "normative_approved" => w191_ok["normative_approved"],
        "arbitrary_unseen_rails_app_without_spec" => w191_ok["arbitrary_unseen_rails_app_without_spec"]
      }

      probes
    end

    def run_audit(output_dir, root: repo_root, file_overrides: {}, run_runtime: true)
      FileUtils.mkdir_p(output_dir)
      lean_audit = audit_lean_axioms(output_dir, root: root, file_overrides: file_overrides)
      runtime_probes = run_runtime ? run_runtime_probes(output_dir) : {}

      runtime_ok = !run_runtime || (runtime_probes.size == 4 &&
                                    runtime_probes.values.all? { |p| p["status"] == "verified" })
      all_ok = lean_audit["status"] == "proved" && runtime_ok

      report = {
        "schema_version" => 1,
        "audit_scope" => "deep_verification_expansion_w188_w192",
        "status" => all_ok ? "verified_bounded" : "rejected",
        "normative_approved" => false,
        "whole_program_unconditional_decision" => "unknown",
        "runtime" => RUBY_DESCRIPTION,
        "lean_axiom_audit" => lean_audit,
        "runtime_probes" => runtime_probes,
        "areas" => AREA_MODULES,
        "strict_unknown_boundaries" => STRICT_UNKNOWN_BOUNDARIES.dup
      }
      File.binwrite(File.join(output_dir, "deep_verification_audit.json"), JSON.pretty_generate(report))
      report
    end

    def cli(argv)
      return 2 unless argv.length == 1

      output_dir = argv[0]
      report = run_audit(output_dir)
      puts JSON.generate({
        "status" => report["status"],
        "normative_approved" => report["normative_approved"],
        "whole_program_unconditional_decision" => report["whole_program_unconditional_decision"],
        "lean_modules" => report.dig("lean_axiom_audit", "module_count"),
        "lean_theorems" => report.dig("lean_axiom_audit", "verified_theorems"),
        "areas_verified" => report.fetch("runtime_probes").values.count { |p| p["status"] == "verified" },
        "areas_total" => report.fetch("runtime_probes").size
      })
      report["status"] == "verified_bounded" ? 0 : 1
    end
  end
end
