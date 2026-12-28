# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "tmpdir"
require_relative "cap_frontend_zero_partial"
require_relative "e2e_compiler_bridge"
require_relative "compiler_higher_order_poly"
require_relative "rspec_hierarchy_request_extract"
require_relative "stateful_multi_method_cegis"
require_relative "extended_domain_ambiguity"

module RailsFormal
  # W235: Unified Track A + Track C Verification Auditor (W230-W235).
  # Audits:
  #   1. Zero `partial` and zero proof-escape tokens across ALL `.lean` files in `LeanRuby/`
  #      (all 55 files, including `EndToEndBridgeProofs.lean`) plus zero forbidden tokens
  #      across all 5 new W230-W234 Lean proof modules
  #   2. Batched `lake env lean` `#print axioms` audit across all 30 new core theorems
  #      (6 W230 + 6 W231 + 6 W232 + 6 W233 + 6 W234), standard axioms only
  #   3. Live runtime probes across all 5 tracks:
  #      - W230: Production E2E compiler bridge (live Lean emission + Prism + CRuby 3.4.13 YARV, >= 22 vectors)
  #      - W231: Higher-order functions, mutual recursion trampoline, polymorphism & Hash/Array ops
  #      - W232: RSpec hierarchy (`shared_examples`/`subject`/`before`/`after`) & Rails 8 request specs
  #      - W233: Cross-method stateful ActiveRecord SQLite WAL length-k sequence CEGIS
  #      - W234: Extended domain ambiguity (`BigDecimal`, DateTime/TZ, Array/Hash)
  #   4. Zero PII/Account-ID/token/user-home-path leaks and strict honest boundaries.
  module TrackAcAudit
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
      LeanRuby/Emit/EndToEndBridgeProofs.lean
      Rails/CompilerHigherOrderPoly.lean
      Rails/RspecHierarchyRequestExtract.lean
      Rails/StatefulMultiMethodCegis.lean
      Rails/ExtendedDomainAmbiguity.lean
    ].freeze

    AREA_MODULES = [
      {
        "area_id" => "W230",
        "title" => "Production E2E Compilation Bridge (Core -> Emit -> Parser -> YARV)",
        "lean_module" => "LeanRuby.Emit.EndToEndBridgeProofs",
        "lean_file" => "LeanRuby/Emit/EndToEndBridgeProofs.lean",
        "theorems" => %w[
          LeanRuby.Emit.EndToEndBridge.core_compile_to_printExpr_pure_roundtrip
          LeanRuby.Emit.EndToEndBridge.core_compile_to_printExprTail_selfLoop_exact
          LeanRuby.Emit.EndToEndBridge.emitted_ruby_string_to_yarv_exec_refines_evalCore
          LeanRuby.Emit.EndToEndBridge.compiled_let_and_option_cases_e2e_preserves
          LeanRuby.Emit.EndToEndBridge.compiled_program_with_guards_rejects_bad_boundary_input
          LeanRuby.Emit.EndToEndBridge.unbounded_arbitrary_lean_or_dynamic_ruby_fails_closed
        ]
      },
      {
        "area_id" => "W231",
        "title" => "Higher-Order Functions, Mutual Recursion Trampoline, Polymorphism & Hash/Array Ops",
        "lean_module" => "Rails.CompilerHigherOrderPoly",
        "lean_file" => "Rails/CompilerHigherOrderPoly.lean",
        "theorems" => %w[
          CompilerHigherOrderPoly.hof_map_fusion_and_select_filter_sound
          CompilerHigherOrderPoly.hof_reduce_fold_and_defunctionalization_exact
          CompilerHigherOrderPoly.mutual_rec_trampoline_terminates_and_matches_spec
          CompilerHigherOrderPoly.polymorphic_monoid_and_ord_dict_passing_sound
          CompilerHigherOrderPoly.hash_transform_values_preserves_keys_and_semantics
          CompilerHigherOrderPoly.impure_closure_mutation_or_unbounded_recursion_fails_closed
        ]
      },
      {
        "area_id" => "W232",
        "title" => "RSpec Hierarchy (shared_examples/subject/hooks) & Rails Request Spec Extraction",
        "lean_module" => "Rails.RspecHierarchyRequestExtract",
        "lean_file" => "Rails/RspecHierarchyRequestExtract.lean",
        "theorems" => %w[
          RspecHierarchyRequestExtract.before_hooks_outer_to_inner_and_after_inner_to_outer
          RspecHierarchyRequestExtract.shared_examples_static_expansion_preserves_expectations
          RspecHierarchyRequestExtract.subject_and_let_override_innermost_wins
          RspecHierarchyRequestExtract.request_spec_status_and_db_count_change_sound
          RspecHierarchyRequestExtract.hook_order_mutation_and_auth_bypass_counterexample
          RspecHierarchyRequestExtract.dynamic_shared_examples_or_runtime_loop_fails_closed
        ]
      },
      {
        "area_id" => "W233",
        "title" => "Cross-Method Stateful DB Transition CEGIS (ActiveRecord SQLite WAL)",
        "lean_module" => "Rails.StatefulMultiMethodCegis",
        "lean_file" => "Rails/StatefulMultiMethodCegis.lean",
        "theorems" => %w[
          StatefulMultiMethodCegis.trace_version_space_sound_and_complete
          StatefulMultiMethodCegis.distinguishing_sequence_witness_strictly_shrinks
          StatefulMultiMethodCegis.available_vs_total_balance_length3_sequence_distinguishes
          StatefulMultiMethodCegis.state_machine_invariant_preserved_across_valid_transitions
          StatefulMultiMethodCegis.invalid_transition_capture_after_cancel_refuted
          StatefulMultiMethodCegis.budget_exhausted_or_opaque_callback_fails_closed_non_normative
        ]
      },
      {
        "area_id" => "W234",
        "title" => "Extended Domain Ambiguity (BigDecimal Rounding, DateTime/TZ, Array/Hash)",
        "lean_module" => "Rails.ExtendedDomainAmbiguity",
        "lean_file" => "Rails/ExtendedDomainAmbiguity.lean",
        "theorems" => %w[
          ExtendedDomainAmbiguity.bigdecimal_half_up_vs_half_even_midpoint_witness
          ExtendedDomainAmbiguity.bigdecimal_rounding_agrees_off_midpoint_all_int
          ExtendedDomainAmbiguity.datetime_inclusive_vs_exclusive_and_tz_midnight_witness
          ExtendedDomainAmbiguity.array_list_multiset_set_strict_hierarchy_witnesses
          ExtendedDomainAmbiguity.hash_merge_left_vs_right_collision_witness
          ExtendedDomainAmbiguity.unmodeled_nan_dst_or_custom_cmp_fails_closed
        ]
      }
    ].freeze

    HONEST_BOUNDARIES = {
      "unbounded_lean_compilation" => "unknown",
      "dynamic_ruby_monkey_patch" => "unknown",
      "impure_closure_mutation_and_impredicative_poly" => "unknown",
      "dynamic_shared_examples_and_runtime_it_loops" => "unknown",
      "arbitrary_external_rack_middleware" => "unknown",
      "opaque_external_webhook_callbacks" => "unknown",
      "ieee754_nan_and_infinity_semantics" => "unknown",
      "tzdb_dst_and_locale_transitions" => "unknown",
      "arbitrary_custom_ruby_comparators" => "unknown",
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
      audit_lean = File.join(output_dir, "track_ac_axioms_audit.lean")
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

      # W230: Production E2E compiler bridge (live Lean + Prism + CRuby 3.4.13 YARV)
      w230_dir = File.join(output_dir, "probe_w230")
      FileUtils.mkdir_p(w230_dir)
      w230_res = E2eCompilerBridge.run_audit(w230_dir, root: root, run_runtime: true)
      lp = w230_res.fetch("live_probes", {})
      probes["W230_e2e_compiler_bridge"] = {
        "status" => (w230_res["status"] == "verified" &&
                     w230_res["total_partial_count"] == 0 &&
                     lp["status"] == "verified" &&
                     lp["cases_passed"].to_i >= 22 &&
                     lp["cases_passed"] == lp["cases_total"]) ? "verified" : "unknown",
        "total_partial_count" => w230_res["total_partial_count"],
        "cases_passed" => lp["cases_passed"],
        "cases_total" => lp["cases_total"],
        "yarv_iseq_compiled" => lp["yarv_iseq_compiled"]
      }

      # W231: Higher-order functions, mutual recursion trampoline, polymorphism & Hash/Array ops
      w231_ok_dir = File.join(output_dir, "probe_w231_ok")
      w231_ref_dir = File.join(output_dir, "probe_w231_ref")
      w231_unk_dir = File.join(output_dir, "probe_w231_unk")
      [w231_ok_dir, w231_ref_dir, w231_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w231_ok = CompilerHigherOrderPoly.analyze({ "scenario" => "hof_array_map_select_reduce_and_hash_transform" }, w231_ok_dir)
      w231_ref = CompilerHigherOrderPoly.analyze({ "scenario" => "impure_closure_mutation_counterexample" }, w231_ref_dir)
      w231_unk = CompilerHigherOrderPoly.analyze({ "scenario" => "unbounded_dynamic_proc_or_impredicative_fail_closed" }, w231_unk_dir)
      probes["W231_compiler_higher_order_poly"] = {
        "status" => (w231_ok["status"] == "checked" &&
                     w231_ok.dig("certificate", "status") == "proved" &&
                     w231_ref["status"] == "refuted" &&
                     w231_ref.dig("certificate", "status") == "proved" &&
                     w231_unk["status"] == "unknown" &&
                     w231_unk.dig("certificate", "status") == "proved") ? "verified" : "unknown",
        "positive_status" => w231_ok["status"],
        "counterexample_status" => w231_ref["status"],
        "fail_closed_status" => w231_unk["status"]
      }

      # W232: RSpec hierarchy & Rails 8 request spec extraction
      w232_ok_dir = File.join(output_dir, "probe_w232_ok")
      w232_ref_dir = File.join(output_dir, "probe_w232_ref")
      w232_unk_dir = File.join(output_dir, "probe_w232_unk")
      [w232_ok_dir, w232_ref_dir, w232_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w232_ok = RspecHierarchyRequestExtract.analyze({ "scenario" => "rails_request_spec_status_json_db_change" }, w232_ok_dir)
      w232_ref = RspecHierarchyRequestExtract.analyze({ "scenario" => "rails_request_auth_bypass_counterexample" }, w232_ref_dir)
      w232_unk = RspecHierarchyRequestExtract.analyze({ "scenario" => "rspec_dynamic_shared_examples_fail_closed" }, w232_unk_dir)
      probes["W232_rspec_hierarchy_request_extract"] = {
        "status" => (w232_ok["status"] == "checked" &&
                     w232_ok.dig("certificate", "status") == "proved" &&
                     w232_ref["status"] == "refuted" &&
                     w232_ref.dig("certificate", "status") == "proved" &&
                     w232_unk["status"] == "unknown" &&
                     w232_unk.dig("certificate", "status") == "proved") ? "verified" : "unknown",
        "positive_status" => w232_ok["status"],
        "counterexample_status" => w232_ref["status"],
        "fail_closed_status" => w232_unk["status"]
      }

      # W233: Cross-method stateful ActiveRecord SQLite WAL CEGIS
      w233_ok_dir = File.join(output_dir, "probe_w233_ok")
      w233_ref_dir = File.join(output_dir, "probe_w233_ref")
      w233_unk_dir = File.join(output_dir, "probe_w233_unk")
      [w233_ok_dir, w233_ref_dir, w233_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w233_ok = StatefulMultiMethodCegis.analyze({ "scenario" => "cegis_length3_sequence_separates_available_vs_total_balance" }, w233_ok_dir)
      w233_ref = StatefulMultiMethodCegis.analyze({ "scenario" => "buggy_capture_after_cancel_counterexample" }, w233_ref_dir)
      w233_unk = StatefulMultiMethodCegis.analyze({ "scenario" => "cegis_budget_exhausted_and_opaque_callback_fail_closed" }, w233_unk_dir)
      probes["W233_stateful_multi_method_cegis"] = {
        "status" => (w233_ok["status"] == "checked" &&
                     w233_ok.dig("certificate", "status") == "proved" &&
                     w233_ok["normative_approved"] == false &&
                     w233_ref["status"] == "refuted" &&
                     w233_ref.dig("certificate", "status") == "proved" &&
                     w233_unk["status"] == "unknown" &&
                     w233_unk.dig("certificate", "status") == "proved") ? "verified" : "unknown",
        "positive_status" => w233_ok["status"],
        "counterexample_status" => w233_ref["status"],
        "fail_closed_status" => w233_unk["status"]
      }

      # W234: Extended domain ambiguity (`BigDecimal`, DateTime/TZ, Array/Hash)
      w234_ok_dir = File.join(output_dir, "probe_w234_ok")
      w234_ref_dir = File.join(output_dir, "probe_w234_ref")
      w234_unk_dir = File.join(output_dir, "probe_w234_unk")
      [w234_ok_dir, w234_ref_dir, w234_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w234_ok = ExtendedDomainAmbiguity.analyze({ "scenario" => "bigdecimal_rounding_modes_midpoint_ambiguity" }, w234_ok_dir)
      w234_ref = ExtendedDomainAmbiguity.analyze({ "scenario" => "claimed_equivalence_refuted_by_concrete_witness" }, w234_ref_dir)
      w234_unk = ExtendedDomainAmbiguity.analyze({ "scenario" => "unmodeled_nan_dst_custom_cmp_fail_closed" }, w234_unk_dir)
      probes["W234_extended_domain_ambiguity"] = {
        "status" => (w234_ok["status"] == "checked" &&
                     w234_ok.dig("certificate", "status") == "proved" &&
                     w234_ref["status"] == "refuted" &&
                     w234_ref.dig("certificate", "status") == "proved" &&
                     w234_unk["status"] == "unknown" &&
                     w234_unk.dig("certificate", "status") == "proved") ? "verified" : "unknown",
        "positive_status" => w234_ok["status"],
        "counterexample_status" => w234_ref["status"],
        "fail_closed_status" => w234_unk["status"]
      }

      probes
    end

    def run_audit(output_dir, root: repo_root, file_overrides: {}, run_runtime: true)
      FileUtils.mkdir_p(output_dir)
      lean_audit = audit_lean_axioms(output_dir, root: root, file_overrides: file_overrides)
      runtime_probes = run_runtime ? run_runtime_probes(output_dir, root: root) : {}

      runtime_ok = !run_runtime || (runtime_probes.size == 5 &&
                                    runtime_probes.values.all? { |p| p["status"] == "verified" })
      all_ok = lean_audit["status"] == "proved" && runtime_ok

      report = {
        "schema_version" => 1,
        "audit_scope" => "track_ac_w230_w235",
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

      File.binwrite(File.join(output_dir, "track_ac_audit.json"), serialized)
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
