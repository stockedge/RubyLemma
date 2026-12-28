# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "rubygems"
require "tmpdir"
require_relative "cap_frontend_zero_partial"
require_relative "ogis_llm_subsumption"
require_relative "rspec_factory_stub_assumptions"
require_relative "spec_to_pbt_and_stale_sync"
require_relative "external_oss_ogis_benchmark"
require_relative "rust_deep_verification"
require_relative "five_lang_differential"

module RailsFormal
  # W242: Unified Zenn Vision (P1-P6) + Rust 1.96.1 Complete Auditor (W236-W242).
  # Audits:
  #   1. Zero `partial` and zero proof-escape tokens across ALL `.lean` files in `LeanRuby/`
  #      (all 57 files, including `RustTarget.lean` & `RustTargetProofs.lean`) plus zero
  #      forbidden tokens across all 7 new W236-W241 Lean files
  #   2. Batched `lake env lean` `#print axioms` audit across all 36 new core theorems
  #      (6 W236 + 6 W237 + 6 W238 + 6 W239 + 6 W240 + 6 W241), standard axioms only
  #   3. Live runtime probes across all 6 tracks (W236-W241) + `bin/rubylemma` CLI + `rubylemma.gemspec`
  #   4. Zero PII/Account-ID/token/user-home-path leaks and strict honest boundaries.
  module ZennRustCompleteAudit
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
      LeanRuby/Emit/RustTarget.lean
      LeanRuby/Emit/RustTargetProofs.lean
      Rails/OgisLlmSubsumption.lean
      Rails/RspecFactoryStubAssumptions.lean
      Rails/SpecToPbtAndStaleSync.lean
      Rails/ExternalOssOgisBenchmark.lean
      Rails/RustDeepVerification.lean
    ].freeze

    AREA_MODULES = [
      {
        "area_id" => "W236",
        "title" => "Zenn OGIS LLM Candidate/Property Subsumption, Disambiguation & RSpec Writeback",
        "lean_module" => "Rails.OgisLlmSubsumption",
        "lean_file" => "Rails/OgisLlmSubsumption.lean",
        "theorems" => %w[
          OgisLlmSubsumption.spec_subsumes_examples_and_general_properties
          OgisLlmSubsumption.candidates_distinguished_at_101_10
          OgisLlmSubsumption.hallucinated_llm_candidate_rejected_by_examples
          OgisLlmSubsumption.human_disambiguation_writeback_eliminates_rival
          OgisLlmSubsumption.approved_spec_requires_explicit_human_signature
          OgisLlmSubsumption.unproved_llm_proposal_or_empty_candidates_fails_closed
        ]
      },
      {
        "area_id" => "W237",
        "title" => "FactoryBot, let!, and Bounded Stub Assumptions Extractor",
        "lean_module" => "Rails.RspecFactoryStubAssumptions",
        "lean_file" => "Rails/RspecFactoryStubAssumptions.lean",
        "theorems" => %w[
          RspecFactoryStubAssumptions.factory_trait_and_override_precedence_exact
          RspecFactoryStubAssumptions.let_bang_persists_record_before_example
          RspecFactoryStubAssumptions.bounded_stub_yields_conditional_assumed_property
          RspecFactoryStubAssumptions.stub_assumption_does_not_imply_unconditional_truth
          RspecFactoryStubAssumptions.stub_vs_real_collaborator_divergence_counterexample
          RspecFactoryStubAssumptions.any_instance_or_message_chain_mock_fails_closed
        ]
      },
      {
        "area_id" => "W238",
        "title" => "Approved Spec -> Ruby PBT Generator & PR Stale Auto-Reverification",
        "lean_module" => "Rails.SpecToPbtAndStaleSync",
        "lean_file" => "Rails/SpecToPbtAndStaleSync.lean",
        "theorems" => %w[
          SpecToPbtAndStaleSync.generated_pbt_includes_all_boundaries_and_distinguishing_inputs
          SpecToPbtAndStaleSync.pbt_shrinker_terminates_and_preserves_failure
          SpecToPbtAndStaleSync.digest_mutation_forces_stale_status
          SpecToPbtAndStaleSync.pr_boundary_diff_detects_exact_shift_witness
          SpecToPbtAndStaleSync.stale_reverification_catches_mutated_impl_violation
          SpecToPbtAndStaleSync.unapproved_or_nondeterministic_pbt_fails_closed
        ]
      },
      {
        "area_id" => "W239",
        "title" => "3 Real MIT OSS Repo OGIS & 54-Question Measured QA Benchmark",
        "lean_module" => "Rails.ExternalOssOgisBenchmark",
        "lean_file" => "Rails/ExternalOssOgisBenchmark.lean",
        "theorems" => %w[
          ExternalOssOgisBenchmark.spec_only_gate_zero_hallucination_across_3_repos
          ExternalOssOgisBenchmark.measured_spec_lines_strictly_below_full_source
          ExternalOssOgisBenchmark.three_repo_54q_totals_and_accounting_exact
          ExternalOssOgisBenchmark.unguarded_guessing_arm_hallucination_counterexample
          ExternalOssOgisBenchmark.dynamic_metaprog_question_forces_abstention_unknown
          ExternalOssOgisBenchmark.benchmark_preserves_not_run_human_eval_and_non_normative
        ]
      },
      {
        "area_id" => "W240",
        "title" => "Rust 1.96.1 Deep Verification Stack (Borrow Checker, checked_add, Arc<Mutex>, unsafe fail-closed)",
        "lean_module" => "Rails.RustDeepVerification",
        "lean_file" => "Rails/RustDeepVerification.lean",
        "theorems" => %w[
          RustDeepVerification.ownership_use_after_move_and_mut_alias_rejected
          RustDeepVerification.rust_i32_wrapping_overflow_vs_checked_add_exact
          RustDeepVerification.rust_option_result_exhaustive_match_sound
          RustDeepVerification.rust_arc_mutex_ordered_conservation_vs_deadlock_cycle
          RustDeepVerification.rust_safe_slice_bounds_check_prevents_oob
          RustDeepVerification.rust_unsafe_raw_ptr_or_opaque_ffi_fails_closed
        ]
      },
      {
        "area_id" => "W241",
        "title" => "Total (0 partial) Lean 4 -> Safe Rust Emitter & 5-Way Live Differential (Ruby/Python/Java/Kotlin/Rust)",
        "lean_module" => "LeanRuby.Emit.RustTargetProofs",
        "lean_file" => "LeanRuby/Emit/RustTargetProofs.lean",
        "theorems" => %w[
          LeanRuby.Emit.RustTarget.emitRustExpr_arith_and_cmp_exact
          LeanRuby.Emit.RustTarget.emitRustExpr_branch_and_let_exact
          LeanRuby.Emit.RustTarget.emitRustExpr_div_mod_abs_exact
          LeanRuby.Emit.RustTarget.emitRustModule_emits_fn_signatures_no_unsafe
          LeanRuby.Emit.RustTarget.emitFiveTargets_cross_language_agreement_core_arith
          LeanRuby.Emit.RustTarget.emitRustModule_rejects_empty_or_bad_ident
        ]
      }
    ].freeze

    HONEST_BOUNDARIES = {
      "unparsed_llm_free_text_semantics" => "unknown",
      "any_instance_of_stubs" => "unknown",
      "receive_message_chain_stubs" => "unknown",
      "untested_inputs_beyond_finite_pbt_trials" => "unknown",
      "arbitrary_unseen_oss_rails_app_without_spec" => "unknown",
      "rustc_llvm_backend_tcb" => "unknown",
      "arbitrary_unsafe_rust_and_ffi" => "unknown",
      "full_arbitrary_polyglot_equivalence" => "unknown",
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
      audit_lean = File.join(output_dir, "zenn_rust_complete_axioms_audit.lean")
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

    REQUIRED_GEM_FILES = %w[
      bin/rubylemma
      lib/rails_formal/zenn_rust_complete_audit.rb
      lib/rails_formal/guard_replay.lean
      lib/rails_formal/delivery_witness.lean
      lib/rails_formal/eval_scope.lean
      lib/rails_formal/trace_witness.lean
      tools/zenn_rust_complete_audit.rb
    ].freeze

    def check_packaging(root: repo_root)
      gemspec_path = File.join(root, "rubylemma.gemspec")
      bin_path = File.join(root, "bin", "rubylemma")
      spec = File.file?(gemspec_path) ? Gem::Specification.load(gemspec_path) : nil
      packaged = !spec.nil? && REQUIRED_GEM_FILES.all? { |rel| spec.files.include?(rel) }
      ver_out, _ver_err, ver_st = Open3.capture3(RbConfig.ruby, bin_path, "--version", chdir: root)
      expected_version = spec ? "rubylemma #{spec.version}" : nil
      ok = !spec.nil? &&
           spec.name == "rubylemma" &&
           spec.license == "MIT" &&
           spec.executables.include?("rubylemma") &&
           packaged &&
           File.file?(bin_path) &&
           ver_st.exitstatus == 0 &&
           ver_out.strip == expected_version
      {
        "status" => ok ? "verified" : "unknown",
        "gem_name" => spec&.name,
        "gem_version" => spec&.version&.to_s,
        "gem_license" => spec&.license,
        "gem_files_present" => packaged,
        "bin_cli_version" => ver_out.strip
      }
    end

    def run_runtime_probes(output_dir, root: repo_root)
      probes = {}

      # W236: Zenn OGIS LLM candidate/property subsumption + RSpec writeback
      w236_ok_dir = File.join(output_dir, "probe_w236_ok")
      w236_ref_dir = File.join(output_dir, "probe_w236_ref")
      w236_unk_dir = File.join(output_dir, "probe_w236_unk")
      [w236_ok_dir, w236_ref_dir, w236_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w236_ok = OgisLlmSubsumption.analyze({ "scenario" => "zenn_discount_full_ogis_discover_and_writeback" }, w236_ok_dir)
      w236_ref = OgisLlmSubsumption.analyze({ "scenario" => "hallucinated_llm_candidate_refuted_counterexample" }, w236_ref_dir)
      w236_unk = OgisLlmSubsumption.analyze({ "scenario" => "unprovable_llm_syntax_or_opaque_spec_fail_closed" }, w236_unk_dir)
      probes["W236_ogis_llm_subsumption"] = {
        "status" => (w236_ok["status"] == "checked" &&
                     w236_ok.dig("certificate", "status") == "proved" &&
                     w236_ref["status"] == "refuted" &&
                     w236_ref.dig("certificate", "status") == "proved" &&
                     w236_unk["status"] == "unknown" &&
                     w236_unk.dig("certificate", "status") == "proved") ? "verified" : "unknown",
        "positive_status" => w236_ok["status"],
        "counterexample_status" => w236_ref["status"],
        "fail_closed_status" => w236_unk["status"]
      }

      # W237: FactoryBot, let!, and bounded stub assumptions
      w237_ok_dir = File.join(output_dir, "probe_w237_ok")
      w237_ref_dir = File.join(output_dir, "probe_w237_ref")
      w237_unk_dir = File.join(output_dir, "probe_w237_unk")
      [w237_ok_dir, w237_ref_dir, w237_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w237_ok = RspecFactoryStubAssumptions.analyze({ "scenario" => "bounded_stub_extracted_as_explicit_assumption" }, w237_ok_dir)
      w237_ref = RspecFactoryStubAssumptions.analyze({ "scenario" => "stub_vs_real_collaborator_drift_counterexample" }, w237_ref_dir)
      w237_unk = RspecFactoryStubAssumptions.analyze({ "scenario" => "any_instance_and_message_chain_fail_closed" }, w237_unk_dir)
      probes["W237_rspec_factory_stub_assumptions"] = {
        "status" => (w237_ok["status"] == "checked" &&
                     w237_ok.dig("certificate", "status") == "proved" &&
                     w237_ref["status"] == "refuted" &&
                     w237_ref.dig("certificate", "status") == "proved" &&
                     w237_unk["status"] == "unknown" &&
                     w237_unk.dig("certificate", "status") == "proved") ? "verified" : "unknown",
        "positive_status" => w237_ok["status"],
        "counterexample_status" => w237_ref["status"],
        "fail_closed_status" => w237_unk["status"]
      }

      # W238: Spec-to-PBT & PR stale auto-reverification
      w238_ok_dir = File.join(output_dir, "probe_w238_ok")
      w238_ref_dir = File.join(output_dir, "probe_w238_ref")
      w238_unk_dir = File.join(output_dir, "probe_w238_unk")
      [w238_ok_dir, w238_ref_dir, w238_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w238_ok = SpecToPbtAndStaleSync.analyze({ "scenario" => "approved_spec_to_live_pbt_500_trials" }, w238_ok_dir)
      w238_ref = SpecToPbtAndStaleSync.analyze({ "scenario" => "mutated_impl_stale_and_pbt_shrunk_counterexample" }, w238_ref_dir)
      w238_unk = SpecToPbtAndStaleSync.analyze({ "scenario" => "unapproved_draft_or_nondeterministic_pbt_fail_closed" }, w238_unk_dir)
      probes["W238_spec_to_pbt_and_stale_sync"] = {
        "status" => (w238_ok["status"] == "checked" &&
                     w238_ok.dig("certificate", "status") == "proved" &&
                     w238_ref["status"] == "refuted" &&
                     w238_ref.dig("certificate", "status") == "proved" &&
                     w238_unk["status"] == "unknown" &&
                     w238_unk.dig("certificate", "status") == "proved") ? "verified" : "unknown",
        "positive_status" => w238_ok["status"],
        "counterexample_status" => w238_ref["status"],
        "fail_closed_status" => w238_unk["status"]
      }

      # W239: 3 Real MIT OSS Repo 54-question measured QA benchmark
      w239_ok_dir = File.join(output_dir, "probe_w239_ok")
      w239_ref_dir = File.join(output_dir, "probe_w239_ref")
      w239_unk_dir = File.join(output_dir, "probe_w239_unk")
      [w239_ok_dir, w239_ref_dir, w239_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w239_ok = nil
      w239_ref = nil
      w239_unk = nil
      ExternalOssOgisBenchmark.with_ephemeral_three_repos do |repo_dirs|
        opts = { "repo_dirs" => repo_dirs }
        w239_ok = ExternalOssOgisBenchmark.analyze(opts.merge("scenario" => "three_real_mit_oss_repos_54q_measured_benchmark"), w239_ok_dir)
        w239_ref = ExternalOssOgisBenchmark.analyze(opts.merge("scenario" => "unguarded_baseline_hallucination_counterexample"), w239_ref_dir)
        w239_unk = ExternalOssOgisBenchmark.analyze(opts.merge("scenario" => "unpinned_repo_or_dynamic_metaprog_fail_closed"), w239_unk_dir)
      end
      probes["W239_external_oss_ogis_benchmark"] = {
        "status" => (w239_ok["status"] == "checked" &&
                     w239_ok.dig("certificate", "status") == "proved" &&
                     w239_ok["external_oss_repos_evaluated"] == 3 &&
                     w239_ok["total_questions"] == 54 &&
                     w239_ok["wrong_asserted"] == 0 &&
                     w239_ref["status"] == "refuted" &&
                     w239_ref.dig("certificate", "status") == "proved" &&
                     w239_unk["status"] == "unknown" &&
                     w239_unk.dig("certificate", "status") == "proved") ? "verified" : "unknown",
        "external_oss_repos_evaluated" => w239_ok["external_oss_repos_evaluated"],
        "total_questions" => w239_ok["total_questions"],
        "measured_source_lines" => w239_ok["measured_source_lines"],
        "wrong_asserted" => w239_ok["wrong_asserted"],
        "positive_status" => w239_ok["status"],
        "counterexample_status" => w239_ref["status"],
        "fail_closed_status" => w239_unk["status"]
      }

      # W240: Rust 1.96.1 deep verification
      w240_ok_dir = File.join(output_dir, "probe_w240_ok")
      w240_ref_dir = File.join(output_dir, "probe_w240_ref")
      w240_unk_dir = File.join(output_dir, "probe_w240_unk")
      [w240_ok_dir, w240_ref_dir, w240_unk_dir].each { |d| FileUtils.mkdir_p(d) }
      w240_ok = RustDeepVerification.analyze({ "scenario" => "rust_borrow_checker_rejects_e0382_and_e0499" }, w240_ok_dir)
      w240_ref = RustDeepVerification.analyze({ "scenario" => "rust_i32_wrapping_overflow_and_div_zero_counterexample" }, w240_ref_dir)
      w240_unk = RustDeepVerification.analyze({ "scenario" => "rust_unsafe_raw_ptr_and_opaque_ffi_fail_closed" }, w240_unk_dir)
      probes["W240_rust_deep_verification"] = {
        "status" => (w240_ok["status"] == "checked" &&
                     w240_ok.dig("certificate", "status") == "proved" &&
                     w240_ref["status"] == "refuted" &&
                     w240_ref.dig("certificate", "status") == "proved" &&
                     w240_unk["status"] == "unknown" &&
                     w240_unk.dig("certificate", "status") == "proved") ? "verified" : "unknown",
        "positive_status" => w240_ok["status"],
        "counterexample_status" => w240_ref["status"],
        "fail_closed_status" => w240_unk["status"]
      }

      # W241: 5-language live differential (Ruby / Python / Java / Kotlin / Rust)
      w241_dir = File.join(output_dir, "probe_w241")
      FileUtils.mkdir_p(w241_dir)
      w241_res = FiveLangDifferential.run_audit(w241_dir, root: root, run_runtime: true)
      diff5 = w241_res.fetch("five_way_differential", {})
      probes["W241_five_lang_differential"] = {
        "status" => (w241_res["status"] == "verified" &&
                     w241_res.dig("lean_audit", "total_partial_count") == 0 &&
                     diff5["status"] == "verified" &&
                     diff5["cases_agreed"].to_i == 28 &&
                     diff5["mismatches"] == []) ? "verified" : "unknown",
        "total_partial_count" => w241_res.dig("lean_audit", "total_partial_count"),
        "cases_agreed" => diff5["cases_agreed"],
        "cases_total" => diff5["cases_total"],
        "runtimes" => diff5["runtimes"]
      }

      # W242 packaging check
      probes["W242_rubylemma_cli_and_gemspec"] = check_packaging(root: root)

      probes
    end

    def run_audit(output_dir, root: repo_root, file_overrides: {}, run_runtime: true)
      FileUtils.mkdir_p(output_dir)
      lean_audit = audit_lean_axioms(output_dir, root: root, file_overrides: file_overrides)
      runtime_probes = run_runtime ? run_runtime_probes(output_dir, root: root) : {}

      runtime_ok = !run_runtime || (runtime_probes.size == 7 &&
                                    runtime_probes.values.all? { |p| p["status"] == "verified" })
      all_ok = lean_audit["status"] == "proved" && runtime_ok

      report = {
        "schema_version" => 1,
        "audit_scope" => "zenn_rust_complete_w236_w242",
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

      File.binwrite(File.join(output_dir, "zenn_rust_complete_audit.json"), serialized)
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
