# frozen_string_literal: true
require "digest"
require "fileutils"
require "json"
require "open3"
require_relative "gen05"
require_relative "cap_compiler_bridge"
require_relative "cap_rspec_extraction"
require_relative "cap_minitest_extraction"
require_relative "cap_candidate_gen"
require_relative "cap_ambiguity_detect"
require_relative "cap_spec_qa"
require_relative "cap_rails_replay"
require_relative "cap_rails_app_verify"
require_relative "cap_rule_recovery"

module RailsFormal
  # W181: Unified 9-Capability Project Status Auditor (W172-W180).
  # Audits every capability listed in README.md's Project status table via:
  #   1. Lean 4 kernel axiom audit (#print axioms) across all 9 Cap* modules (54 core theorems)
  #   2. Forbidden-token audit (sorry/admit/axiom/native_decide/unsafe/implemented_by/extern)
  #   3. Live runtime probes on CRuby 3.4.13, RSpec 3.13.6, Minitest, Rails 8 ActiveRecord, SQLite WAL
  #   4. Strict enforcement that mathematically impossible / research / open-world boundaries stay "unknown".
  module CapStatusAudit
    module_function

    ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    FORBIDDEN_LEAN_PATTERN = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/.freeze

    CAPABILITY_MODULES = [
      {
        "capability_id" => "C1",
        "capability" => "Restricted Lean -> Ruby compilation",
        "readme_status_label" => "Partial",
        "work_id" => "W172",
        "lean_module" => "Rails.CapCompilerBridge",
        "lean_file" => "Rails/CapCompilerBridge.lean",
        "theorems" => %w[
          CapCompilerBridge.lcnf_to_core_refinement
          CapCompilerBridge.core_to_ruby_ast_refinement
          CapCompilerBridge.total_printer_parser_roundtrip_adt_str_let
          CapCompilerBridge.ruby_ast_to_yarv_simulation
          CapCompilerBridge.end_to_end_lcnf_to_yarv_sound
          CapCompilerBridge.malformed_lcnf_or_syntax_rejected
        ]
      },
      {
        "capability_id" => "C2",
        "capability" => "RSpec expectation extraction",
        "readme_status_label" => "Experimental",
        "work_id" => "W173",
        "lean_module" => "Rails.CapRspecExtraction",
        "lean_file" => "Rails/CapRspecExtraction.lean",
        "theorems" => %w[
          CapRspecExtraction.scoped_let_override_sound
          CapRspecExtraction.rspec_ast_to_spec_preserves_polarity
          CapRspecExtraction.trace_1to1_bijection_unique_claim
          CapRspecExtraction.compound_rspec_expectation_sound
          CapRspecExtraction.dynamic_subject_or_monkeypatch_fails_closed
          CapRspecExtraction.extraction_divergence_counterexample_witness
        ]
      },
      {
        "capability_id" => "C3",
        "capability" => "Minitest extraction",
        "readme_status_label" => "Experimental",
        "work_id" => "W174",
        "lean_module" => "Rails.CapMinitestExtraction",
        "lean_file" => "Rails/CapMinitestExtraction.lean",
        "theorems" => %w[
          CapMinitestExtraction.setup_teardown_isolation_sound
          CapMinitestExtraction.assert_refute_duality_sound
          CapMinitestExtraction.minitest_subclass_inherits_setup
          CapMinitestExtraction.minitest_trace_1to1_rebind_sound
          CapMinitestExtraction.assert_raises_in_delta_includes_sound
          CapMinitestExtraction.dynamic_minitest_assertion_fails_closed
        ]
      },
      {
        "capability_id" => "C4",
        "capability" => "Specification candidate generation",
        "readme_status_label" => "Experimental",
        "work_id" => "W175",
        "lean_module" => "Rails.CapCandidateGen",
        "lean_file" => "Rails/CapCandidateGen.lean",
        "theorems" => %w[
          CapCandidateGen.version_space_sound_all_consistent
          CapCandidateGen.version_space_complete_in_family
          CapCandidateGen.cegis_witness_strictly_shrinks_space
          CapCandidateGen.cegis_terminates_bounded_family
          CapCandidateGen.empty_version_space_witnesses_family_inadequacy
          CapCandidateGen.unique_survivor_still_unapproved_hypothesis
        ]
      },
      {
        "capability_id" => "C5",
        "capability" => "Specification ambiguity detection",
        "readme_status_label" => "Partial",
        "work_id" => "W176",
        "lean_module" => "Rails.CapAmbiguityDetect",
        "lean_file" => "Rails/CapAmbiguityDetect.lean",
        "theorems" => %w[
          CapAmbiguityDetect.discount_rounding_agree_on_multiples_of_100
          CapAmbiguityDetect.discount_rounding_disagree_at_101_10
          CapAmbiguityDetect.piecewise_equiv_iff_pointwise_all_int
          CapAmbiguityDetect.multivar_linear_witness_sound
          CapAmbiguityDetect.boolean_cnf_ambiguity_decidable
          CapAmbiguityDetect.unbounded_candidate_completeness_impossible
        ]
      },
      {
        "capability_id" => "C6",
        "capability" => "Specification-only question answering",
        "readme_status_label" => "Experimental",
        "work_id" => "W177",
        "lean_module" => "Rails.CapSpecQA",
        "lean_file" => "Rails/CapSpecQA.lean",
        "theorems" => %w[
          CapSpecQA.qa_zero_hallucination_all_gates
          CapSpecQA.qa_digest_tamper_invalidates_answer
          CapSpecQA.qa_pr_diff_detects_boundary_change
          CapSpecQA.qa_multihop_contract_graph_sound
          CapSpecQA.qa_out_of_scope_always_unknown
          CapSpecQA.qa_underspecified_refuses_guess
        ]
      },
      {
        "capability_id" => "C7",
        "capability" => "Rails and ActiveRecord replay",
        "readme_status_label" => "Limited scenarios",
        "work_id" => "W178",
        "lean_module" => "Rails.CapRailsReplay",
        "lean_file" => "Rails/CapRailsReplay.lean",
        "theorems" => %w[
          CapRailsReplay.callback_pipeline_order_sound
          CapRailsReplay.validation_failure_aborts_before_save_and_commit
          CapRailsReplay.optimistic_lock_prevents_lost_update
          CapRailsReplay.db_unique_constraint_enforces_invariant
          CapRailsReplay.after_rollback_suppresses_after_commit
          CapRailsReplay.unmodeled_raw_sql_or_trigger_fails_closed
        ]
      },
      {
        "capability_id" => "C8",
        "capability" => "Arbitrary Rails application verification",
        "readme_status_label" => "Research",
        "work_id" => "W179",
        "lean_module" => "Rails.CapRailsAppVerify",
        "lean_file" => "Rails/CapRailsAppVerify.lean",
        "theorems" => %w[
          CapRailsAppVerify.assume_guarantee_layer_composition_sound
          CapRailsAppVerify.missing_auth_filter_bypass_counterexample
          CapRailsAppVerify.mass_assignment_unpermitted_param_counterexample
          CapRailsAppVerify.cross_layer_drift_detected_when_model_changes
          CapRailsAppVerify.whole_app_unconditional_verifier_impossible
          CapRailsAppVerify.partial_coverage_never_claims_full_app_proved
        ]
      },
      {
        "capability_id" => "C9",
        "capability" => "Fully automated business-rule recovery",
        "readme_status_label" => "Research",
        "work_id" => "W180",
        "lean_module" => "Rails.CapRuleRecovery",
        "lean_file" => "Rails/CapRuleRecovery.lean",
        "theorems" => %w[
          CapRuleRecovery.cross_layer_agreement_preserves_candidate
          CapRuleRecovery.test_vs_model_discrepancy_detected
          CapRuleRecovery.schema_vs_model_drift_detected
          CapRuleRecovery.code_edit_invalidates_prior_approval
          CapRuleRecovery.human_signoff_required_for_normative_status
          CapRuleRecovery.bug_vs_intent_indistinguishable_without_oracle
        ]
      }
    ].freeze

    RESEARCH_OR_IMPOSSIBLE_BOUNDARIES = {
      "whole_program_unconditional_decision" => "unknown",
      "full_lean_kernel_and_partial_print_expr_compilation" => "unknown",
      "extraction_faithfulness_over_all_ruby_dsls" => "unknown",
      "unbounded_hypothesis_family_completeness" => "unknown",
      "arbitrary_predicate_ambiguity_decidability" => "unknown",
      "natural_language_freeform_qa_and_unmodeled_side_effects" => "unknown",
      "arbitrary_raw_sql_triggers_and_db_engine_internals" => "unknown",
      "arbitrary_rails_app_verification" => "unknown",
      "fully_automated_normative_recovery" => "unknown",
      "unobserved_business_intent_oracle" => "unknown"
    }.freeze

    def repo_root
      File.expand_path("../..", __dir__)
    end

    def audit_lean_axioms(output_dir, root: repo_root)
      forbidden_hits = []
      imports = []
      theorems = []
      CAPABILITY_MODULES.each do |entry|
        full_path = File.join(root, entry.fetch("lean_file"))
        return {"status" => "blocked", "reason" => "missing_lean_file:#{entry['lean_file']}"} unless File.file?(full_path)
        src = File.read(full_path, encoding: "UTF-8").gsub(%r{/-.*?\-/}m, "")
        src.each_line.with_index(1) do |line, lineno|
          next if line.lstrip.start_with?("--")
          code = line.sub(/--.*$/, "")
          if code.match?(FORBIDDEN_LEAN_PATTERN)
            forbidden_hits << "#{entry['lean_file']}:#{lineno}:#{line.strip}"
          end
        end
        imports << "import #{entry.fetch('lean_module')}"
        theorems.concat(entry.fetch("theorems"))
      end

      return {"status" => "refuted", "reason" => "forbidden_lean_token", "hits" => forbidden_hits} unless forbidden_hits.empty?

      audit_source = (imports + [""] + theorems.map { |t| "#print axioms #{t}" } + [""]).join("\n")
      audit_file = File.join(output_dir, "cap_status_axioms.lean")
      File.binwrite(audit_file, audit_source)

      stdout, stderr, status = Open3.capture3("lake", "env", "lean", audit_file, chdir: root)
      return {"status" => "unknown", "reason" => "lean_axiom_check_failed", "stderr" => stderr[0, 1500]} unless status.success?

      axioms_by_theorem = {}
      missing = []
      unapproved = {}
      theorems.each do |name|
        parsed = Gen05.parse_axioms(stdout, name)
        if parsed.nil?
          missing << name
        else
          axioms_by_theorem[name] = parsed
          bad = parsed - ALLOWED_AXIOMS
          unapproved[name] = bad unless bad.empty?
        end
      end

      ok = missing.empty? && unapproved.empty? && axioms_by_theorem.size == theorems.size
      {
        "status" => ok ? "proved" : "unknown",
        "module_count" => CAPABILITY_MODULES.size,
        "theorem_count" => theorems.size,
        "verified_theorems" => axioms_by_theorem.size,
        "forbidden_hits" => forbidden_hits,
        "missing_theorems" => missing,
        "unapproved_axioms" => unapproved,
        "allowed_axioms" => ALLOWED_AXIOMS,
        "audit_file" => File.basename(audit_file),
        "audit_sha256" => Digest::SHA256.hexdigest(audit_source)
      }
    rescue Errno::ENOENT => e
      {"status" => "blocked", "reason" => e.message}
    end

    def run_runtime_probes(output_dir)
      probes = {}

      # C1: W172 4-stage LCNF -> Core -> Ruby AST -> Printed/Reparsed -> YARV + CRuby ISeq
      c1_dir = File.join(output_dir, "probe_c1")
      c1_spec = {
        "cases" => [
          {
            "id" => "opt_let_add",
            "expr" => {
              "op" => "letBind", "name" => "x",
              "value" => { "op" => "optSome", "e" => { "op" => "litInt", "n" => 40 } },
              "body" => {
                "op" => "optCases",
                "scrut" => { "op" => "varRef", "name" => "x" },
                "noneBranch" => { "op" => "litInt", "n" => 0 },
                "name" => "v",
                "someBranch" => {
                  "op" => "addInt",
                  "a" => { "op" => "varRef", "name" => "v" },
                  "b" => { "op" => "litInt", "n" => 2 }
                }
              }
            },
            "expected" => { "kind" => "int", "n" => 42 }
          }
        ]
      }
      c1_res = CapCompilerBridge.verify(c1_spec, c1_dir)
      probes["C1_lean_to_ruby_compilation"] = {
        "status" => (c1_res["status"] == "proved" && c1_res["full_lean_kernel_compilation"] == "unknown") ? "verified" : "unknown",
        "verdict" => c1_res["status"],
        "full_lean_kernel_compilation" => c1_res["full_lean_kernel_compilation"]
      }

      # C2: W173 RSpec scoped context/let extraction + live RSpec 3.13 1-to-1 trace
      c2_dir = File.join(output_dir, "probe_c2")
      FileUtils.mkdir_p(c2_dir)
      c2_spec_file = File.join(c2_dir, "probe_spec.rb")
      File.binwrite(c2_spec_file, <<~'RUBY')
        RSpec.describe "Probe" do
          let(:base) { 10 }
          it "checks outer" do
            expect(base).to eq(10)
          end
          context "override" do
            let(:base) { 25 }
            it "checks inner override" do
              expect(base).to eq(25)
            end
            it "checks negated equality" do
              expect(base).not_to eq(10)
            end
          end
        end
      RUBY
      c2_res = CapRspecExtraction.analyze(c2_spec_file, File.join(c2_dir, "out"))
      probes["C2_rspec_extraction"] = {
        "status" => (c2_res["status"] == "proved" && c2_res["arbitrary_rspec_dsl_metaprogramming"] == "unknown") ? "verified" : "unknown",
        "verdict" => c2_res["status"],
        "arbitrary_rspec_dsl_metaprogramming" => c2_res["arbitrary_rspec_dsl_metaprogramming"]
      }

      # C3: W174 Minitest setup/inheritance/duality + live Minitest 1-to-1 hook
      c3_dir = File.join(output_dir, "probe_c3")
      FileUtils.mkdir_p(c3_dir)
      c3_test_file = File.join(c3_dir, "probe_test.rb")
      File.binwrite(c3_test_file, <<~'RUBY')
        require "minitest/autorun"
        class BaseProbeTest < Minitest::Test
          def setup
            @v = 10
          end
          def test_base
            assert_equal 10, @v
            refute_equal 99, @v
          end
        end
      RUBY
      c3_res = CapMinitestExtraction.analyze(c3_test_file, File.join(c3_dir, "out"))
      probes["C3_minitest_extraction"] = {
        "status" => (c3_res["status"] == "proved" && c3_res.dig("unknowns", "arbitrary_minitest_metaprogramming") == "unknown") ? "verified" : "unknown",
        "verdict" => c3_res["status"],
        "arbitrary_minitest_metaprogramming" => c3_res.dig("unknowns", "arbitrary_minitest_metaprogramming")
      }

      # C4: W175 Multi-family version-space CEGIS (README discount rounding) + normative_approved=false
      c4_dir = File.join(output_dir, "probe_c4")
      c4_res = CapCandidateGen.run({
        "family" => "discount_rounding",
        "oracle" => {
          "class" => "DiscountProbe", "method" => "call",
          "source" => "class DiscountProbe\n  def self.call(price, rate)\n    price - (price * rate) / 100\n  end\nend\n"
        }
      }, output_dir: c4_dir)
      probes["C4_candidate_generation"] = {
        "status" => (c4_res["status"] == "converged_hypothesis" && c4_res["result"] == "proved" &&
                     c4_res["normative_approved"] == false &&
                     c4_res["open_world_true_business_intent"] == "unknown") ? "verified" : "unknown",
        "verdict" => c4_res["status"],
        "witness" => c4_res.dig("witness", "input"),
        "normative_approved" => c4_res["normative_approved"]
      }

      # C5: W176 Multi-variable README discount rounding ambiguity (101, 10)
      c5_dir = File.join(output_dir, "probe_c5")
      c5_res = CapAmbiguityDetect.analyze({
        "kind" => "discount_rounding",
        "left" => { "candidate_id" => "spec_A", "variant" => "A" },
        "right" => { "candidate_id" => "spec_B", "variant" => "B" }
      }, c5_dir)
      probes["C5_ambiguity_detection"] = {
        "status" => (c5_res["status"] == "ambiguous" &&
                     c5_res.dig("pairs", 0, "certificate", "status") == "proved" &&
                     c5_res["unbounded_candidate_space_completeness"] == "unknown") ? "verified" : "unknown",
        "verdict" => c5_res["status"],
        "witness" => c5_res.dig("pairs", 0, "witness", "input"),
        "unbounded_candidate_space_completeness" => c5_res["unbounded_candidate_space_completeness"]
      }

      # C6: W177 Spec-only QA (README PR diff boundary <= 100000 vs < 100000)
      c6_dir = File.join(output_dir, "probe_c6")
      src_digest = Digest::SHA256.hexdigest("approval_policy_probe")
      spec_digest = Digest::SHA256.hexdigest("spec_probe")
      c6_bundle = {
        "source_sha256" => src_digest,
        "spec_sha256" => spec_digest,
        "actual_source_sha256" => src_digest,
        "actual_spec_sha256" => spec_digest,
        "proof_status" => "proved",
        "normative_approved" => true,
        "covered_targets" => ["approval_policy"],
        "base_policy" => { "min" => 0, "max" => 100_000, "max_inclusive" => true },
        "head_policy" => { "min" => 0, "max" => 100_000, "max_inclusive" => false }
      }
      c6_query = { "kind" => "prDiffBoundary", "target" => "approval_policy", "amount" => 100_000 }
      c6_res = CapSpecQA::Engine.new(c6_bundle).run(c6_query, c6_dir)
      probes["C6_spec_only_qa"] = {
        "status" => (c6_res.dig("certificate", "status") == "proved" &&
                     c6_res["unmodeled_side_effects"] == "unknown") ? "verified" : "unknown",
        "verdict" => c6_res["status"],
        "unmodeled_side_effects" => c6_res["unmodeled_side_effects"]
      }

      # C7: W178 Real Rails 8 ActiveRecord callback + optimistic locking replay
      c7_dir = File.join(output_dir, "probe_c7")
      FileUtils.mkdir_p(c7_dir)
      c7_spec_file = File.join(c7_dir, "scenario.json")
      File.binwrite(c7_spec_file, JSON.generate({ "scenario" => "optimistic_lock_conflict" }))
      c7_res = CapRailsReplay.analyze(c7_spec_file, File.join(c7_dir, "out"))
      probes["C7_rails_activerecord_replay"] = {
        "status" => (c7_res["status"] == "checked_proved" &&
                     c7_res.dig("certificate", "status") == "proved" &&
                     c7_res["arbitrary_raw_sql_and_triggers"] == "unknown") ? "verified" : "unknown",
        "verdict" => c7_res["status"],
        "arbitrary_raw_sql_and_triggers" => c7_res["arbitrary_raw_sql_and_triggers"]
      }

      # C8: W179 Compositional Assume-Guarantee Rails 8 app verification + mass-assignment counterexample
      c8_dir_safe = File.join(output_dir, "probe_c8_safe")
      c8_dir_vuln = File.join(output_dir, "probe_c8_vuln")
      c8_safe = CapRailsAppVerify.run({ "scenario" => "full_layered_safe" }, c8_dir_safe)
      c8_vuln = CapRailsAppVerify.run({ "scenario" => "mass_assignment_vuln" }, c8_dir_vuln)
      probes["C8_rails_app_verification"] = {
        "status" => (c8_safe["status"] == "checked_proved" && c8_vuln["status"] == "refuted" &&
                     c8_vuln.dig("certificate", "status") == "proved" &&
                     c8_safe["arbitrary_rails_app_verification"] == "unknown") ? "verified" : "unknown",
        "safe_layered_verdict" => c8_safe["status"],
        "mass_assignment_counterexample" => c8_vuln["status"],
        "arbitrary_rails_app_verification" => c8_safe["arbitrary_rails_app_verification"]
      }

      # C9: W180 Multi-source business-rule recovery + human sign-off gate + bug-vs-intent impossibility
      c9_dir = File.join(output_dir, "probe_c9")
      c9_res = CapRuleRecovery::Recovery.new({ "scenario" => "cross_layer_agreement" }).run(c9_dir)
      probes["C9_business_rule_recovery"] = {
        "status" => (c9_res["status"] == "verified_recovery_or_discrepancy_proved" &&
                     c9_res["normative_approved"] == false &&
                     c9_res["fully_automated_normative_recovery"] == "unknown") ? "verified" : "unknown",
        "verdict" => c9_res["status"],
        "normative_approved" => c9_res["normative_approved"],
        "fully_automated_normative_recovery" => c9_res["fully_automated_normative_recovery"]
      }

      probes
    end

    def run_audit(output_dir, root: repo_root)
      FileUtils.mkdir_p(output_dir)
      lean_audit = audit_lean_axioms(output_dir, root: root)
      runtime_probes = run_runtime_probes(output_dir)

      all_ok = lean_audit["status"] == "proved" &&
               runtime_probes.size == 9 &&
               runtime_probes.values.all? { |p| p["status"] == "verified" }

      report = {
        "schema_version" => 1,
        "audit_scope" => "project_status_9_capabilities_w172_w181",
        "status" => all_ok ? "verified_bounded" : "unknown",
        "normative_approved" => false,
        "whole_program_unconditional_decision" => "unknown",
        "arbitrary_rails_app_verification" => "unknown",
        "fully_automated_normative_recovery" => "unknown",
        "runtime" => RUBY_DESCRIPTION,
        "lean_axiom_audit" => lean_audit,
        "runtime_probes" => runtime_probes,
        "capabilities" => CAPABILITY_MODULES,
        "research_or_impossible_boundaries" => RESEARCH_OR_IMPOSSIBLE_BOUNDARIES.dup
      }
      File.binwrite(File.join(output_dir, "project_status_audit.json"), JSON.pretty_generate(report))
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
        "arbitrary_rails_app_verification" => report["arbitrary_rails_app_verification"],
        "fully_automated_normative_recovery" => report["fully_automated_normative_recovery"],
        "lean_modules" => report.dig("lean_axiom_audit", "module_count"),
        "lean_theorems" => report.dig("lean_axiom_audit", "verified_theorems"),
        "capabilities_verified" => report.fetch("runtime_probes").values.count { |p| p["status"] == "verified" },
        "capabilities_total" => report.fetch("runtime_probes").size
      })
      report["status"] == "verified_bounded" ? 0 : 1
    end
  end
end
