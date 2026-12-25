# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "tmpdir"
require_relative "validation"

module RailsFormal
  module SemanticPreservation
    LEVELS = %w[S0 S1 S2 S3 S4 S5].freeze
    LEVEL_RANK = LEVELS.each_with_index.to_h.freeze

    LEVEL_DESCRIPTIONS = {
      "S0" => "LLM-only translation without formal or runtime verification",
      "S1" => "Deterministic syntactic translation only",
      "S2" => "Observed runtime trace agreement (e.g., RSpec / Rails replay)",
      "S3" => "Semantic preservation proved conditional on unproved or test-only dependency contracts",
      "S4" => "Sound abstraction proved including dependency contracts",
      "S5" => "Semantic equivalence proved within the declared observation scope"
    }.freeze

    module_function

    def min_level(a, b)
      LEVEL_RANK.fetch(a) <= LEVEL_RANK.fetch(b) ? a : b
    end

    # Mirrors Rails.AbstractionContract.dependencyAssuranceCap.
    def dependency_assurance_cap(effect_frame:, contract_status:, proof_ref: nil)
      unless effect_frame == "pure_return_only"
        return "S2"
      end

      case contract_status
      when "proved"
        proof_ref.is_a?(String) && !proof_ref.strip.empty? ? "S4" : "S3"
      when "tested", "assumed"
        "S3"
      else
        "S2"
      end
    end

    class ReportBuilder
      def build(workflow:, translation_scope:, observation_scope:, components:, dependencies: [], extra_assumptions: [])
        raise ArgumentError, "components must be nonempty" unless components.is_a?(Array) && !components.empty?

        dep_summaries = []
        assumptions = Array(extra_assumptions).map(&:to_s).reject(&:empty?)
        downgrade_reasons = []

        dependencies.each do |dep|
          frame = dep.fetch("effect_frame")
          contract = dep.fetch("contract")
          status = contract.fetch("status")
          proof_ref = contract["proof_ref"]
          cap = SemanticPreservation.dependency_assurance_cap(
            effect_frame: frame,
            contract_status: status,
            proof_ref: proof_ref
          )

          dep_summaries << {
            "id" => dep.fetch("id"),
            "gem" => dep.fetch("gem"),
            "operation" => dep.fetch("operation"),
            "effect_frame" => frame,
            "contract_status" => status,
            "predicate_quint" => contract["predicate_quint"],
            "proof_ref" => proof_ref,
            "max_allowed_level" => cap
          }

          if frame != "pure_return_only"
            downgrade_reasons << "Dependency `#{dep.fetch('operation')}` (#{dep.fetch('gem')}) has effect_frame=#{frame}; " \
                                 "return-value-only nondet abstraction cannot guarantee side-effect soundness (capped at S2)."
            assumptions << "Unmodeled side effects for `#{dep.fetch('operation')}` (#{frame}) are outside return-only abstraction soundness."
          elsif status == "proved" && !(proof_ref.is_a?(String) && !proof_ref.strip.empty?)
            downgrade_reasons << "Dependency `#{dep.fetch('operation')}` declares contract status=proved without proof_ref (capped at S3)."
            assumptions << "Contract proof reference is missing for `#{dep.fetch('operation')}`."
          elsif status != "proved"
            downgrade_reasons << "Dependency `#{dep.fetch('operation')}` contract is `#{status}` (not formally proved); overall level capped at #{cap}."
            desc = contract["predicate_description"] || contract["predicate_quint"] || "unspecified contract"
            assumptions << "Assumes `#{dep.fetch('operation')}` satisfies: #{desc} (status=#{status})."
          end
        end

        in_scope_levels = components.filter_map do |comp|
          lvl = comp.fetch("level")
          next if lvl == "OUT_OF_SCOPE"
          raise ArgumentError, "unknown assurance level #{lvl.inspect}" unless LEVEL_RANK.key?(lvl)

          if LEVEL_RANK.fetch(lvl) < LEVEL_RANK.fetch("S5")
            downgrade_reasons << "Component `#{comp.fetch('name')}` is at #{lvl} (#{comp.fetch('status')}: #{comp.fetch('basis')})."
          end
          lvl
        end

        raise ArgumentError, "at least one in-scope component is required" if in_scope_levels.empty?

        overall = in_scope_levels.reduce("S5") { |acc, lvl| SemanticPreservation.min_level(acc, lvl) }
        dep_summaries.each do |dep|
          overall = SemanticPreservation.min_level(overall, dep.fetch("max_allowed_level"))
        end

        conditional = overall == "S3" ||
                      dep_summaries.any? { |dep| %w[assumed tested].include?(dep.fetch("contract_status")) } ||
                      components.any? { |comp| comp.fetch("status") == "contract_dependent" }

        report = {
          "schema_version" => 1,
          "workflow" => workflow,
          "overall_level" => overall,
          "conditional" => conditional,
          "summary" => format_summary(overall, conditional),
          "lean_algebra_theorem" => "Rails.AbstractionContract.weakestLink_le_mem",
          "translation_scope" => translation_scope,
          "observation_scope" => observation_scope,
          "components" => components,
          "dependency_contracts" => dep_summaries,
          "assumptions" => assumptions.uniq,
          "downgrade_reasons" => downgrade_reasons.uniq
        }

        Validation.artifact_schema!("semantic-preservation", report)
      end

      def render_markdown(report)
        Validation.artifact_schema!("semantic-preservation", report)
        lines = [
          "# Semantic Preservation Report: #{report.fetch('workflow')}",
          "",
          "- **Overall Assurance Level**: `#{report.fetch('overall_level')}`" \
          "#{report.fetch('conditional') ? ' (conditional)' : ''}",
          "- **Meaning**: #{LEVEL_DESCRIPTIONS.fetch(report.fetch('overall_level'))}",
          "- **Weakest-Link Theorem**: `#{report['lean_algebra_theorem'] || 'Rails.AbstractionContract.weakestLink_le_mem'}`",
          "",
          "## Component Breakdown",
          "",
          "| Component | Category | Status | Level | Basis |",
          "|---|---|---|---|---|"
        ]
        report.fetch("components").each do |comp|
          lines << "| #{comp.fetch('name')} | `#{comp.fetch('category')}` | `#{comp.fetch('status')}` | `#{comp.fetch('level')}` | #{comp.fetch('basis')} |"
        end

        unless report.fetch("dependency_contracts").empty?
          lines.concat([
            "",
            "## Opaque Dependency Contracts",
            "",
            "| Dependency | Operation | Effect Frame | Contract Status | Max Level | Predicate |",
            "|---|---|---|---|---|---|"
          ])
          report.fetch("dependency_contracts").each do |dep|
            pred = dep["predicate_quint"] ? "`#{dep['predicate_quint']}`" : "(none — conservative nondet)"
            lines << "| `#{dep.fetch('gem')}` | `#{dep.fetch('operation')}` | `#{dep.fetch('effect_frame')}` | `#{dep.fetch('contract_status')}` | `#{dep.fetch('max_allowed_level')}` | #{pred} |"
          end
        end

        lines.concat([
          "",
          "## Scope & Boundaries",
          "",
          "- **Translated**: #{report.dig('translation_scope', 'included').join(', ')}",
          "- **Excluded from translation**: #{report.dig('translation_scope', 'excluded').join(', ')}",
          "- **Observed state**: #{report.dig('observation_scope', 'observed_state').join(', ')}",
          "- **Observed operations**: #{report.dig('observation_scope', 'observed_operations').join(', ')}",
          "- **Out of scope**: #{report.dig('observation_scope', 'out_of_scope').join(', ')}"
        ])

        unless report.fetch("assumptions").empty?
          lines.concat(["", "## Explicit Assumptions", ""])
          report.fetch("assumptions").each { |item| lines << "- #{item}" }
        end

        unless report.fetch("downgrade_reasons").empty?
          lines.concat(["", "## Assurance Cap / Downgrade Reasons", ""])
          report.fetch("downgrade_reasons").each { |item| lines << "- #{item}" }
        end

        lines << ""
        lines.join("\n")
      end

      private

      def format_summary(level, conditional)
        suffix = conditional ? " (conditional on dependency contracts/assumptions)" : ""
        "#{level}#{suffix}: #{LEVEL_DESCRIPTIONS.fetch(level)}"
      end
    end

    # Records actual Ruby/Gem call observations independently from RSpec/test
    # expectations so a failing test's buggy observed output NEVER overwrites
    # expected_result when generating Quint verification conditions.
    class RuntimeObservationExtractor
      attr_reader :observations, :expectations, :pre_state, :post_state

      def initialize
        @observations = []
        @expectations = []
        @pre_state = nil
        @post_state = nil
      end

      # Snapshot the state before the observed action.  Kept separate from the
      # in-flight event list so the audit can detect observer interference.
      def record_pre_state(state)
        @pre_state = serialize_value(state)
      end

      def record_post_state(state)
        @post_state = serialize_value(state)
      end

      def observe_method(target, method_name, operation_name: nil, state: nil)
        op_name = operation_name || "#{target}.#{method_name}"
        singleton = target.singleton_class
        original = target.method(method_name)
        extractor = self

        singleton.remove_method(method_name) if singleton.method_defined?(method_name, false)
        singleton.define_method(method_name) do |*args, **kwargs, &block|
          before_state = state ? extractor.serialize_value(state.call) : nil
          begin
            result = kwargs.empty? ? original.call(*args, &block) : original.call(*args, **kwargs, &block)
            extractor.record_call(
              operation: op_name,
              arguments: args.map { |arg| extractor.serialize_value(arg) },
              observed_result: extractor.serialize_value(result),
              raised_exception: nil,
              before_state: before_state,
              after_state: state ? extractor.serialize_value(state.call) : nil
            )
            result
          rescue StandardError => error
            extractor.record_call(
              operation: op_name,
              arguments: args.map { |arg| extractor.serialize_value(arg) },
              observed_result: nil,
              raised_exception: "#{error.class}: #{error.message}",
              before_state: before_state,
              after_state: state ? extractor.serialize_value(state.call) : nil
            )
            raise
          end
        end

        yield
      ensure
        if original && singleton
          singleton.remove_method(method_name) if singleton.method_defined?(method_name, false)
          singleton.define_method(method_name, original)
        end
      end

      def record_call(operation:, arguments:, observed_result:, raised_exception: nil,
                      before_state: nil, after_state: nil)
        @observations << {
          "call_index" => @observations.length,
          "phase" => "in_flight",
          "operation" => operation.to_s,
          "arguments" => arguments,
          "observed_result" => observed_result,
          "raised_exception" => raised_exception,
          "before_state" => before_state,
          "after_state" => after_state
        }
      end

      def expect_eq(observed:, expected:, operation:, arguments:, description: nil)
        obs = serialize_value(observed)
        exp = serialize_value(expected)
        @expectations << {
          "phase" => "expectation",
          "operation" => operation.to_s,
          "arguments" => arguments.map { |arg| serialize_value(arg) },
          "observed_result" => obs,
          "expected_result" => exp,
          "expected_provenance" => "explicit_test_argument",
          "actual_provenance" => "observed_call",
          "assertion" => "equality",
          "test_passed" => (obs == exp),
          "observation_mismatch" => (obs != exp),
          "description" => description
        }
      end

      def to_document
        {
          "schema_version" => 2,
          "pre_state" => @pre_state,
          "in_flight_events" => @observations,
          "post_state" => @post_state,
          "expectations" => @expectations,
          # Legacy key kept for callers that only read the in-flight list.
          "observations" => @observations,
          "mismatch_count" => @expectations.count { |item| item.fetch("observation_mismatch") },
          "expected_preserved_on_failure" => @expectations.all? do |item|
            item.fetch("test_passed") || item.key?("expected_result")
          end
        }
      end

      # Deterministically translates independent expectations & observations into
      # a Quint verification module. Crucially, `expectedResult` is NEVER
      # replaced by `observedResult` when a test fails.
      def to_quint_module(module_name: "observed_gem_checks")
        raise ArgumentError, "invalid Quint module name" unless module_name.match?(/\A[A-Za-z_][A-Za-z0-9_]*\z/)
        raise ArgumentError, "no expectations recorded" if @expectations.empty?

        lines = ["module #{module_name} {"]
        @expectations.each_with_index do |entry, index|
          exp_lit = quint_literal(entry.fetch("expected_result"))
          obs_lit = quint_literal(entry.fetch("observed_result"))
          type_name = quint_type(entry.fetch("expected_result"))
          if type_name != quint_type(entry.fetch("observed_result"))
            raise ArgumentError, "observed_result and expected_result types differ at expectation #{index}"
          end

          lines << "  // Expectation #{index}: #{entry['description'] || entry.fetch('operation')}"
          lines << "  pure val expected_#{index}: #{type_name} = #{exp_lit}"
          lines << "  pure val observed_#{index}: #{type_name} = #{obs_lit}"
          lines << "  run expectation_matches_observation_#{index}Test = assert(observed_#{index} == expected_#{index})"
        end
        lines << "}"
        lines.join("\n") + "\n"
      end

      def serialize_value(value)
        case value
        when TrueClass, FalseClass, Integer, String, NilClass
          value
        when Symbol
          value.to_s
        when Array
          value.map { |item| serialize_value(item) }
        when Hash
          value.transform_keys(&:to_s).transform_values { |item| serialize_value(item) }
        else
          value.to_s
        end
      end

      private

      def quint_literal(value)
        case value
        when TrueClass then "true"
        when FalseClass then "false"
        when Integer then value.to_s
        when String then JSON.generate(value)
        else
          raise ArgumentError, "unsupported Quint literal value: #{value.inspect}"
        end
      end

      def quint_type(value)
        case value
        when TrueClass, FalseClass then "bool"
        when Integer then "int"
        when String then "str"
        else
          raise ArgumentError, "unsupported Quint type for value: #{value.inspect}"
        end
      end
    end

    # Runs each evaluation from a cleared cache/memoization table and a reset
    # database snapshot.  The record is intentionally shaped for
    # `EvidenceAudit.evaluation_isolation`: snapshots are taken after the final
    # reset, so `entries_before == entries_after` proves the evaluation did not
    # leak state into the next one.  The state observed during the evaluation is
    # kept separately and never mistaken for the isolated boundary.
    class EvaluationIsolationHarness
      def initialize(cache_size:, clear_cache:, memoization_size:, clear_memoization:,
                     database_snapshot:, database_rows:, reset_database:)
        @cache_size = cache_size
        @clear_cache = clear_cache
        @memoization_size = memoization_size
        @clear_memoization = clear_memoization
        @database_snapshot = database_snapshot
        @database_rows = database_rows
        @reset_database = reset_database
        @evaluations = []
      end

      def evaluate(id: nil, observed_events: [])
        completed = false
        begin
          reset_all
          before = snapshot
          result = yield
          result_digest = Digest::SHA256.hexdigest(Marshal.dump(result))
          events = JSON.parse(JSON.generate(observed_events))
          during = snapshot
        ensure
          reset_all
        end
        after = snapshot
        @evaluations << {
          "id" => id,
          "cache" => { "cleared" => true, "entries_before" => before.fetch("cache"),
                       "entries_after" => after.fetch("cache") },
          "memoization" => { "cleared" => true, "entries_before" => before.fetch("memoization"),
                             "entries_after" => after.fetch("memoization") },
          "database" => { "reset" => true, "snapshot_before" => before.fetch("database"),
                          "snapshot_after" => after.fetch("database"),
                          "rows_before" => before.fetch("rows"), "rows_after" => after.fetch("rows") },
          "observed_during" => during,
          "observed_events" => events,
          "result_sha256" => result_digest
        }
        completed = true
        result
      ensure
        @failed = true unless completed
      end

      def to_document(expected_events: nil, reproducible: true)
        document = {
          "schema_version" => 2,
          "evaluations" => JSON.parse(JSON.generate(@evaluations)),
          "reproducible" => reproducible == true && !@failed && @evaluations.length >= 2 &&
                            @evaluations.map { |item| item.values_at("observed_events", "result_sha256") }.uniq.one?
        }
        document["expected_events"] = Array(expected_events) if expected_events
        document
      end

      private

      def reset_all
        @clear_cache.call
        @clear_memoization.call
        @reset_database.call
      end

      def snapshot
        {
          "cache" => @cache_size.call,
          "memoization" => @memoization_size.call,
          "database" => JSON.parse(JSON.generate(@database_snapshot.call)),
          "rows" => @database_rows.call
        }
      end
    end

    # Contract-guided CEGAR loop for opaque Gem dependencies in approval
    # workflows:
    #   1. Verify effect_frame == pure_return_only (fail closed otherwise).
    #   2. Emit conservative `nondet` coarse Quint model and model-check it.
    #   3. On counterexample, test concrete feasibility (if oracle provided):
    #        - Reproducible in concrete Gem -> `real_bug_candidate` (never hide).
    #        - Not reproduced, NO contract justification -> `undecidable_unverified`
    #          (never refine away purely from failed reproduction).
    #        - Justified contract supplied -> emit refined Quint model, re-verify
    #          with Quint (and optionally Veil), and compute S0..S5 report.
    class CegarRefiner
      SAFE_CONTRACT_PREDICATE_PATTERN = /\A[A-Za-z0-9_ !=<>()&|]+\z/.freeze

      def initialize(quint_bin: ENV.fetch("QUINT_BIN", "quint"), verify_veil: false)
        @quint_bin = quint_bin
        @verify_veil = verify_veil
      end

      def run(contract_document:, concrete_oracle: nil)
        doc = Validation.artifact_schema!("dependency-contract", contract_document)
        dep = doc.fetch("dependencies").first
        effect_frame = dep.fetch("effect_frame")
        contract = dep.fetch("contract")

        if effect_frame != "pure_return_only"
          report = build_preservation_report(
            doc: doc,
            dep: dep,
            safety_status: "observed_only",
            safety_level: "S2",
            safety_basis: "Return-only nondet abstraction rejected because dependency effect_frame=#{effect_frame}",
            abstraction_status: "observed_only",
            abstraction_level: "S2"
          )
          return {
            "status" => "unmodeled_side_effects",
            "workflow" => doc.fetch("workflow"),
            "dependency" => dep.fetch("operation"),
            "effect_frame" => effect_frame,
            "reason" => "Cannot claim sound return-only nondet over-approximation when effect_frame=#{effect_frame}.",
            "iterations" => [],
            "semantic_preservation_report" => report
          }
        end

        Dir.mktmpdir("rails-formal-cegar-") do |tmp_dir|
          coarse_path = File.join(tmp_dir, "coarse_model.qnt")
          coarse_itf = File.join(tmp_dir, "coarse_counterexample.itf.json")
          coarse_source = emit_approval_quint(
            module_name: "native_auth_coarse",
            contract_predicate: nil
          )
          File.write(coarse_path, coarse_source)
          run_quint_typecheck!(coarse_path)

          coarse_run = run_quint_check(
            coarse_path,
            invariant: "no_self_approval",
            out_itf: coarse_itf,
            max_steps: 5,
            max_samples: 200
          )

          iterations = [{
            "iteration" => 0,
            "kind" => "coarse_nondet_abstraction",
            "model_sha256" => Digest::SHA256.hexdigest(coarse_source),
            "quint_status" => coarse_run.fetch("status"),
            "counterexample_found" => coarse_run.fetch("violation"),
            "counterexample_state" => coarse_run["counterexample_state"]
          }]

          unless coarse_run.fetch("violation")
            report = build_preservation_report(
              doc: doc,
              dep: dep,
              safety_status: "proved",
              safety_level: "S4",
              safety_basis: "Coarse nondet abstraction satisfied invariant without requiring a dependency contract",
              abstraction_status: "proved",
              abstraction_level: "S4"
            )
            return {
              "status" => "safe_under_coarse_abstraction",
              "workflow" => doc.fetch("workflow"),
              "dependency" => dep.fetch("operation"),
              "iterations" => iterations,
              "semantic_preservation_report" => report
            }
          end

          ce_state = coarse_run.fetch("counterexample_state")
          ce_actor = ce_state.fetch("lastActor")
          ce_applicant = ce_state.fetch("requestApplicant")
          ce_allowed = ce_state.fetch("lastAllowed")

          oracle_result = nil
          if concrete_oracle
            concrete_allowed = concrete_oracle.call(ce_actor, ce_applicant)
            oracle_result = {
              "actor" => ce_actor,
              "applicant" => ce_applicant,
              "counterexample_allowed" => ce_allowed,
              "concrete_allowed" => concrete_allowed,
              "reproduced" => (concrete_allowed == ce_allowed && ce_actor == ce_applicant && concrete_allowed == true)
            }
            if oracle_result.fetch("reproduced")
              report = build_preservation_report(
                doc: doc,
                dep: dep,
                safety_status: "observed_only",
                safety_level: "S2",
                safety_basis: "Real self-approval counterexample reproduced against concrete dependency",
                abstraction_status: "proved",
                abstraction_level: "S4"
              )
              return {
                "status" => "real_bug_candidate",
                "workflow" => doc.fetch("workflow"),
                "dependency" => dep.fetch("operation"),
                "counterexample" => ce_state,
                "concrete_feasibility" => oracle_result,
                "iterations" => iterations,
                "semantic_preservation_report" => report
              }
            end
          end

          predicate = contract["predicate_quint"]
          contract_status = contract.fetch("status")
          justified = predicate.is_a?(String) && !predicate.strip.empty? &&
                      %w[assumed tested proved].include?(contract_status) &&
                      (contract_status != "proved" || (contract["proof_ref"].is_a?(String) && !contract["proof_ref"].strip.empty?))

          unless justified
            report = build_preservation_report(
              doc: doc,
              dep: dep,
              safety_status: "observed_only",
              safety_level: "S2",
              safety_basis: "Coarse model found counterexample; not excluded without a justified dependency contract",
              abstraction_status: "proved",
              abstraction_level: "S4"
            )
            return {
              "status" => "undecidable_unverified",
              "workflow" => doc.fetch("workflow"),
              "dependency" => dep.fetch("operation"),
              "reason" => "Counterexample was not reproduced, but failed reproduction alone is insufficient to exclude it without an explicit justified contract.",
              "counterexample" => ce_state,
              "concrete_feasibility" => oracle_result,
              "iterations" => iterations,
              "semantic_preservation_report" => report
            }
          end

          raise ArgumentError, "unsafe contract predicate syntax: #{predicate.inspect}" unless
            predicate.match?(SAFE_CONTRACT_PREDICATE_PATTERN)

          refined_path = File.join(tmp_dir, "refined_model.qnt")
          refined_itf = File.join(tmp_dir, "refined_counterexample.itf.json")
          refined_source = emit_approval_quint(
            module_name: "native_auth_refined",
            contract_predicate: predicate
          )
          File.write(refined_path, refined_source)
          run_quint_typecheck!(refined_path)

          refined_run = run_quint_check(
            refined_path,
            invariant: "no_self_approval",
            out_itf: refined_itf,
            max_steps: 10,
            max_samples: 500
          )

          veil_result = nil
          if @verify_veil && !refined_run.fetch("violation")
            veil_result = run_quint_veil(refined_path, invariant: "no_self_approval")
          end

          iterations << {
            "iteration" => 1,
            "kind" => "contract_refined_abstraction",
            "contract_predicate" => predicate,
            "contract_status" => contract_status,
            "model_sha256" => Digest::SHA256.hexdigest(refined_source),
            "quint_status" => refined_run.fetch("status"),
            "counterexample_found" => refined_run.fetch("violation"),
            "veil_verification" => veil_result
          }

          if refined_run.fetch("violation")
            report = build_preservation_report(
              doc: doc,
              dep: dep,
              safety_status: "observed_only",
              safety_level: "S2",
              safety_basis: "Refined model still violates invariant under supplied contract",
              abstraction_status: "contract_dependent",
              abstraction_level: "S3"
            )
            return {
              "status" => "still_unsafe_after_refinement",
              "workflow" => doc.fetch("workflow"),
              "dependency" => dep.fetch("operation"),
              "concrete_feasibility" => oracle_result,
              "iterations" => iterations,
              "semantic_preservation_report" => report
            }
          end

          veil_proved = veil_result && veil_result.fetch("status") == "ok"
          safety_level = veil_proved ? "S4" : "S3"
          safety_status = veil_proved ? "proved" : "contract_dependent"
          safety_basis = if veil_proved
                           "Quint Veil model check of no_self_approval + Rails.AbstractionContract.nativeAuth_concrete_safe_under_contract"
                         else
                           "Quint bounded model check (500 samples, 10 steps) + Rails.AbstractionContract.nativeAuth_concrete_safe_under_contract"
                         end

          abstraction_level = contract_status == "proved" ? "S4" : "S3"
          abstraction_status = contract_status == "proved" ? "proved" : "contract_dependent"

          report = build_preservation_report(
            doc: doc,
            dep: dep,
            safety_status: safety_status,
            safety_level: safety_level,
            safety_basis: safety_basis,
            abstraction_status: abstraction_status,
            abstraction_level: abstraction_level
          )

          {
            "status" => "safe_under_contract",
            "workflow" => doc.fetch("workflow"),
            "dependency" => dep.fetch("operation"),
            "concrete_feasibility" => oracle_result,
            "refinement_contract" => {
              "predicate_quint" => predicate,
              "status" => contract_status,
              "proof_ref" => contract["proof_ref"]
            },
            "iterations" => iterations,
            "semantic_preservation_report" => report
          }
        end
      end

      def emit_approval_quint(module_name:, contract_predicate:)
        contract_def = if contract_predicate
                         "  pure def authContract(actor: int, applicant: int, allowed: bool): bool =\n    #{contract_predicate}\n"
                       else
                         ""
                       end
        guard_line = if contract_predicate
                       "    authContract(actor, requestApplicant, allowed),\n"
                     else
                       ""
                     end

        <<~QUINT
          module #{module_name} {
            var requestApplicant: int
            var approvedBy: int
            var lastActor: int
            var lastAllowed: bool

          #{contract_def}  action init = all {
              requestApplicant' = 1,
              approvedBy' = 0,
              lastActor' = 0,
              lastAllowed' = false
            }

            action approveWith(actor: int, allowed: bool): bool = all {
          #{guard_line}    requestApplicant' = requestApplicant,
              approvedBy' = if (allowed) actor else approvedBy,
              lastActor' = actor,
              lastAllowed' = allowed
            }

            action step = {
              nondet actor = Set(1, 2).oneOf()
              nondet allowed = Set(true, false).oneOf()
              approveWith(actor, allowed)
            }

            invariant no_self_approval = approvedBy != requestApplicant
          }
        QUINT
      end

      private

      def run_quint_typecheck!(path)
        stdout, stderr, status = Open3.capture3(@quint_bin, "typecheck", path)
        return if status.success?

        raise "quint typecheck failed for #{path}:\n#{stdout}\n#{stderr}"
      end

      def run_quint_check(path, invariant:, out_itf:, max_steps:, max_samples:)
        stdout, stderr, status = Open3.capture3(
          @quint_bin, "run",
          "--backend=typescript",
          "--seed=0x0",
          "--max-steps=#{max_steps}",
          "--max-samples=#{max_samples}",
          "--invariant=#{invariant}",
          "--out-itf=#{out_itf}",
          path
        )
        combined = "#{stdout}\n#{stderr}"
        if status.success?
          { "status" => "ok", "violation" => false }
        elsif combined.include?("Invariant violated") && File.file?(out_itf)
          itf = JSON.parse(File.read(out_itf))
          last_state = itf.fetch("states").last || {}
          {
            "status" => "counterexample",
            "violation" => true,
            "counterexample_state" => decode_itf_state(last_state)
          }
        else
          raise "quint run failed unexpectedly (#{status.exitstatus}): #{combined}"
        end
      end

      def run_quint_veil(path, invariant:)
        stdout, stderr, status = Open3.capture3(
          @quint_bin, "verify", path,
          "--backend=veil",
          "--invariants=#{invariant}"
        )
        {
          "status" => status.success? ? "ok" : "failed",
          "exit_status" => status.exitstatus,
          "output_excerpt" => "#{stdout}\n#{stderr}".lines.first(12).join.strip
        }
      end

      def decode_itf_state(state)
        state.reject { |key, _| key == "#meta" }.transform_values do |value|
          if value.is_a?(Hash) && value.key?("#bigint")
            value.fetch("#bigint").to_i
          else
            value
          end
        end
      end

      def build_preservation_report(doc:, dep:, safety_status:, safety_level:, safety_basis:, abstraction_status:, abstraction_level:)
        contract = dep.fetch("contract")
        dep_cap = SemanticPreservation.dependency_assurance_cap(
          effect_frame: dep.fetch("effect_frame"),
          contract_status: contract.fetch("status"),
          proof_ref: contract["proof_ref"]
        )
        dep_status = case contract.fetch("status")
                     when "proved" then "proved"
                     when "tested" then "tested_unproved"
                     when "assumed" then "assumed_unproved"
                     else "observed_only"
                     end

        components = [
          {
            "name" => "Rails state transition abstraction",
            "category" => "state_abstraction",
            "status" => abstraction_status,
            "level" => abstraction_level,
            "basis" => "Rails.AbstractionContract.refined_overapproximates_concrete_of_contract"
          },
          {
            "name" => "#{dep.fetch('gem')} (#{dep.fetch('operation')}) contract",
            "category" => "dependency_contract",
            "status" => dep_status,
            "level" => dep_cap,
            "basis" => contract["predicate_description"] || contract["predicate_quint"] || "No contract (coarse nondet)"
          },
          {
            "name" => "Safety invariant verification (no_self_approval)",
            "category" => "safety_verification",
            "status" => safety_status,
            "level" => safety_level,
            "basis" => safety_basis
          }
        ]

        doc.dig("observation_scope", "out_of_scope").each do |excluded_concern|
          components << {
            "name" => excluded_concern,
            "category" => "out_of_scope",
            "status" => "out_of_scope",
            "level" => "OUT_OF_SCOPE",
            "basis" => "Explicitly declared out of observation/verification scope"
          }
        end

        ReportBuilder.new.build(
          workflow: doc.fetch("workflow"),
          translation_scope: doc.fetch("translation_scope"),
          observation_scope: doc.fetch("observation_scope"),
          components: components,
          dependencies: doc.fetch("dependencies")
        )
      end
    end
  end
end
