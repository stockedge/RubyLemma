# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "set"
require "timeout"
require "tmpdir"
require_relative "domain_semantic_verifier"
require_relative "policy_expression"
require_relative "policy_expression_distinguisher"
require_relative "policy_expression_synthesizer"
require_relative "policy_feature_tier"
require_relative "semantic_diff"
require_relative "transition_verifier"
require_relative "trusted_approval"

module RailsFormal
  # Domain semantics, version-space synthesis, assumption dependency graphs,
  # descriptive/normative governance, and liveness boundaries. These tools keep
  # observed correlations, specification hypotheses, and proved facts in
  # separate buckets.
  module DomainSynthesis
    PE = PolicyExpression
    class InvalidDomain < ArgumentError; end
    class UnsafePromotion < ArgumentError; end

    # #22 Business predicates evaluated in the pre-state.
    class DomainSemanticLayer
      EVALUATION_POINTS = %w[pre_state decision_time post_decision post_outcome unknown].freeze
      POST_OUTCOME_POINTS = %w[post_decision post_outcome].freeze
      VOCABULARY_REQUIRED = %w[name concept type relation provenance evaluation_point].freeze
      IDENTIFIER_PATTERN = /\A(?:id|uuid|key|token|ref|reference|external_ref|tenant_id|user_id|[a-z_]+_(?:id|uuid|ref|key))\z/i

      attr_reader :vocabulary

      def initialize(vocabulary)
        @vocabulary = vocabulary
      end

      # The vocabulary is the semantic contract of the domain. Missing concept,
      # type, relation, provenance, or evaluation time is reported instead of
      # being filled in silently.
      def validate_vocabulary
        issues = []
        seen = {}
        @vocabulary.each_with_index do |entry, index|
          unless entry.is_a?(Hash) && entry["name"].is_a?(String) && !entry["name"].strip.empty?
            issues << "vocabulary entry #{index} needs a name"
            next
          end
          missing = VOCABULARY_REQUIRED - entry.keys
          issues << "vocabulary entry #{entry['name']} is missing #{missing.join(', ')}" unless missing.empty?
          issues << "vocabulary entry #{entry['name']} is duplicated" if seen[entry["name"]]
          seen[entry["name"]] = true
          point = entry["evaluation_point"]
          issues << "vocabulary entry #{entry['name']} has unknown evaluation point #{point.inspect}" unless EVALUATION_POINTS.include?(point)
          if entry["relation"] && !%w[attribute entity relation derived].include?(entry["relation"])
            issues << "vocabulary entry #{entry['name']} has unknown relation #{entry['relation'].inspect}"
          end
          provenance = entry["provenance"]
          if provenance.is_a?(Hash)
            if provenance["source"].to_s.strip.empty?
              issues << "vocabulary entry #{entry['name']} provenance is missing source"
            end
            prov_point = provenance["evaluation_point"] || provenance["observed_at"]
            if prov_point && prov_point.to_s != point.to_s
              issues << "vocabulary entry #{entry['name']} provenance evaluation_point (#{prov_point}) contradicts entry evaluation_point (#{point})"
            end
          elsif provenance.nil? || provenance.to_s.strip.empty?
            issues << "vocabulary entry #{entry['name']} has no provenance"
          end
        end
        { "status" => issues.empty? ? "valid" : "invalid", "issues" => issues.uniq }
      end

      def classify(feature, pre_state_snapshot: nil)
        entry = @vocabulary.find { |item| item.is_a?(Hash) && item["name"] == feature }
        return { "feature" => feature, "status" => "unknown", "reason" => "not in the domain vocabulary" } unless entry

        missing_fields = VOCABULARY_REQUIRED - entry.keys
        if !missing_fields.empty? || entry["provenance"].nil? || entry["provenance"].to_s.strip.empty? ||
           (entry["relation"] && !%w[attribute entity relation derived].include?(entry["relation"]))
          return { "feature" => feature, "status" => "excluded_invalid_vocabulary_entry",
                   "reason" => "vocabulary entry is incomplete or invalid (missing: #{missing_fields.join(', ')})",
                   "entry" => entry }
        end

        point = entry.fetch("evaluation_point")
        unless EVALUATION_POINTS.include?(point)
          raise InvalidDomain, "unknown evaluation point #{point.inspect}"
        end
        if entry["provenance"].is_a?(Hash)
          prov_point = entry["provenance"]["evaluation_point"] || entry["provenance"]["observed_at"]
          if prov_point && prov_point.to_s != point.to_s
            return { "feature" => feature, "status" => "excluded_invalid_vocabulary_entry",
                     "reason" => "provenance evaluation_point contradicts entry evaluation_point", "entry" => entry }
          end
        end
        if entry["identifier_constant"] == true || (feature.match?(IDENTIFIER_PATTERN) && entry["entity_reference"] != true)
          return { "feature" => feature, "status" => "excluded_identifier_constant",
                   "reason" => "identifier constants are not business predicates", "entry" => entry }
        end
        if POST_OUTCOME_POINTS.include?(point) || entry["post_outcome"] == true
          return { "feature" => feature, "status" => "excluded_post_decision",
                   "reason" => "feature is only known after the decision or outcome", "entry" => entry }
        end
        return { "feature" => feature, "status" => "excluded_unknown_point", "entry" => entry } if point == "unknown"

        if pre_state_snapshot.is_a?(Hash) && !pre_state_snapshot.key?(feature)
          return { "feature" => feature, "status" => "excluded_not_in_pre_state",
                   "reason" => "feature is not present in the independent pre-state snapshot", "entry" => entry }
        end

        { "feature" => feature, "status" => "eligible", "entry" => entry, "concept" => entry["concept"],
          "relation" => entry["relation"], "evaluation_point" => point, "provenance" => entry["provenance"] }
      end

      def filter(candidates, pre_state_snapshot: nil)
        vocabulary_status = validate_vocabulary
        results = candidates.map { |candidate| classify(candidate, pre_state_snapshot: pre_state_snapshot) }
        if vocabulary_status.fetch("status") != "valid"
          results = results.map do |row|
            if row["status"] == "eligible"
              row.merge("status" => "excluded_invalid_vocabulary",
                        "reason" => "fail-closed: domain vocabulary failed validation (#{vocabulary_status.fetch('issues').join('; ')})")
            else
              row
            end
          end
        end
        {
          "schema_version" => 1,
          "kind" => "rails_formal_domain_projection",
          "vocabulary" => @vocabulary,
          "vocabulary_status" => vocabulary_status,
          "candidates" => results,
          "eligible" => results.select { |row| row["status"] == "eligible" }.map { |row| row.fetch("feature") },
          "excluded" => results.reject { |row| row["status"] == "eligible" },
          "limitations" => [
            "Eligibility is a semantic review aid, not a proof that the feature is causally relevant.",
            "Identifier/time filters reduce leakage but do not establish a business rule.",
            "Vocabulary metadata is declared by a reviewer; an invalid vocabulary fails closed and yields no eligible candidates."
          ]
        }
      end

      # Converts a restricted SQL read into a typed pre-state relational predicate IR.
      # Evaluation time must be explicitly declared and verified as pre_state;
      # missing or unverified evaluation_point is never defaulted to pre_state.
      def sql_trace_to_predicate(trace = nil, **kwargs)
        if trace.nil?
          pre_state_schema = kwargs.delete(:pre_state_schema)
          trace = kwargs
        else
          pre_state_schema = kwargs[:pre_state_schema]
        end
        operation = trace.fetch("operation", "select")
        unless operation == "select"
          return { "status" => "unsupported", "diagnostic_only" => true, "eligible_for_synthesis" => false,
                   "reason" => "only SELECT traces describe a pre-state predicate", "trace" => trace }
        end

        ep_check = DomainSemanticVerifier.verify_trace_evaluation_point(trace)
        unless ep_check.fetch("valid")
          return { "status" => "diagnostic_only", "diagnostic_only" => true, "eligible_for_synthesis" => false,
                   "evaluation_point" => ep_check.fetch("evaluation_point"),
                   "reason" => ep_check.fetch("reason"), "trace" => trace }
        end

        if trace["aggregate"] || trace["aggregates"] || Array(trace["columns"]).any? { |column| column.to_s.match?(/\b(count|sum|avg|min|max)\s*\(/i) }
          return { "status" => "diagnostic_only", "diagnostic_only" => true, "eligible_for_synthesis" => false,
                   "reason" => "aggregates cannot be mapped to a relational predicate", "trace" => trace }
        end
        if trace["subquery"] || trace["having"] || trace["group_by"]
          return { "status" => "diagnostic_only", "diagnostic_only" => true, "eligible_for_synthesis" => false,
                   "reason" => "subqueries/grouping are outside the relational predicate fragment", "trace" => trace }
        end

        ir_result = DomainSemanticVerifier.build_sql_predicate_ir(trace, pre_state_schema: pre_state_schema)
        unless ir_result.fetch("status") == "mapped"
          return { "status" => "diagnostic_only", "diagnostic_only" => true, "eligible_for_synthesis" => false,
                   "reason" => ir_result.fetch("reason"), "trace" => trace }
        end

        ir = ir_result.fetch("predicate_ir")
        table = ir.fetch("base_table")
        columns = ir.fetch("projections").map { |p| p.fetch("column") }
        conditions = ir.fetch("filters").map do |f|
          if f["operator"] == "is_null"
            "#{f['table']}.#{f['column']} IS NULL"
          elsif f["operator"] == "is_not_null"
            "#{f['table']}.#{f['column']} IS NOT NULL"
          else
            rendered_val = f["operand_kind"] == "literal" && f["value_type"] == "str" ? "\"#{f['value']}\"" : f["value"]
            "#{f['table']}.#{f['column']} #{f['operator']} #{rendered_val}"
          end
        end
        join_clauses = ir.fetch("joins").flat_map do |join|
          join.fetch("on").map { |on| "#{on['left_table']}.#{on['left_column']} = #{on['right_table']}.#{on['right_column']}" }
        end
        all_conditions = conditions + join_clauses
        projection = columns.empty? ? "*" : columns.map { |column| "#{table}.#{column}" }.join(", ")
        predicate = "exists #{table}(#{projection}) where #{all_conditions.empty? ? 'true' : all_conditions.join(' and ')}"
        ir.fetch("joins").each do |join|
          on_str = join.fetch("on").map { |on| "#{on['left_table']}.#{on['left_column']} = #{on['right_table']}.#{on['right_column']}" }.join(" and ")
          predicate = "exists #{join.fetch('alias')}() where #{on_str} and #{predicate}"
        end
        {
          "status" => "mapped",
          "diagnostic_only" => false,
          "eligible_for_synthesis" => true,
          "predicate" => predicate,
          "predicate_ir" => ir,
          "columns" => columns,
          "evaluation_point" => "pre_state",
          "source" => trace,
          "boundary" => "SELECT-only typed relational projection with 3-valued NULL semantics; outer joins, aggregates, subqueries, grouping, raw SQL, and writes are not mapped."
        }
      end

      # #22 Independent labels. Training fit alone never promotes a candidate to
      # a business rule. Holdout independence (22.R3) and #25 intervention
      # execution evidence (22.R4) are independently verified.
      def label_candidates(expressions, training:, holdout: nil, interventions: nil)
        holdout_check = DomainSemanticVerifier.verify_holdout_independence(training, holdout)
        expressions.map do |source|
          node = PE.parse(source)
          training_accuracy = accuracy(node, training)
          holdout_result = holdout && !Array(holdout["rows"]).empty? ? accuracy(node, holdout) : nil
          atom_tiers = PE.atoms(node).map { |atom| PolicyFeatureTier.tier_of_atom(atom).to_s }
          intervention = interventions.is_a?(Hash) ? interventions[source] : nil
          intervention_check = DomainSemanticVerifier.verify_intervention_evidence(intervention)

          holdout_transfer =
            if holdout.nil?
              "not_observed"
            elsif holdout_check.fetch("status") == "empty_holdout"
              "empty_holdout"
            elsif !holdout_check.fetch("independent")
              "leakage_detected"
            elsif holdout_result >= 1.0
              "transfers"
            else
              "fails_holdout"
            end

          axes = {
            "training_fit" => training_accuracy >= 1.0 ? "fits" : "does_not_fit",
            "holdout_transfer" => holdout_transfer,
            "intervention_support" => intervention_check.fetch("status")
          }
          label =
            if axes["training_fit"] != "fits"
              "not_consistent"
            elsif axes["holdout_transfer"] == "fails_holdout"
              "coincidence"
            elsif atom_tiers.any? { _1 == "execution_trace" } ||
                  (intervention && axes["intervention_support"] == "uses_non_causal_conditions")
              "proxy"
            elsif axes["holdout_transfer"] == "transfers" && axes["intervention_support"] == "supported"
              "business_rule_candidate"
            elsif axes["intervention_support"] == "no_causal_knob"
              "unidentified"
            else
              "unverified"
            end
          {
            "expression" => source,
            "label" => label,
            "label_class" => label == "business_rule_candidate" ? "business_rule" : label,
            "axes" => axes,
            "training_accuracy" => training_accuracy,
            "holdout_accuracy" => holdout_result,
            "holdout_independence" => holdout_check,
            "intervention_verification" => intervention_check,
            "denominators" => {
              "training_rows" => Array(training["rows"]).length,
              "holdout_rows" => holdout ? Array(holdout["rows"]).length : 0,
              "overlapping_rows" => holdout_check.dig("denominators", "overlapping_rows") || 0
            },
            "highest_atom_tier" => atom_tiers.max_by { |tier| PolicyFeatureTier.rank(tier.to_sym) } || "domain_state",
            "independent_evidence" => axes.values.count { |value| %w[fits transfers supported].include?(value) },
            "promotion_allowed" => label == "business_rule_candidate"
          }
        end
      end

      def accuracy(node, facts)
        rows = facts.fetch("rows")
        return 0.0 if rows.empty?

        correct = rows.count do |row|
          PE.evaluate_row(node, row.fetch("values")) == row.fetch("result")
        rescue PE::EvaluationError
          false
        end
        correct.to_f / rows.length
      end
    end

    # #23/#59 Version-space synthesis with semantic cost and
    # indistinguishability. Cost minimality and semantic uniqueness are separate
    # statuses: a unique cheapest expression can still have a semantically
    # different candidate outside the observed rows.
    class VersionSpace
      SEMANTIC_COST_PROFILE = PolicyExpressionSynthesizer::SEMANTIC_COST
      DEFAULT_BUDGET = { "max_pairs" => 64, "solver_timeout_seconds" => PolicyExpressionDistinguisher::SMT_TIMEOUT_SECONDS }.freeze
      DEFAULT_TRUST_BOUNDARY = [
        "Booleans range over both values; integers use the declared integer domain; strings include observed and declared values plus one representative unseen value; sets are abstracted to emptiness and named elements.",
        "The candidate set is supplied by the caller; pairwise equivalence is not a proof of global uniqueness over all expressions.",
        "A SAT witness is re-evaluated with the Quint evaluator on both candidates; a witness that cannot be made concrete is not counted as a difference."
      ].freeze

      def initialize(expressions:, rows:, grammar: nil, budget: nil, holdout: nil,
                     allowed_domain: nil, constraints: [], assumptions: [],
                     distinguisher: PolicyExpressionDistinguisher)
        @expressions = expressions
        @rows = rows
        @grammar = grammar || PolicyExpressionSynthesizer::GRAMMAR
        @budget = DEFAULT_BUDGET.merge(stringify_keys(budget || {}))
        @holdout = holdout
        @allowed_domain = normalize_domain(allowed_domain)
        @constraints = Array(constraints) + Array(@allowed_domain.fetch("database_constraints"))
        @assumptions = Array(assumptions) + Array(@allowed_domain.fetch("business_assumptions"))
        @distinguisher = distinguisher
      end

      def analyze
        evaluated = @expressions.map { |source| evaluate_candidate(source) }
        consistent = evaluated.select { |record| record.fetch("status") == "consistent" }
        inconsistent = evaluated.reject { |record| record.fetch("status") == "consistent" }
        costs = consistent.to_h { |record| [record.fetch("expression"), record.fetch("semantic_cost")] }
        minimum = costs.values.min
        minimal = minimum.nil? ? [] : costs.select { |_source, cost| cost == minimum }.keys
        cost_minimality = cost_minimality_report(minimal, minimum, consistent)
        semantic = semantic_uniqueness_report(consistent)
        {
          "schema_version" => 2,
          "kind" => "rails_formal_version_space",
          "expressions" => @expressions,
          "rows" => @rows.length,
          "grammar" => @grammar,
          "variable_types" => variable_types,
          "budget" => @budget,
          "allowed_domain" => @allowed_domain,
          "constraints" => @constraints,
          "assumptions" => @assumptions,
          "semantic_cost_profile" => SEMANTIC_COST_PROFILE,
          "searched_candidates" => evaluated,
          "consistent" => consistent.map { _1.fetch("expression") },
          "inconsistent" => inconsistent.map { _1.fetch("expression") },
          "excluded_candidates" => inconsistent.map { _1.slice("expression", "status", "reason") },
          "semantic_cost" => costs,
          "minimum_cost" => minimum,
          "minimal_candidates" => minimal,
          "ambiguous" => minimal.length > 1,
          "status" => cost_minimality.fetch("status"),
          "cost_minimality" => cost_minimality,
          "semantic_uniqueness" => semantic,
          "combined_status" => combined_status(cost_minimality, semantic),
          # Backward-compatible aliases; callers must read cost_minimality and
          # semantic_uniqueness separately when the distinction matters.
          "semantic_status" => semantic.fetch("status"),
          "unobserved_difference" => semantic,
          "minimality" => {
            "scope" => "supplied_candidate_set_only",
            "guarantee" => consistent.empty? ? "none" : "guaranteed_minimal_within_supplied_candidates",
            "search_truncated" => false,
            "note" => "The comparison cannot prove that no smaller expression exists outside the supplied candidate set."
          },
          "holdout" => holdout_report(consistent),
          "trust_boundary" => DEFAULT_TRUST_BOUNDARY,
          "limitations" => [
            "Consistency is over the supplied rows only.",
            "The cost function is a declared heuristic, not a proof that the minimum is the intended business rule.",
            "A unique cost minimum is not semantic uniqueness; semantic_uniqueness reports separately whether a candidate differs over the allowed domain.",
            "Minimality is guaranteed only relative to the supplied expressions and declared cost.",
            "Candidate combinations are checked up to the declared pair budget; truncation is never reported as equivalence."
          ]
        }
      end

      private

      def stringify_keys(hash)
        hash.to_h { |key, value| [key.to_s, value] }
      end

      def normalize_domain(domain)
        settings = case domain
        when nil then { "integer_domain" => "full" }
        when Symbol then { "integer_domain" => domain.to_s }
        when Hash then stringify_keys(domain)
        else raise ArgumentError, "unknown allowed_domain #{domain.inspect}"
        end
        integer_domain = (settings["integer_domain"] || "full").to_s
        unless %w[observed observed_with_boundaries full].include?(integer_domain)
          raise ArgumentError, "unknown integer_domain #{integer_domain.inspect}"
        end
        {
          "integer_domain" => integer_domain,
          "values" => settings["values"] || {},
          "database_constraints" => Array(settings["database_constraints"]),
          "business_assumptions" => Array(settings["business_assumptions"]),
          "scope" => case integer_domain
          when "full" then "unbounded_integers_with_declared_string_and_set_abstraction"
          when "observed" then "observed_values_only"
          else "observed_values_with_boundaries"
          end
        }
      end

      def evaluate_candidate(source)
        node = PE.parse(source)
        results = @rows.map do |row|
          PE.evaluate(node, row_environment(row)) == row.fetch("result")
        rescue PE::EvaluationError
          false
        end
        if results.all?
          { "expression" => source, "status" => "consistent", "semantic_cost" => PolicyExpressionSynthesizer.semantic_cost(node),
            "size" => PE.node_count(node), "vector" => truth_vector(node).to_s(2) }
        else
          { "expression" => source, "status" => "inconsistent", "reason" => "does not match every observed row" }
        end
      rescue PE::UnsupportedSyntax => error
        { "expression" => source, "status" => "unsupported", "reason" => "#{error.class}: #{error.message}" }
      end

      def row_environment(row)
        row.fetch("values").transform_values do |value|
          next value unless value.is_a?(String)

          begin
            PE.parse_value(value)
          rescue PE::EvaluationError, PE::UnsupportedSyntax
            value
          end
        end
      end

      def truth_vector(node)
        @rows.each_with_index.sum { |row, index| PE.evaluate(node, row_environment(row)) ? 1 << index : 0 }
      rescue PE::EvaluationError
        0
      end

      def cost_minimality_report(minimal, minimum, consistent)
        status = if consistent.empty?
          "no_consistent_candidate"
        elsif minimal.length > 1
          "multiple_cost_minimal_candidates"
        else
          "unique_cost_minimum"
        end
        {
          "status" => status,
          "scope" => "supplied_candidate_set_only",
          "guarantee" => consistent.empty? ? "none" : "guaranteed_minimal_within_supplied_candidates",
          "minimum_cost" => minimum,
          "minimal_candidates" => minimal,
          "search_truncated" => false,
          "note" => "Cost minimality is a comparison among the supplied candidates; it is independent of semantic uniqueness."
        }
      end

      def semantic_uniqueness_report(consistent)
        return { "status" => "single_consistent_candidate", "any_distinguishable" => false, "pairs" => [],
                 "pairs_checked" => 0, "pairs_total" => 0, "budget_truncated" => false,
                 "scope" => "supplied_candidates_over_allowed_domain" } if consistent.length < 2

        distinguishability(consistent)
      end

      def holdout_report(consistent)
        return { "status" => "not_supplied", "accuracies" => {} } unless @holdout

        accuracies = consistent.to_h do |record|
          node = PE.parse(record.fetch("expression"))
          rows = @holdout.fetch("rows")
          correct = rows.count do |row|
            PE.evaluate_row(node, row.fetch("values")) == row.fetch("result")
          rescue PE::EvaluationError
            false
          end
          [record.fetch("expression"), rows.empty? ? 0.0 : correct.to_f / rows.length]
        end
        {
          "status" => accuracies.values.all? { _1 >= 1.0 } ? "transfers" : "fails_holdout",
          "rows" => @holdout.fetch("rows").length,
          "accuracies" => accuracies,
          "note" => "Holdout rows are independent of the rows used to filter the candidates."
        }
      end

      def distinguishability(consistent)
        facts = distinguisher_facts
        pairs_total = consistent.combination(2).to_a
        max_pairs = @budget.fetch("max_pairs", 64).to_i
        truncated = max_pairs.positive? && pairs_total.length > max_pairs
        checked = max_pairs.positive? ? pairs_total.first(max_pairs) : pairs_total
        pairs = checked.map do |left, right|
          left_source = left.fetch("expression")
          right_source = right.fetch("expression")
          verdict = begin
            @distinguisher.distinguish(
              facts, left_source, right_source,
              integer_domain: @allowed_domain.fetch("integer_domain").to_sym,
              allowed_values: @allowed_domain.fetch("values")
            )
          rescue Errno::ENOENT
            { "status" => "solver_unavailable", "reason" => "z3 is not installed" }
          rescue StandardError => error
            { "status" => "solver_error", "reason" => "#{error.class}: #{error.message}" }
          end
          verification = if verdict.fetch("status") == "distinguishable"
            PolicyExpressionDistinguisher.verify_witness(left_source, right_source, verdict["witness"])
          end
          status = if verdict.fetch("status") == "distinguishable" && verification.fetch("status") != "verified"
            verification.fetch("status") == "failed" ? "witness_verification_failed" : "distinguishable_unverified"
          else
            verdict.fetch("status")
          end
          {
            "left" => left_source, "right" => right_source,
            "solver_status" => verdict.fetch("status"), "status" => status,
            "witness" => verdict["witness"], "witness_verification" => verification,
            "reason" => verdict["reason"], "script_sha256" => verdict["script_sha256"],
            "solver" => verdict["solver"]
          }
        end
        statuses = pairs.map { _1.fetch("status") }
        semantic_status = if statuses.include?("distinguishable")
          "distinguishable_over_allowed_domain"
        elsif statuses.include?("distinguishable_unverified")
          "distinguishable_unverified"
        elsif statuses.include?("witness_verification_failed")
          "witness_verification_failed"
        elsif truncated
          "inconclusive_budget"
        elsif statuses.all? { %w[equivalent_over_allowed_domain equivalent_over_observed_domain].include?(_1) }
          "pairwise_equivalent_over_allowed_domain"
        elsif statuses.all? { _1 == "solver_unavailable" }
          "solver_unavailable"
        elsif statuses.include?("timeout")
          "timeout"
        elsif statuses.include?("unsupported")
          "unsupported"
        elsif statuses.include?("unknown")
          "unknown"
        else
          "unknown"
        end
        {
          "status" => semantic_status,
          "pairs" => pairs,
          "pairs_checked" => pairs.length,
          "pairs_total" => pairs_total.length,
          "budget_truncated" => truncated,
          "any_distinguishable" => statuses.include?("distinguishable"),
          "scope" => "supplied_candidates_over_allowed_domain",
          "allowed_domain" => @allowed_domain,
          "assumptions" => @assumptions,
          "trust_boundary" => DEFAULT_TRUST_BOUNDARY
        }
      end

      def combined_status(cost_minimality, semantic)
        cost = cost_minimality.fetch("status")
        semantic_status = semantic.fetch("status")
        return "no_consistent_candidate" if cost == "no_consistent_candidate"

        case semantic_status
        when "single_consistent_candidate"
          cost == "unique_cost_minimum" ? "unique_consistent_candidate" : "multiple_cost_minima_with_single_semantic_candidate"
        when "distinguishable_over_allowed_domain"
          cost == "unique_cost_minimum" ? "unique_cost_minimum_but_semantically_distinct" : "multiple_cost_minima_with_semantic_differences"
        when "pairwise_equivalent_over_allowed_domain"
          cost == "unique_cost_minimum" ? "unique_cost_minimum_pairwise_equivalent" : "multiple_cost_minima_pairwise_equivalent"
        else
          cost == "unique_cost_minimum" ? "unique_cost_minimum_semantic_unverified" : "multiple_cost_minima_semantic_unverified"
        end
      end

      def variable_types
        @variable_types ||= @rows.flat_map { |row| row.fetch("values").keys }.uniq.to_h do |name|
          values = @rows.map { |row| row.dig("values", name) }.compact
          type = infer_type(values)
          raise ArgumentError, "unsupported observed type for #{name}" unless type

          [name, type]
        end
      end

      def distinguisher_facts
        types = variable_types
        variables = types.map { |name, type| { "name" => name, "type" => type } }
        rows = @rows.map do |row|
          values = row.fetch("values").to_h { |name, value| [name, literal_value(value, types.fetch(name))] }
          { "values" => values }
        end
        { "variables" => variables, "rows" => rows }
      end

      def infer_type(values)
        return nil if values.empty?
        return "bool" if values.all? { |value| [true, false].include?(value) || %w[true false].include?(value.to_s) }
        return "int" if values.all? { |value| value.is_a?(Integer) || value.to_s.match?(/\A-?\d+\z/) }
        return "Set[int]" if values.all? { |value| set_literal?(value) && set_elements(value).all? { _1.is_a?(Integer) || _1.to_s.match?(/\A-?\d+\z/) } }
        return "Set[str]" if values.all? { |value| set_literal?(value) }

        "str"
      end

      def set_literal?(value)
        value.is_a?(Set) || (value.is_a?(String) && value.start_with?("Set("))
      end

      def set_elements(value)
        value.is_a?(Set) ? value.to_a : value.delete_prefix("Set(").delete_suffix(")").split(",").map(&:strip).reject(&:empty?)
      end

      def literal_value(value, type)
        case type
        when "bool"
          value == true || value.to_s == "true" ? "true" : "false"
        when "int"
          Integer(value).to_s
        when "Set[int]", "Set[bool]"
          if value.is_a?(String) && value.start_with?("Set(")
            value
          else
            elements = value.is_a?(Set) ? value.to_a : Array(value)
            "Set(#{elements.join(', ')})"
          end
        when "Set[str]"
          if value.is_a?(String) && value.start_with?("Set(")
            value
          else
            elements = value.is_a?(Set) ? value.to_a : Array(value)
            "Set(#{elements.map { |element| element.is_a?(String) && element.start_with?('"') ? element : JSON.generate(element.to_s) }.join(', ')})"
          end
        else
          value.is_a?(String) && value.start_with?('"') ? value : JSON.generate(value.to_s)
        end
      end
    end

    # #26 Typed constraint IR. A claim is normalized into a small, typed
    # expression language with explicit origin, subject, scope, approval state,
    # proof state, and dependency digest. Anything the IR cannot type is
    # reported as unsupported; it is never silently treated as satisfied.
    module ConstraintCanon
      module_function

      def sort(value)
        case value
        when Hash then value.map { |key, item| [key.to_s, sort(item)] }.sort_by(&:first).to_h
        when Array then value.map { |item| sort(item) }
        else value
        end
      end

      def digest(value)
        Digest::SHA256.hexdigest(JSON.generate(sort(value)))
      end
    end

    class ConstraintIR
      SUPPORTED_OPERATORS = %w[== != < <= > >=].freeze
      SUPPORTED_TYPES = %w[int bool str].freeze

      attr_reader :constraints, :variables, :issues, :assumptions

      def initialize(nodes)
        @nodes = Array(nodes)
        @constraints = []
        @variables = {}
        @issues = []
        @assumptions = []
        @node_digests = {}
        normalize
      end

      def unsupported_constraints
        @constraints.select { |constraint| constraint["status"] == "unsupported" }
      end

      def to_h
        {
          "schema_version" => 1,
          "kind" => "rails_formal_typed_constraint_ir",
          "variables" => @variables.map { |name, type| { "name" => name, "type" => type } }.sort_by { _1["name"] },
          "assumptions" => @assumptions,
          "constraints" => @constraints.map { |constraint| constraint.reject { |key, _value| key == "ast" } },
          "issues" => @issues.uniq,
          "unsupported" => unsupported_constraints.map { |constraint| constraint.slice("id", "assumption_id", "source", "reason") },
          "limitations" => [
            "The IR covers boolean and integer comparisons, string equality, and conjunctions of those comparisons.",
            "Sets, .contains(), .size(), and non-linear arithmetic are unsupported and keep the result unknown.",
            "Type declarations are trusted input; an undeclared or conflicting type is rejected rather than guessed."
          ]
        }
      end

      private

      def normalize
        @nodes.each do |node|
          id = node["id"].to_s
          @issues << "assumption has no id" if id.strip.empty?
          @node_digests[id] = ConstraintCanon.digest(node)
        end
        @nodes.each { |node| @assumptions << normalize_assumption(node) }
        @nodes.each do |node|
          raw_constraints(node).each_with_index do |raw, index|
            @constraints << normalize_constraint(node, raw, index)
          end
        end
        infer_variable_types
      end

      def normalize_assumption(node)
        id = node["id"].to_s
        kind = node.fetch("kind", "unknown")
        dependencies = Array(node["depends_on"]).map(&:to_s).sort
        {
          "id" => id,
          "kind" => kind,
          "category" => AssumptionGraph.category_for(kind),
          "origin" => node["provenance"],
          "subject" => node["subject"] || Array(claim_variables(node)).sort.first,
          "scope" => node["scope"] || "assumption",
          "approval_status" => if node.dig("approval", "status")
            node.dig("approval", "status")
          elsif kind == "approval_required"
            "missing"
          else
            "not_required"
          end,
          "proof_status" => node.fetch("proof_status", "unproved"),
          "proof_ref" => node["proof_ref"],
          "unconditional" => node["unconditional"] == true,
          "depends_on" => dependencies,
          "dependency_digests" => dependencies.to_h { |dependency| [dependency, @node_digests[dependency]] },
          "dependency_digest" => ConstraintCanon.digest(dependencies.to_h { |dependency| [dependency, @node_digests[dependency]] }),
          "digest" => @node_digests.fetch(id)
        }
      end

      def normalize_constraint(node, raw, index)
        id = "#{node['id']}##{index}"
        source, parse_error = constraint_source(raw)
        assumption = @assumptions.find { |item| item["id"] == node["id"].to_s } || {}
        base = {
          "id" => id,
          "assumption_id" => node["id"].to_s,
          "source" => source,
          "status" => "supported",
          "origin" => node["provenance"],
          "scope" => node["scope"] || "assumption",
          "proof_status" => node.fetch("proof_status", "unproved"),
          "unconditional" => node["unconditional"] == true,
          "approval_status" => node.dig("approval", "status") || (node.fetch("kind") == "approval_required" ? "missing" : "not_required"),
          "dependency_digest" => assumption.fetch("dependency_digest", ConstraintCanon.digest([]))
        }
        if parse_error
          @issues << "assumption #{node['id']} constraint #{index} is unsupported: #{parse_error}"
          return base.merge("status" => "unsupported", "reason" => parse_error, "variables" => [], "digest" => ConstraintCanon.digest(base))
        end

        begin
          ast = PE.parse(source)
        rescue PE::UnsupportedSyntax => error
          @issues << "assumption #{node['id']} constraint #{index} cannot be parsed: #{error.message}"
          return base.merge("status" => "unsupported", "reason" => error.message, "variables" => [],
                            "digest" => ConstraintCanon.digest(base.merge("source" => source)))
        end
        if unsupported_node?(ast)
          reason = "contains unsupported set/collection syntax"
          @issues << "assumption #{node['id']} constraint #{index} is unsupported: #{reason}"
          return base.merge("status" => "unsupported", "reason" => reason, "variables" => [],
                            "digest" => ConstraintCanon.digest(base.merge("source" => source)))
        end

        names = PE.variables(ast).sort
        record = base.merge("variables" => names, "normalized" => PE.to_quint(ast),
                            "digest" => ConstraintCanon.digest(base.merge("source" => PE.to_quint(ast), "variables" => names)),
                            "ast" => ast)
        record
      end

      def raw_constraints(node)
        raw = []
        claim = node["claim"]
        raw << claim unless claim.nil?
        raw.concat(Array(node["constraints"])) if node["constraints"].is_a?(Array)
        raw << node["expression"] if node["expression"].is_a?(String)
        raw
      end

      def constraint_source(raw)
        case raw
        when String
          [normalize_equals(raw), nil]
        when Hash
          if raw["expression"].is_a?(String)
            [normalize_equals(raw["expression"]), nil]
          elsif raw["variable"] && raw["operator"] && raw.key?("value")
            ["(#{raw['variable']} #{normalize_operator(raw['operator'])} #{literal_source(raw['value'])})", nil]
          elsif raw["left"] && raw["operator"] && raw.key?("right")
            ["(#{expression_source(raw['left'])} #{normalize_operator(raw['operator'])} #{expression_source(raw['right'])})", nil]
          else
            [raw.inspect, "unknown constraint object shape"]
          end
        when nil
          ["", "empty constraint"]
        else
          [raw.inspect, "unknown constraint type #{raw.class}"]
        end
      end

      def normalize_equals(text)
        text.gsub(/(?<![<>=!])=(?!=)/, "==")
      end

      def normalize_operator(operator)
        operator.to_s == "=" ? "==" : operator.to_s
      end

      def literal_source(value)
        case value
        when String then JSON.generate(value)
        when true, false, Integer then value.to_s
        else JSON.generate(value.to_s)
        end
      end

      def expression_source(value)
        case value
        when String then value.match?(/\A-?\d+\z/) ? value : value
        when true, false, Integer then value.to_s
        when Hash
          if value["variable"]
            value["variable"].to_s
          elsif value.key?("value")
            literal_source(value["value"])
          else
            JSON.generate(value)
          end
        else
          JSON.generate(value.to_s)
        end
      end

      def unsupported_node?(ast)
        return true if ast.is_a?(PE::Contains) || ast.is_a?(PE::Size) || ast.is_a?(PE::SetLiteral)

        PE.child_nodes(ast).any? { |node| unsupported_node?(node) }
      end

      def infer_variable_types
        @variables = {}
        @nodes.each do |node|
          declared_types(node).each do |name, type|
            if SUPPORTED_TYPES.include?(type.to_s)
              @variables[name] = type.to_s
            else
              @issues << "assumption #{node['id']} declares unsupported type #{type.inspect} for #{name}"
            end
          end
        end
        @constraints.reject { |constraint| constraint["status"] == "unsupported" }.each do |constraint|
          hints = {}
          collect_literal_hints(constraint.fetch("ast"), hints)
          hints.each do |name, types|
            types = types.uniq
            if types.length > 1
              @issues << "constraint #{constraint['id']} uses #{name} as #{types.join(' and ')}"
              constraint["status"] = "unsupported"
              constraint["reason"] = "conflicting literal types for #{name}"
            elsif @variables.key?(name) && @variables[name] != types.first
              @issues << "constraint #{constraint['id']} treats #{name} as #{types.first}, declared #{@variables[name]}"
              constraint["status"] = "unsupported"
              constraint["reason"] = "type mismatch for #{name}"
            else
              @variables[name] ||= types.first
            end
          end
          missing = constraint.fetch("variables") - @variables.keys
          next if missing.empty?

          @issues << "constraint #{constraint['id']} has no type for #{missing.join(', ')}"
          constraint["status"] = "unsupported"
          constraint["reason"] = "unknown type for #{missing.join(', ')}"
        end
        @constraints.each do |constraint|
          next unless constraint["status"] == "supported"

          error = constraint_type_error(constraint.fetch("ast"))
          next unless error

          @issues << "constraint #{constraint['id']} is ill-typed: #{error}"
          constraint["status"] = "unsupported"
          constraint["reason"] = error
        end
      end

      def constraint_type_error(ast)
        case ast
        in PE::Variable(name)
          @variables[name] ? nil : "unknown type for #{name}"
        in PE::Literal(value)
          literal_type(value) == "unknown" ? "unsupported literal #{value.inspect}" : nil
        in PE::Not(operand)
          expect_type(expr_type(operand), "bool", "not")
        in PE::And(left, right)
          expect_type(expr_type(left), "bool", "and") || expect_type(expr_type(right), "bool", "and")
        in PE::Or(left, right)
          expect_type(expr_type(left), "bool", "or") || expect_type(expr_type(right), "bool", "or")
        in PE::Compare(operator, left, right)
          left_type = expr_type(left)
          right_type = expr_type(right)
          if %w[< <= > >=].include?(operator)
            return "ordering #{operator} needs int operands, got #{left_type} and #{right_type}" unless left_type == "int" && right_type == "int"
          elsif left_type != right_type
            return "cannot compare #{left_type} with #{right_type}"
          end
          nil
        else
          "unsupported expression #{ast.class}"
        end
      end

      def expr_type(ast)
        case ast
        in PE::Variable(name) then @variables[name]
        in PE::Literal(value) then literal_type(value)
        in PE::Compare then "bool"
        in PE::Not | PE::And | PE::Or then "bool"
        else nil
        end
      end

      def expect_type(actual, expected, operator)
        actual == expected ? nil : "#{operator} needs #{expected} operands, got #{actual}"
      end

      def declared_types(node)
        source = node["variables"] || node["variable_types"] || {}
        case source
        when Array
          source.to_h { |item| [item.fetch("name"), item.fetch("type")] }
        when Hash
          source.transform_keys(&:to_s).transform_values(&:to_s)
        else
          @issues << "assumption #{node['id']} has an invalid variables declaration"
          {}
        end
      rescue KeyError
        @issues << "assumption #{node['id']} has a variable without name/type"
        {}
      end

      def collect_literal_hints(ast, hints)
        case ast
        in PE::Compare(_operator, left, right)
          if left.is_a?(PE::Variable) && right.is_a?(PE::Literal)
            (hints[left.name] ||= []) << literal_type(right.value)
          end
          if right.is_a?(PE::Variable) && left.is_a?(PE::Literal)
            (hints[right.name] ||= []) << literal_type(left.value)
          end
          collect_literal_hints(left, hints) unless left.is_a?(PE::Variable) || left.is_a?(PE::Literal)
          collect_literal_hints(right, hints) unless right.is_a?(PE::Variable) || right.is_a?(PE::Literal)
        in PE::And(left, right)
          collect_literal_hints(left, hints)
          collect_literal_hints(right, hints)
        in PE::Or(left, right)
          collect_literal_hints(left, hints)
          collect_literal_hints(right, hints)
        in PE::Not(operand)
          collect_literal_hints(operand, hints)
        in PE::Variable
          (hints[ast.name] ||= []) << "bool"
        else
          nil
        end
      end

      def literal_type(value)
        case value
        when true, false then "bool"
        when Integer then "int"
        when String then "str"
        else "unknown"
        end
      end

      def claim_variables(node)
        raw = []
        raw << node["claim"] if node["claim"].is_a?(Hash)
        raw.concat(Array(node["constraints"])) if node["constraints"].is_a?(Array)
        raw.filter_map do |claim|
          next claim["variable"] if claim.is_a?(Hash) && claim["variable"]
          next claim["left"] if claim.is_a?(Hash) && claim["left"].is_a?(String) && !claim["left"].match?(/\A-?\d+\z/)

          nil
        end
      end
    end

    # Real SMT check over the normalized constraint conjunction. SAT results
    # are re-evaluated in Ruby; UNSAT results carry the named core. A missing
    # solver, timeout, unknown, or unsupported translation is never SAT.
    class ConstraintSatisfiability
      def initialize(ir, solver: nil, timeout_seconds: 30)
        @ir = ir
        @solver = solver
        @timeout_seconds = timeout_seconds
      end

      def check
        constraints = @ir.constraints.reject { |constraint| constraint["status"] == "unsupported" }
        unsupported = @ir.unsupported_constraints
        unless unsupported.empty?
          return report("unsupported", {
            "reason" => "typed constraint IR contains unsupported constraints",
            "unsupported_constraints" => unsupported.map { |constraint| constraint["id"] }
          })
        end
        unless @ir.issues.empty?
          return report("unsupported", {
            "reason" => "typed constraint IR could not normalize every constraint",
            "issues" => @ir.issues
          })
        end
        return report("sat", { "model" => {}, "witness_verification" => { "status" => "verified", "empty" => true } }) if constraints.empty?

        script = build_script(constraints, model: true)
        output, success = run(script)
        first = output.lines.first.to_s.strip
        if first == "unsat"
          core_script = build_script(constraints, model: false, core: true)
          core_output, = run(core_script)
          core_indexes = core_output.scan(/\bc_(\d+)\b/).flatten.map(&:to_i).uniq.sort
          core_ids = core_indexes.filter_map { |index| constraints[index] && constraints[index]["id"] }
          return report("unsat", {
            "reason" => "the conjunction of normalized constraints is unsatisfiable",
            "unsat_core" => core_ids,
            "contradiction_set" => core_ids.map { |id| constraints.find { |constraint| constraint["id"] == id } }.compact,
            "script_sha256" => Digest::SHA256.hexdigest(script),
            "solver" => solver_name
          })
        end
        if first == "sat" && success
          model = decode_model(output)
          verification = verify_model(constraints, model)
          status = verification["status"] == "verified" ? "sat" : "witness_verification_failed"
          return report(status, {
            "model" => model,
            "witness_verification" => verification,
            "script_sha256" => Digest::SHA256.hexdigest(script),
            "solver" => solver_name
          })
        end
        if first == "unknown"
          return report("unknown", { "detail" => first_lines(output), "script_sha256" => Digest::SHA256.hexdigest(script) })
        end
        if first == "timeout" || (!success && output.match?(/timeout|interrupted|tlimit|killed/i))
          return report("timeout", { "detail" => first_lines(output), "script_sha256" => Digest::SHA256.hexdigest(script) })
        end

        report("solver_error", { "detail" => first_lines(output), "exit_success" => success,
                                 "script_sha256" => Digest::SHA256.hexdigest(script) })
      rescue Errno::ENOENT, Errno::EACCES => error
        report("solver_unavailable", { "reason" => "#{error.class}: #{error.message}" })
      rescue StandardError => error
        report("solver_error", { "reason" => "#{error.class}: #{error.message}" })
      end

      private

      def report(status, extra)
        {
          "schema_version" => 1,
          "kind" => "rails_formal_constraint_satisfiability",
          "status" => status,
          "satisfiable" => status == "sat",
          "solver" => solver_name,
          "trust_boundary" => "Z3 is trusted for the SAT/UNSAT answer; SAT models are re-evaluated; UNSAT cores are named assertion sets, not Lean proofs.",
          "limitations" => [
            "Set membership, size, quantifiers, and non-linear arithmetic are outside the IR.",
            "An unknown, timeout, or unavailable solver is not evidence of satisfiability.",
            "The check covers the declared constraints only; it does not prove the assumptions are true."
          ]
        }.merge(extra)
      end

      def solver_name
        return "injected" if @solver.respond_to?(:check) || @solver.respond_to?(:call)

        File.basename((@solver || ENV.fetch("Z3_BIN", "z3")).to_s)
      end

      def run(script)
        if @solver.respond_to?(:check)
          value = @solver.check(script)
          return normalize_injected(value)
        end
        if @solver.respond_to?(:call)
          value = @solver.call(script)
          return normalize_injected(value)
        end

        command = @solver || ENV.fetch("Z3_BIN", "z3")
        output, status = Open3.capture2e(command, "-in", "-T:#{@timeout_seconds}", stdin_data: script)
        [output, status.success?]
      end

      def normalize_injected(value)
        case value
        when Hash
          return [value.fetch("output", ""), value.fetch("success", true)]
        when Array
          output, success = value
          [output.to_s, success == true]
        else
          [value.to_s, true]
        end
      end

      def build_script(constraints, model:, core: false)
        solver_setup = core ? ["(set-option :produce-unsat-cores true)"] : []
        assertions = constraints.each_with_index.map do |constraint, index|
          "(assert (! #{smt_formula(constraint.fetch('ast'))} :named c_#{index}))"
        end
        tail = core ? ["(check-sat)", "(get-unsat-core)"] : ["(check-sat)", (model ? "(get-model)" : "")]
        [
          "(set-logic ALL)",
          *solver_setup,
          *@ir.variables.map { |name, type| "(declare-const #{smt_symbol(name)} #{smt_sort(type)})" },
          *assertions,
          *tail
        ].reject(&:empty?).join("\n")
      end

      def smt_formula(ast)
        case ast
        in PE::Variable(name) then smt_symbol(name)
        in PE::Literal(value) then smt_literal(value)
        in PE::Not(operand) then "(not #{smt_formula(operand)})"
        in PE::And(left, right) then "(and #{smt_formula(left)} #{smt_formula(right)})"
        in PE::Or(left, right) then "(or #{smt_formula(left)} #{smt_formula(right)})"
        in PE::Compare(operator, left, right)
          "(#{smt_operator(operator)} #{smt_formula(left)} #{smt_formula(right)})"
        else
          raise ArgumentError, "IR contains an unsupported SMT node #{ast.class}"
        end
      end

      def smt_operator(operator)
        case operator
        when "==" then "="
        when "!=" then "distinct"
        when "<", "<=", ">", ">=" then operator
        else raise ArgumentError, "unsupported SMT operator #{operator}"
        end
      end

      def smt_symbol(name)
        "|v_#{name.gsub('|', '_')}|"
      end

      def smt_sort(type)
        case type
        when "int" then "Int"
        when "bool" then "Bool"
        when "str" then "String"
        else raise ArgumentError, "unsupported SMT sort #{type}"
        end
      end

      def smt_literal(value)
        case value
        when true then "true"
        when false then "false"
        when Integer then value.negative? ? "(- #{value.abs})" : value.to_s
        when String then "\"#{value.gsub('"', '""')}\""
        else raise ArgumentError, "unsupported SMT literal #{value.inspect}"
        end
      end

      def decode_model(output)
        model = {}
        output.scan(/\(define-fun\s+(\S+)\s+\(\)\s+(\w+)\s+(.+?)\)\s*(?=\n|$)/m) do |raw_name, sort, raw_value|
          name = raw_name.delete("|").delete_prefix("v_")
          next unless @ir.variables.key?(name)

          model[name] = decode_value(raw_value.strip, sort)
        end
        model
      end

      def decode_value(text, sort)
        case sort
        when "Int"
          case text
          when /\A\(-\s*(\d+)\)\z/ then -Integer(::Regexp.last_match(1))
          when /\A-?\d+\z/ then Integer(text)
          else raise ArgumentError, "unsupported integer model value #{text}"
          end
        when "Bool"
          return true if text == "true"
          return false if text == "false"

          raise ArgumentError, "unsupported boolean model value #{text}"
        when "String"
          match = text.match(/\A"(.*)"\z/m) or raise ArgumentError, "unsupported string model value #{text}"
          match[1].gsub('""', '"')
        else
          raise ArgumentError, "unsupported model sort #{sort}"
        end
      end

      def verify_model(constraints, model)
        missing = @ir.variables.keys - model.keys
        return { "status" => "failed", "reason" => "model is missing #{missing.join(', ')}" } unless missing.empty?

        constraints.each do |constraint|
          value = PE.evaluate(constraint.fetch("ast"), model)
          return { "status" => "failed", "reason" => "constraint #{constraint['id']} is false in the model",
                   "model" => model } unless value == true
        rescue PE::EvaluationError => error
          return { "status" => "failed", "reason" => "#{constraint['id']}: #{error.class}: #{error.message}", "model" => model }
        end
        { "status" => "verified", "model" => model, "constraints" => constraints.map { _1["id"] } }
      end

      def first_lines(text)
        text.lines.first(5).join
      end
    end

    # #26 Assumption dependency graph with a typed constraint IR and a real
    # SMT satisfiability check.
    class AssumptionGraph
      KINDS = %w[type db_enforced approval_required proved observed llm_hypothesis].freeze
      PROVABLE = %w[proved db_enforced approval_required type].freeze
      PROOF_STATUSES = %w[unproved proved refuted unknown].freeze

      def self.category_for(kind)
        case kind
        when "type" then "type"
        when "db_enforced" then "database_constraint"
        when "approval_required" then "approval"
        when "proved" then "proof"
        when "observed" then "observation"
        when "llm_hypothesis" then "llm_hypothesis"
        else "unknown"
        end
      end

      def initialize(nodes, solver: nil, timeout_seconds: 30)
        @nodes = nodes
        @solver = solver
        @timeout_seconds = timeout_seconds
      end

      # Classifies assumptions and rejects unconditional claims that are only
      # observations or LLM hypotheses. Proof status is independent of the
      # assumption kind: an observed constraint can be `proved` as a fact about
      # the observed sample, but it still cannot become an unconditional rule.
      def classify
        ir = constraint_ir
        @nodes.map do |node|
          kind = node.fetch("kind")
          proof_status = node.fetch("proof_status", "unproved")
          assumption = ir.assumptions.find { |item| item["id"] == node.fetch("id") } || {}
          {
            "id" => node.fetch("id"),
            "kind" => kind,
            "category" => self.class.category_for(kind),
            "origin" => node["provenance"],
            "subject" => assumption["subject"],
            "scope" => assumption["scope"],
            "approval_status" => assumption["approval_status"],
            "provenance" => node["provenance"],
            "proof_status" => proof_status,
            "proof_ref" => node["proof_ref"],
            "unconditional" => node["unconditional"] == true,
            "dependency_digest" => assumption["dependency_digest"],
            "digest" => assumption["digest"],
            "promotion_allowed" => promotion_allowed?(node),
            "reason" => promotion_reason(node)
          }
        end
      end

      def to_h
        ir = constraint_ir
        satisfiability = satisfiability_report
        by_id = @nodes.to_h { |node| [node.fetch("id"), node] }
        hard_issues = graph_issues(by_id)
        hard_issues.concat(ir.issues)
        declared = contradiction_nodes(by_id)
        hard_issues.concat(declared)
        issues = hard_issues.dup
        issues.concat(satisfiability_issues(satisfiability))
        sat = satisfiability.fetch("status")
        status = if hard_issues.any? || %w[unsat witness_verification_failed solver_error unsupported].include?(sat)
          "invalid"
        elsif sat == "sat" && ir.issues.empty?
          "valid"
        else
          "needs_review"
        end
        {
          "schema_version" => 1,
          "kind" => "rails_formal_assumption_graph",
          "nodes" => @nodes,
          "classifications" => classify,
          "edges" => @nodes.flat_map { |node| Array(node["depends_on"]).map { |dependency| { "from" => node["id"], "to" => dependency } } },
          "constraint_ir" => ir.to_h,
          "satisfiability" => satisfiability,
          "issues" => issues.uniq,
          "contradictions" => (declared + Array(satisfiability["unsat_core"]).map { |id| "satisfiability core: #{id}" }).uniq,
          "unsat_core" => satisfiability["unsat_core"] || [],
          "satisfiable" => sat == "sat",
          "status" => status,
          "unconditional" => @nodes.select { |node| node["unconditional"] == true }.map { |node| node["id"] },
          "conditional" => @nodes.reject { |node| node["unconditional"] == true }.map { |node| node["id"] },
          "trust_boundary" => satisfiability.fetch("trust_boundary"),
          "limitations" => [
            "The graph records declared provenance; it does not verify that an external observation is sound.",
            "Observed and LLM-hypothesis nodes can never be promoted to unconditional without a separate proof.",
            "Satisfiability is checked over the typed constraint IR with a real SMT solver; unknown, timeout, or unsupported is not SAT.",
            "The SMT result covers the declared constraints only; it is not a proof of the assumptions themselves."
          ]
        }
      end

      # Promotion requires an explicit proof record. The graph never accepts a
      # bare `to: "proved"` call for observation-derived or LLM nodes.
      def promote(id, to:, proof: nil)
        node = @nodes.find { |item| item["id"] == id } or raise InvalidDomain, "unknown assumption #{id}"
        unless to == "proved" && PROVABLE.include?(node.fetch("kind"))
          raise UnsafePromotion, "cannot promote #{node.fetch('kind')} assumption #{id} to #{to}"
        end
        unless proof.is_a?(Hash) && %w[passed proved].include?(proof["result"].to_s) && proof["ref"].to_s.strip != ""
          raise UnsafePromotion, "promotion of #{id} needs a proof record with ref and result"
        end
        if proof["assumption_ids"] && Array(proof["assumption_ids"]).map(&:to_s).sort != [id] + Array(node["depends_on"]).map(&:to_s).sort
          raise UnsafePromotion, "promotion of #{id} cites a different assumption closure"
        end

        node.merge("kind" => "proved", "proof_status" => "proved", "proof_ref" => proof["ref"], "unconditional" => true)
      end

      # R3: bind a conditional proof to its assumptions and checked constraint
      # set. A proof is only `proved` when every assumption is unconditional and
      # provable, the proof cites the exact closure and constraint digest, the
      # constraints are SMT-satisfiable, and no observation/LLM node is being
      # laundered as an unconditional proof.
      def conditional_proof(assumption_ids:, constraint_ids:, proof:)
        ir = constraint_ir
        by_id = @nodes.to_h { |node| [node.fetch("id"), node] }
        closure = assumption_closure(assumption_ids, by_id)
        issues = []
        unknown = closure - by_id.keys
        issues << "unknown assumptions: #{unknown.join(', ')}" unless unknown.empty?
        cycle = closure.any? { |id| cycle_nodes(by_id).flatten.include?(id) }
        issues << "assumption closure contains a cycle" if cycle
        closure.each do |id|
          node = by_id[id]
          next unless node
          next unless %w[observed llm_hypothesis].include?(node["kind"]) && node["proof_status"] == "proved"

          issues << "assumption #{id} is #{node['kind']}-derived and cannot be a proved hypothesis"
        end
        selected = ir.constraints.select { |constraint| Array(constraint_ids).include?(constraint["id"]) }
        missing_constraints = Array(constraint_ids) - selected.map { |constraint| constraint["id"] }
        issues << "unknown checked constraints: #{missing_constraints.join(', ')}" unless missing_constraints.empty?
        constraint_digest = ConstraintCanon.digest(selected.map { |constraint| [constraint["id"], constraint["digest"]] })
        proof = {} unless proof.is_a?(Hash)
        proof_ref = proof["ref"].to_s
        issues << "proof needs a ref and a passed/proved result" unless proof_ref != "" && %w[passed proved].include?(proof["result"].to_s)
        if Array(proof["assumption_ids"]).map(&:to_s).sort != closure.sort
          issues << "proof assumption_ids do not match the assumption closure"
        end
        issues << "proof constraint_digest does not match the checked constraints" unless proof["constraint_digest"] == constraint_digest
        if Array(proof["constraint_ids"]).map(&:to_s).sort != Array(constraint_ids).map(&:to_s).sort
          issues << "proof constraint_ids do not match the checked constraints"
        end

        satisfiability = satisfiability_report
        status = if issues.any?
          "invalid"
        elsif satisfiability.fetch("status") != "sat"
          "conditional"
        elsif closure.any? { |id| by_id[id] && by_id[id]["unconditional"] != true }
          "conditional"
        else
          "proved"
        end
        {
          "schema_version" => 1,
          "kind" => "rails_formal_conditional_proof",
          "status" => status,
          "assumption_closure" => closure,
          "assumption_digests" => closure.to_h { |id| [id, by_id.dig(id, "digest")] },
          "constraint_ids" => selected.map { |constraint| constraint["id"] },
          "constraint_digest" => constraint_digest,
          "proof_ref" => proof_ref,
          "satisfiability" => satisfiability,
          "issues" => issues,
          "trust_boundary" => "This is a conditional binding record, not a kernel-checked theorem."
        }
      end

      # Revalidate a previously reviewed graph. A changed assumption (version or
      # digest) and every transitive dependent must be re-reviewed; unchanged
      # nodes remain reusable evidence. Removed assumptions are reported and
      # invalidate their former dependents.
      def revalidate(previous_nodes)
        current = @nodes.to_h { |node| [node.fetch("id"), node] }
        previous = previous_nodes.to_h { |node| [node.fetch("id"), node] }
        removed = previous.keys - current.keys
        changed = removed.dup
        current.each do |id, node|
          prior = previous[id]
          changed << id if prior.nil? || changed?(prior, node)
        end
        stale = changed.dup
        changed.each do |id|
          stale.concat(dependents_of(id, current))
          stale.concat(dependents_of(id, previous)) if removed.include?(id)
        end
        {
          "status" => stale.empty? ? "unchanged" : "revalidation_required",
          "changed" => changed.uniq.sort,
          "removed" => removed.sort,
          "stale" => stale.uniq.sort,
          "required_actions" => stale.empty? ? [] : ["re-review stale assumptions and their dependents", "re-run proofs that cite a changed assumption"],
          "note" => "A changed or removed assumption invalidates its dependents even when their own text did not change."
        }
      end

      def dependents_of(id, by_id = @nodes.to_h { |node| [node.fetch("id"), node] })
        result = []
        queue = [id]
        visited = Set.new
        until queue.empty?
          current = queue.shift
          next if visited.include?(current)

          visited << current
          by_id.each do |candidate, node|
            next unless Array(node["depends_on"]).include?(current)
            next if result.include?(candidate)

            result << candidate
            queue << candidate
          end
        end
        result.uniq
      end

      private

      def constraint_ir
        @constraint_ir ||= ConstraintIR.new(@nodes)
      end

      def satisfiability_report
        @satisfiability_report ||= ConstraintSatisfiability.new(
          constraint_ir, solver: @solver, timeout_seconds: @timeout_seconds
        ).check
      end

      def graph_issues(by_id)
        issues = []
        @nodes.each do |node|
          id = node["id"].to_s
          kind = node.fetch("kind")
          proof_status = node.fetch("proof_status", "unproved")
          issues << "assumption needs a nonempty id" if id.strip.empty?
          issues << "unknown assumption kind #{kind.inspect}" unless KINDS.include?(kind)
          issues << "unknown proof status #{proof_status.inspect}" unless PROOF_STATUSES.include?(proof_status)
          issues << "assumption #{node['id']} has no provenance" unless provenance_present?(node["provenance"])
          if proof_status == "proved" && node["proof_ref"].to_s.strip.empty?
            issues << "assumption #{node['id']} is proved but has no proof_ref"
          end
          if %w[observed llm_hypothesis].include?(kind) && proof_status == "proved"
            issues << "assumption #{node['id']} is #{kind}-derived and cannot be promoted to an unconditional proof"
          end
          if node["unconditional"] == true && !PROVABLE.include?(kind)
            issues << "assumption #{node['id']} is marked unconditional but is #{kind}"
          end
          if kind == "approval_required" && node["unconditional"] == true && node.dig("approval", "status").to_s != "approved"
            issues << "assumption #{node['id']} is unconditional but has no approved approval record"
          end
          Array(node["depends_on"]).each do |dependency|
            issues << "assumption #{node['id']} depends on missing #{dependency}" unless by_id.key?(dependency)
          end
        end
        issues.concat(cycle_nodes(by_id).map { |cycle| "assumption cycle: #{cycle.join(' -> ')}" })
        issues
      end

      def satisfiability_issues(satisfiability)
        case satisfiability.fetch("status")
        when "sat" then []
        when "unsat" then ["constraint conjunction is unsatisfiable"]
        when "unsupported" then ["constraint conjunction is unsupported by the SMT IR"]
        when "solver_unavailable" then ["SMT solver is unavailable; satisfiability is unknown"]
        when "timeout" then ["SMT solver timed out; satisfiability is unknown"]
        when "unknown" then ["SMT solver returned unknown; satisfiability is unknown"]
        when "witness_verification_failed" then ["SMT model failed canonical re-evaluation; satisfiability is unverified"]
        else ["SMT solver error; satisfiability is unverified: #{satisfiability['detail'] || satisfiability['reason']}"]
        end
      end

      def category(kind) = self.class.category_for(kind)

      def provenance_present?(provenance)
        return false if provenance.nil?
        return !provenance.strip.empty? if provenance.is_a?(String)

        provenance.is_a?(Hash) && provenance.any? { |key, value| %w[source artifact evidence].include?(key) && !value.to_s.strip.empty? }
      end

      def promotion_allowed?(node)
        PROVABLE.include?(node.fetch("kind")) && node.fetch("proof_status", "unproved") == "proved" && !node["proof_ref"].to_s.empty?
      end

      def promotion_reason(node)
        return "proof reference is required" if node.fetch("proof_status", "unproved") == "proved" && node["proof_ref"].to_s.empty?
        return "#{node.fetch('kind')} assumptions are not provable by the graph" unless PROVABLE.include?(node.fetch("kind"))

        "eligible when a proof record is supplied"
      end

      def changed?(prior, current)
        keys = %w[version digest proof_ref claim constraints expression scope approval variables depends_on]
        keys.any? { |key| prior.key?(key) && ConstraintCanon.sort(prior[key]) != ConstraintCanon.sort(current[key]) } ||
          prior.fetch("dependencies_digest", nil) != current.fetch("dependencies_digest", nil)
      end

      def contradiction_nodes(by_id)
        issues = []
        by_id.each do |id, node|
          Array(node["negates"]).each do |other|
            if node["unconditional"] == true && by_id.dig(other, "unconditional") == true
              issues << "contradiction: #{id} negates unconditional #{other}"
            end
          end
          Array(node["exclusive_with"]).each do |other|
            next unless other.to_s > id # report each unordered pair once

            if node["unconditional"] == true && by_id.dig(other, "unconditional") == true
              issues << "contradiction: #{id} is exclusive with unconditional #{other}"
            end
          end
          claim = node["claim"]
          next unless claim.is_a?(Hash) && claim["variable"] && claim["operator"] && claim.key?("value")

          by_id.each do |other_id, other|
            next if other_id == id

            other_claim = other["claim"]
            next unless other["unconditional"] == true && node["unconditional"] == true && other_claim.is_a?(Hash)
            next unless other_claim["variable"] == claim["variable"]
            next unless contradiction_between_claims?(claim, other_claim)

            issues << "contradiction: #{id} and #{other_id} make incompatible unconditional claims"
          end
        end
        issues.uniq
      end

      # Pairwise diagnostic only. The SMT check is authoritative; this method
      # exists so an obvious pair is reported even when the solver is absent.
      def contradiction_between_claims?(left, right)
        left_op = left["operator"].to_s
        right_op = right["operator"].to_s
        left_value = left["value"]
        right_value = right["value"]
        return false unless left_value.is_a?(Numeric) && right_value.is_a?(Numeric)

        if left_op == "=" && right_op == "="
          return left_value != right_value
        end
        if (left_op == "=" && right_op == "!=") || (left_op == "!=" && right_op == "=")
          equality = left_op == "=" ? left_value : right_value
          inequality = left_op == "=" ? right_value : left_value
          return equality == inequality
        end
        return false if left_op == "!=" || right_op == "!="

        lower = ->(operator, value) { %w[> >=].include?(operator) ? [value, operator == ">"] : nil }
        upper = ->(operator, value) { %w[< <=].include?(operator) ? [value, operator == "<"] : nil }
        left_lower = lower.call(left_op, left_value)
        left_upper = upper.call(left_op, left_value)
        right_lower = lower.call(right_op, right_value)
        right_upper = upper.call(right_op, right_value)
        low = [left_lower, right_lower].compact.max_by(&:first)
        high = [left_upper, right_upper].compact.min_by(&:first)
        return false unless low && high

        low.first > high.first || (low.first == high.first && (low.last || high.last))
      end

      def cycle_nodes(by_id)
        cycles = []
        by_id.each_key do |start|
          stack = [[start, [start]]]
          until stack.empty?
            current, path = stack.pop
            Array(by_id[current]&.fetch("depends_on", [])).each do |next_id|
              if next_id == start
                cycles << (path + [start])
              elsif !path.include?(next_id)
                stack << [next_id, path + [next_id]]
              end
            end
          end
        end
        cycles.uniq
      end

      def assumption_closure(ids, by_id)
        closure = []
        queue = Array(ids).map(&:to_s)
        until queue.empty?
          id = queue.shift
          next if closure.include?(id)

          closure << id
          node = by_id[id]
          queue.concat(Array(node && node["depends_on"]).map(&:to_s))
        end
        closure.sort
      end
    end
    # #27 Pre/post snapshot, result, exception, and effect IR for state
    # transitions. Separates selected operation, enabledness, outcome,
    # rejection reason, and typed missing-vs-nil observation completeness.
    class TransitionIR
      REQUIRED = %w[operation snapshot_before snapshot_after effects].freeze

      def self.from_observations(observations)
        raise InvalidDomain, "no transition observations" if observations.nil? || observations.empty?

        all_keys = observations.flat_map do |obs|
          before = obs.is_a?(Hash) && obs["snapshot_before"].is_a?(Hash) ? obs["snapshot_before"].keys : []
          after = obs.is_a?(Hash) && obs["snapshot_after"].is_a?(Hash) ? obs["snapshot_after"].keys : []
          before + after
        end.uniq.sort

        normalized = observations.each_with_index.map do |observation, index|
          missing = REQUIRED - observation.keys
          raise InvalidDomain, "transition observation #{index} is missing #{missing.join(', ')}" unless missing.empty?
          unless observation["snapshot_before"].is_a?(Hash) && observation["snapshot_after"].is_a?(Hash)
            raise InvalidDomain, "transition observation #{index} snapshots must be objects"
          end
          unless observation["effects"].is_a?(Array)
            raise InvalidDomain, "transition observation #{index} effects must be an array"
          end
          if observation["result"] && observation["exception"]
            raise InvalidDomain, "transition observation #{index} cannot have both result and exception"
          end

          before = observation.fetch("snapshot_before")
          after = observation.fetch("snapshot_after")
          outcome = TransitionVerifier.infer_outcome(observation)
          enabledness = TransitionVerifier.infer_enabledness(observation, outcome)
          missing_before = all_keys - before.keys
          missing_after = all_keys - after.keys
          completeness = missing_before.empty? && missing_after.empty? ? "complete" : "partial"

          {
            "id" => observation["id"] || "obs-#{index}",
            "operation" => observation.fetch("operation").to_s,
            "selected_operation" => observation.fetch("operation").to_s,
            "enabledness" => enabledness,
            "outcome" => outcome,
            "rejection_reason" => observation["rejection_reason"],
            "enabled_operations" => Array(observation["enabled_operations"]).map(&:to_s).uniq,
            "disabled_operations" => Array(observation["disabled_operations"]).map(&:to_s).uniq,
            "inputs" => observation["inputs"].is_a?(Hash) ? observation["inputs"] : {},
            "snapshot_before" => before,
            "snapshot_after" => after,
            "typed_snapshot_before" => TransitionVerifier.typed_snapshot(before, all_keys),
            "typed_snapshot_after" => TransitionVerifier.typed_snapshot(after, all_keys),
            "observation_completeness" => completeness,
            "missing_before_keys" => missing_before,
            "missing_after_keys" => missing_after,
            "pre" => before,
            "post" => after,
            "result" => observation["result"],
            "exception" => observation["exception"],
            "effects" => observation.fetch("effects").map(&:to_s),
            "effect" => observation.fetch("effects").map(&:to_s)
          }
        end

        operations = (normalized.map { _1.fetch("operation") } +
                      normalized.flat_map { _1.fetch("enabled_operations") } +
                      normalized.flat_map { _1.fetch("disabled_operations") }).uniq.sort
        diagnostics = TransitionVerifier.diagnose_observations(normalized, all_keys)

        {
          "schema_version" => 2,
          "kind" => "rails_formal_transition_ir",
          "variable_keys" => all_keys,
          "observations" => normalized,
          "operations" => operations,
          "diagnostics" => diagnostics,
          "canonical_semantics" => TransitionVerifier.canonical_semantics_spec
        }
      end
    end

    class TransitionSynthesis
      MAX_ENUMERATED_BOOLEANS = 12

      def initialize(ir)
        @ir = ir
        @observations = ir.fetch("observations")
      end

      def synthesize(limit: 64)
        raise InvalidDomain, "limit must be a positive integer" unless limit.is_a?(Integer) && limit.positive?

        operations = @ir.fetch("operations").to_h do |operation|
          observed = @observations.select { _1.fetch("operation") == operation }
          [operation, synthesize_operation(operation, observed)]
        end
        search = search_unobserved(operations, limit: limit)
        model = {
          "schema_version" => 2,
          "kind" => "rails_formal_transition_model",
          "canonical_semantics" => TransitionVerifier.canonical_semantics_spec,
          "diagnostics" => Array(@ir["diagnostics"]),
          "operations" => operations,
          "observed_operation_count" => operations.count { |_, defn| defn.fetch("observations").positive? },
          "unobserved_operations" => operations.select { |_, defn| defn.fetch("observations").zero? }.keys,
          "unobserved_transitions" => search,
          "limitations" => [
            "Guards and updates are synthesized only from explicit enabledness and complete typed observations.",
            "Missing pre/post variables are never imputed with default literals; they yield unknown_partial_observation.",
            "A frame/non-update claim covers only keys present in both before and after snapshots across all observations.",
            "Nondeterministic transitions are reported as unobserved choices; they are not resolved by preference.",
            "Unobserved transitions are searched over the synthesized finite model within the caller's budget; guard errors fail closed."
          ]
        }
        model["observation_replay"] = TransitionVerifier.verify_observation_replay(model, @ir)
        model
      end

      # #27 Explore the synthesized transition model from every observed
      # pre-state and report transitions that were never observed, strictly
      # respecting the caller-supplied search budget `limit`.
      def unobserved_transitions(limit: 64)
        synthesize(limit: limit).fetch("unobserved_transitions")
      end

      # #27 logical inclusion and non-vacuity over the finite boolean fragment.
      # Direction: synthesized_guard(s) => test_guard(s).
      def check_test_inclusion(operation, test_guard)
        model = synthesize.fetch("operations").fetch(operation)
        candidate = model.fetch("guard").fetch("expression")
        return { "status" => "not_synthesized", "reason" => model.dig("guard", "reason") } unless candidate

        variables = (PE.variables(PE.parse(candidate)) | PE.variables(PE.parse(test_guard))).uniq
        return { "status" => "unknown", "reason" => "too many boolean variables to enumerate" } if variables.length > MAX_ENUMERATED_BOOLEANS
        return { "status" => "unknown", "reason" => "non-boolean variables need SMT" } unless variables.all? { |name| variable_type(name) == "bool" }

        states = boolean_states(variables)
        candidate_states = states.select { |state| PE.evaluate_row(PE.parse(candidate), state) }
        test_states = states.select { |state| PE.evaluate_row(PE.parse(test_guard), state) }
        status = if candidate_states.empty?
          "vacuous"
        elsif (candidate_states - test_states).empty?
          "entailed"
        elsif (candidate_states & test_states).empty?
          "disjoint"
        else
          "not_entailed"
        end
        {
          "status" => status,
          "direction" => "synthesized_guard_implies_test_guard",
          "reverse_entailed" => !test_states.empty? && (test_states - candidate_states).empty?,
          "equivalent" => candidate_states == test_states,
          "variables" => variables.sort,
          "candidate_states" => candidate_states.length,
          "test_states" => test_states.length,
          "non_vacuous" => !candidate_states.empty?
        }
      end

      def check_non_vacuity(operation)
        model = synthesize.fetch("operations").fetch(operation)
        expression = model.dig("guard", "expression")
        return { "status" => "not_synthesized", "reason" => model.dig("guard", "reason") } unless expression

        check_test_inclusion(operation, expression)
      end

      private

      def search_unobserved(operations, limit:)
        observed = @observations.map { |observation| [observation.fetch("operation"), observation.fetch("snapshot_before"), observation.fetch("snapshot_after")] }.to_set
        initial = @observations.map { _1.fetch("snapshot_before") }.uniq
        queue = initial.first(limit).dup
        seen = queue.to_set
        found = []
        unknown_guard_evals = []
        truncated = initial.length > limit
        until queue.empty?
          before = queue.shift
          operations.each do |operation, definition|
            guard_eval = evaluate_operation_guard(definition, before)
            if guard_eval["status"] != "enabled"
              if %w[unknown_guard missing_variable unsupported_null guard_evaluation_error].include?(guard_eval["status"])
                unknown_guard_evals << { "operation" => operation, "before" => before,
                                         "status" => guard_eval["status"], "reason" => guard_eval["reason"] }
              end
              next
            end

            nondeterministic = definition.fetch("updates").select { |_, update| %w[nondeterministic unknown_partial_observation].include?(update.fetch("kind")) }.keys
            if nondeterministic.any?
              found << { "operation" => operation, "before" => before, "after" => nil,
                         "kind" => "nondeterministic_update", "unobserved_variables" => nondeterministic }
              next
            end
            after = NeutralWorkflowReplay.apply(definition, before)
            found << { "operation" => operation, "before" => before, "after" => after, "kind" => "unobserved_transition" } unless observed.include?([operation, before, after])
            next if seen.include?(after)

            if seen.length >= limit
              truncated = true
              next
            end
            seen << after
            queue << after
          end
        end

        unique_found = found.uniq
        output_cap = [limit, 200].min
        output_truncated = unique_found.length > output_cap
        status =
          if truncated
            "truncated"
          elsif !unknown_guard_evals.empty?
            "incomplete_unknown_guards"
          else
            "complete_over_synthesized_model"
          end

        {
          "status" => status,
          "limit" => limit,
          "search_budget" => { "limit" => limit, "states_explored" => seen.length, "exhausted" => truncated },
          "reachability_status" => truncated ? "bounded_truncated" : "bounded_complete_over_known_guards",
          "states_explored" => seen.length,
          "observed_transition_count" => observed.length,
          "unobserved_transition_count" => unique_found.count { _1.fetch("kind") == "unobserved_transition" },
          "nondeterministic_choice_count" => unique_found.count { _1.fetch("kind") == "nondeterministic_update" },
          "unknown_guard_count" => unknown_guard_evals.length,
          "unknown_guard_evaluations" => unknown_guard_evals.first(50),
          "uninspected_transitions" => unknown_guard_evals.length,
          "output_truncated" => output_truncated,
          "transitions" => unique_found.first(output_cap),
          "note" => "A found transition is unobserved, not necessarily reachable in the implementation; replay decides that."
        }
      end

      def evaluate_operation_guard(definition, before)
        guard = definition.fetch("guard")
        unless guard.fetch("status") == "synthesized"
          return { "status" => "unknown_guard", "reason" => guard["reason"] || "guard status is #{guard['status']}" }
        end

        res = TransitionVerifier.evaluate_guard(guard.fetch("expression"), before)
        if res["status"] == "evaluated"
          { "status" => res["value"] ? "enabled" : "disabled" }
        else
          res
        end
      end

      def synthesize_operation(operation, observed)
        before_values = observed.map { _1.fetch("snapshot_before") }
        after_values = observed.map { _1.fetch("snapshot_after") }
        keys = (before_values.flat_map(&:keys) + after_values.flat_map(&:keys)).uniq.sort
        guard = guard_for(operation)
        updates = keys.to_h { |key| [key, classify_update(key, observed)] }
        {
          "operation" => operation,
          "observations" => observed.length,
          "guard" => guard,
          "guard_status" => guard.fetch("status"),
          "updates" => updates,
          "frames" => updates.select { |_, update| update.fetch("kind") == "frame" }.keys,
          "updates_to_state" => updates.reject { |_, update| %w[frame unknown_partial_observation].include?(update.fetch("kind")) }.keys,
          "unknown_update_variables" => updates.select { |_, update| update.fetch("kind") == "unknown_partial_observation" }.keys,
          "nondeterministic_variables" => updates.select { |_, update| update.fetch("kind") == "nondeterministic" }.keys,
          "rejections" => observed.select { _1["outcome"] == "business_rejection" }.map do |obs|
            { "id" => obs.fetch("id"), "rejection_reason" => obs["rejection_reason"],
              "state_changed" => obs.fetch("snapshot_before") != obs.fetch("snapshot_after") }
          end,
          "exceptions" => observed.select { _1["exception"] }.map { { "id" => _1.fetch("id"), "exception" => _1["exception"], "state_changed" => _1.fetch("snapshot_before") != _1.fetch("snapshot_after") } },
          "effects" => observed.flat_map { _1.fetch("effects") }.uniq,
          "effect_coverage" => "observed_only",
          "unobserved_effects" => nil
        }
      end

      # 27.R2: Strictly distinguish missing keys from known nil/false/0/empty.
      # Missing keys NEVER become frames or constant updates.
      # Separate successful transition updates from business rejections / exceptions.
      def classify_update(key, observed)
        executed = observed.select { |obs| obs["outcome"] == "success" }
        return { "kind" => "unknown_partial_observation", "reason" => "no successful observations for update classification" } if executed.empty?

        missing_before = executed.count { |obs| !obs.fetch("snapshot_before").key?(key) }
        missing_after = executed.count { |obs| !obs.fetch("snapshot_after").key?(key) }
        if missing_before.positive? || missing_after.positive?
          present_pairs = executed.select { |obs| obs.fetch("snapshot_before").key?(key) && obs.fetch("snapshot_after").key?(key) }
                                  .map { |obs| [obs.fetch("snapshot_before")[key], obs.fetch("snapshot_after")[key]] }
          return {
            "kind" => "unknown_partial_observation",
            "missing_before_count" => missing_before,
            "missing_after_count" => missing_after,
            "present_pairs" => present_pairs.uniq,
            "reason" => "key #{key.inspect} is missing in #{missing_before} pre-state(s) and #{missing_after} post-state(s); refusing to treat missing as nil or frame"
          }
        end

        pairs = executed.map { |obs| [obs.fetch("snapshot_before")[key], obs.fetch("snapshot_after")[key]] }
        if pairs.all? { |before, after| before == after && before.class == after.class }
          sample = pairs.first&.first
          { "kind" => "frame", "value" => sample,
            "value_type" => TransitionVerifier.typed_value(present: true, value: sample).fetch("type") }
        elsif pairs.map(&:last).uniq.length == 1
          { "kind" => "set_constant", "value" => pairs.first&.last, "before_values" => pairs.map(&:first).uniq }
        elsif pairs.all? { |before, after| before.is_a?(Integer) && after.is_a?(Integer) && (after - before) == (pairs.first[1] - pairs.first[0]) }
          { "kind" => "increment", "delta" => pairs.first[1] - pairs.first[0] }
        else
          { "kind" => "nondeterministic", "observed_pairs" => pairs.uniq }
        end
      end

      # 27.R1 & 27.R2: Guard synthesis uses ONLY explicit enabledness evidence
      # for `operation` (never treating an unselected operation as a negative
      # label) and NEVER imputes missing variables with default_literal.
      def guard_for(operation)
        labeled = []
        @observations.each do |observation|
          label = enabledness_label_for(observation, operation)
          next if label.nil?

          labeled << [observation, label]
        end
        if labeled.empty?
          return { "status" => "unknown", "expression" => nil,
                   "reason" => "no explicit enabledness evidence for #{operation}" }
        end

        variables = labeled.flat_map { |obs, _| obs.fetch("snapshot_before").keys }.uniq.sort
        missing_vars = variables.select { |var| labeled.any? { |obs, _| !obs.fetch("snapshot_before").key?(var) } }
        unless missing_vars.empty?
          return {
            "status" => "unknown_partial_observation",
            "expression" => nil,
            "missing_variables" => missing_vars,
            "reason" => "missing pre-state variable(s) #{missing_vars.join(', ')} cannot be imputed with default literals"
          }
        end

        null_vars = variables.select { |var| labeled.any? { |obs, _| obs.fetch("snapshot_before")[var].nil? } }
        usable_variables = variables - null_vars
        types = usable_variables.to_h { |name| [name, variable_type(name)] }
        unless types.values.all? { |type| %w[bool int str Set[int] Set[str] Set[bool]].include?(type) }
          return { "status" => "not_synthesized", "expression" => nil,
                   "reason" => "non-boolean pre-state variables need a relational grammar" }
        end

        rows = labeled.map do |observation, label|
          values = usable_variables.to_h do |name|
            value = observation.fetch("snapshot_before").fetch(name)
            encoded =
              if value.is_a?(Set)
                "Set(#{value.map { |element| PE.to_quint(PE::Literal.new(element)) }.join(', ')})"
              else
                PE.to_quint(PE::Literal.new(value))
              end
            [name, encoded]
          end
          { "values" => values, "result" => label }
        end

        # Detect contradictory labels for identical pre-states
        by_values = rows.group_by { |r| r.fetch("values") }
        if by_values.any? { |_, grp| grp.map { |r| r.fetch("result") }.uniq.length > 1 }
          return { "status" => "contradictory_evidence", "expression" => nil,
                   "reason" => "identical pre-state has contradictory enabled/disabled labels for #{operation}" }
        end

        facts = { "variables" => usable_variables.map { |name| { "name" => name, "type" => types.fetch(name) } },
                  "rows" => rows, "insufficient_observation_groups" => [] }
        result = PolicyExpressionSynthesizer.synthesize(facts, max_size: 8)
        if %w[synthesized constant_result].include?(result.fetch("status"))
          { "status" => "synthesized", "expression" => result.fetch("expression"), "size" => result["size"],
            "labeled_observations" => labeled.length,
            "positive_observations" => labeled.count { |_, l| l == true },
            "negative_observations" => labeled.count { |_, l| l == false } }
        else
          { "status" => "not_synthesized", "reason" => result.fetch("status") }
        end
      rescue StandardError => error
        { "status" => "not_synthesized", "reason" => "#{error.class}: #{error.message}" }
      end

      def enabledness_label_for(observation, operation)
        if observation.fetch("operation") == operation
          en = observation.fetch("enabledness")
          return true if en == "enabled"
          return false if en == "disabled"
        end
        return true if Array(observation["enabled_operations"]).include?(operation)
        return false if Array(observation["disabled_operations"]).include?(operation)

        nil
      end

      def observations_for_all = @observations

      def variable_type(name)
        values = @observations.flat_map do |obs|
          vals = []
          vals << obs.fetch("snapshot_before")[name] if obs.fetch("snapshot_before").key?(name)
          vals << obs.fetch("snapshot_after")[name] if obs.fetch("snapshot_after").key?(name)
          vals
        end.compact
        return "unknown" if values.empty?
        return "bool" if values.all? { |value| [true, false].include?(value) }
        return "int" if values.all? { |value| value.is_a?(Integer) }
        return "str" if values.all? { |value| value.is_a?(String) }
        return "Set[int]" if values.all? { |value| value.is_a?(Set) && value.all? { _1.is_a?(Integer) } }
        return "Set[str]" if values.all? { |value| value.is_a?(Set) && value.all? { _1.is_a?(String) } }
        return "Set[bool]" if values.all? { |value| value.is_a?(Set) && value.all? { [true, false].include?(_1) } }

        "unknown"
      end

      def boolean_states(variables)
        (0...(1 << variables.length)).map do |bits|
          variables.each_with_index.to_h { |name, index| [name, (bits & (1 << index)).positive? ? "true" : "false"] }
        end
      end
    end

    # #27 Replays synthesized transitions in a neutral, multi-operation
    # workflow. An unobserved transition is replayed only when the caller
    # supplies an executor that can actually run it; a missing run is blocked,
    # not treated as success.
    class NeutralWorkflowReplay
      def self.plan(model, workflow)
        steps = workflow.each_with_index.map do |step, index|
          operation = step.fetch("operation")
          definition = model.fetch("operations")[operation]
          next { "index" => index, "operation" => operation, "status" => "unsupported", "reason" => "operation is not in the synthesized model" } unless definition

          before = step.fetch("before")
          guard = definition.fetch("guard")
          if guard.fetch("status") != "synthesized"
            next { "index" => index, "operation" => operation, "status" => "unobserved_guard", "reason" => guard["reason"] }
          end
          eval_res = TransitionVerifier.evaluate_guard(guard.fetch("expression"), before)
          unless eval_res["status"] == "evaluated"
            next { "index" => index, "operation" => operation, "status" => "guard_evaluation_error",
                   "reason" => eval_res["reason"] }
          end
          enabled = eval_res.fetch("value")
          {
            "index" => index, "operation" => operation, "before" => before,
            "status" => enabled ? "enabled" : "disabled",
            "planned_after" => enabled ? apply(definition, before) : before.dup,
            "nondeterministic_variables" => definition.fetch("nondeterministic_variables"),
            "unknown_update_variables" => Array(definition["unknown_update_variables"]),
            "effect_sequence" => definition.fetch("effects")
          }
        end
        { "schema_version" => 2, "kind" => "rails_formal_neutral_workflow_plan", "steps" => steps,
          "unobserved_transitions" => steps.select { _1["status"] == "enabled" && _1.fetch("nondeterministic_variables", []).any? }.map { _1.fetch("operation") }.uniq }
      end

      def self.apply(definition, before)
        before.dup.tap do |after|
          definition.fetch("updates").each do |key, update|
            case update.fetch("kind")
            when "frame" then after[key] = before[key] if before.key?(key)
            when "set_constant" then after[key] = update.fetch("value")
            when "increment" then after[key] = before.fetch(key) + update.fetch("delta") if before.key?(key) && before[key].is_a?(Integer)
            when "nondeterministic" then after[key] = nil
            when "unknown_partial_observation" then after.delete(key)
            end
          end
        end
      end

      def self.literal_for_state(value)
        if value.is_a?(Set)
          "Set(#{value.map { |element| PE.to_quint(PE::Literal.new(element)) }.join(', ')})"
        else
          PE.to_quint(PE::Literal.new(value))
        end
      end

      # Executor receives (operation, before, step) and returns
      # {"status"=>"observed", "after"=>{...}, "effects"=>[...]}. A mismatch or a
      # missing run is reported, never converted into a pass.
      def self.replay(plan, executor:)
        results = plan.fetch("steps").map do |step|
          next step.merge("replay_status" => "skipped", "reason" => step["reason"]) unless step.fetch("status") == "enabled"

          observed = executor.call(step.fetch("operation"), step.fetch("before", {}), step)
          unless observed.is_a?(Hash) && observed["status"] == "observed"
            next step.merge("replay_status" => "blocked", "reason" => observed.is_a?(Hash) ? observed["status"] : "executor returned no observation")
          end
          expected = step.fetch("planned_after")
          after = observed.fetch("after")
          mismatches = expected.keys.select { |key| expected[key] != after[key] }
          step.merge("replay_status" => mismatches.empty? ? "replayed" : "mismatch", "mismatches" => mismatches,
                     "observed_after" => after, "observed_effects" => observed["effects"])
        end
        { "schema_version" => 1, "kind" => "rails_formal_neutral_workflow_replay", "steps" => results,
          "status" => results.any? { _1.fetch("replay_status") == "mismatch" } ? "mismatch" : "replayed_or_blocked",
          "summary" => results.map { _1.fetch("replay_status") }.tally }
      end
    end

    # #31 Veil UPDR integration. The synthesis step is only invoked for
    # approved safety properties; a result is `proved` only with a
    # kernel-checked certificate, every obligation passed, and a validated
    # reduced-model mapping. CTI, reachable violation, unknown, and unsupported
    # remain distinct.
    class UpdrSynthesis
      APPROVAL_STATUSES = %w[accepted approved].freeze
      OBLIGATIONS = %w[init inductive_closure safety_implication].freeze
      STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
      OBLIGATION_MARKERS = {
        "init" => /\[1\/3\].*initial state/i,
        "inductive_closure" => /\[2\/3\].*preserves/i,
        "safety_implication" => /\[3\/3\].*implies/i
      }.freeze
      QUINT_REPLACEMENTS = {
        "∨" => " or ", "∧" => " and ", "¬" => " not ", "→" => " => ",
        "≠" => " != ", "≤" => " <= ", "≥" => " >= "
      }.freeze

      def self.canonical_json(value)
        case value
        when Hash
          normalized = value.each_with_object({}) { |(key, item), result| result[key.to_s] = item }
          "{#{normalized.keys.sort.map { |key| "#{JSON.generate(key)}:#{canonical_json(normalized.fetch(key))}" }.join(',')}}"
        when Array
          "[#{value.map { |item| canonical_json(item) }.join(',')}]"
        else
          JSON.generate(value)
        end
      end

      def self.certificate_binding_sha256(certificate)
        return nil unless certificate.is_a?(Hash)

        payload = certificate.reject { |key, _| key == "binding_sha256" }
        Digest::SHA256.hexdigest(canonical_json(payload))
      end

      def self.classify(exit_status, text)
        output = text.to_s
        return "unsupported" if output.match?(/unsupported|not supported|cannot synthesize/i)
        return "unknown" if output.match?(/timeout|timed out|unknown result/i)
        return "cti" if output.match?(/counterexample to induction|\bCTI\b|not inductive|inductive invariant fails|fails after/i)
        return "reachable_violation" if output.match?(/counterexample|reachable violation|invariant violated/i)
        return "no_universal_invariant" if output.match?(/no universal inductive invariant/i)
        return "invariant_found" if exit_status == 0 && output.match?(/found an inductive invariant|strengthening clause/i)

        "error"
      end

      def self.property_sha256(property)
        expression = property.fetch("expression").to_s.dup.force_encoding(Encoding::UTF_8).scrub
        Digest::SHA256.hexdigest(expression.gsub(/\s+/, " ").strip)
      end

      def self.quint_expression(expression)
        text = expression.to_s.dup.force_encoding(Encoding::UTF_8).scrub
        text = text.gsub(/¬\s*\(/, "not(")
        text = text.gsub(/¬\s*([A-Za-z_][A-Za-z0-9_]*)/, 'not(\1)')
        QUINT_REPLACEMENTS.reduce(text) { |current, (unicode, ascii)| current.gsub(unicode, ascii) }.strip
      end

      # Returns the approved properties and rejects unreviewed ones. The
      # synthesizer must never be called for the rejected list.
      def self.approved_properties(properties)
        approved = []
        rejected = []
        properties.each do |property|
          approval = property["approval"]
          if approval.nil? && property["approved"] == true
            approval = { "status" => "accepted", "reviewer" => property["reviewer"], "reason" => property["reason"] }
          end
          reason = if property["kind"] != "safety"
            "only safety properties may seed UPDR"
          elsif !approval.is_a?(Hash) || !APPROVAL_STATUSES.include?(approval["status"].to_s)
            "property is not approved"
          elsif %w[reviewer reason].any? { |key| !approval[key].is_a?(String) || approval[key].strip.empty? }
            "approval record lacks reviewer or reason"
          elsif !property["expression"].is_a?(String) || property["expression"].strip.empty?
            "property expression is empty"
          end
          reason ? rejected << { "id" => property["id"], "reason" => reason } : approved << property
        end
        { "approved" => approved, "rejected" => rejected }
      end

      # #31 Convert a real `quint verify --backend=veil
      # --synthesize-invariant` run into the runner payload. A certificate is
      # accepted only when Veil explicitly says the theorem was kernel-checked
      # on the standard axioms. Obligations are not manufactured here: they
      # must come from a separate real check (parse_obligation_output).
      def self.parse_veil_output(exit_status, output, model:, property:, tool_version: nil, command: nil, artifact: nil)
        text = output.to_s.dup.force_encoding(Encoding::UTF_8).scrub
        theorem = text[/Certified:\s*theorem\s+([^\s,]+)/, 1]
        axioms = text[/on the axioms ([^;]+);/, 1]&.split(",")&.map(&:strip)&.reject(&:empty?)
        stated_standard = text.match?(/kernel-checked, standard axioms only/)
        certified = !theorem.nil? && stated_standard && !axioms.nil? &&
                    (axioms - STANDARD_AXIOMS).empty?
        clause = text[/invariant\s+\[[^\]]+\]\s+([^\r\n]+)/, 1]&.strip
        solver_calls = text[/Veil's solver calls:\s*(\d+)/, 1]&.to_i
        classification = classify(exit_status, text)
        certificate = if certified
          body = {
            "kernel_checked" => true,
            "standard_axioms_only" => true,
            "axioms" => axioms,
            "model_sha256" => model["sha256"],
            "property" => property["expression"],
            "property_sha256" => property_sha256(property),
            "theorem" => theorem,
            "inductive_invariant" => clause,
            "output_sha256" => Digest::SHA256.hexdigest(text),
            "command" => command,
            "artifact" => artifact,
            "tool_version" => tool_version,
            "path" => nil
          }
          body.merge("binding_sha256" => certificate_binding_sha256(body))
        end
        {
          "exit_status" => exit_status,
          "output" => text,
          "certificate" => certificate,
          "obligations" => nil,
          "inductive_invariant" => clause,
          "classification" => classification,
          "tool_version" => tool_version,
          "command" => command,
          "artifact" => artifact,
          "resource_usage" => { "veil_solver_calls" => solver_calls }.compact
        }
      end

      # #31 Parse the separate Veil run that checks the three proof
      # obligations. A successful run must show all three checks and
      # `[ok] No violation found`; a violation is attributed to the first
      # failing step, so a CTI (closure) is not confused with a failed safety
      # implication.
      def self.parse_obligation_output(exit_status, output, command: nil, artifact: nil, tool_version: nil)
        text = output.to_s.dup.force_encoding(Encoding::UTF_8).scrub
        failure_index = [text.index(/\[violation\]/i), text.index(/^error:/i)].compact.min
        positions = OBLIGATION_MARKERS.transform_values { |marker| text.index(marker) }
        verdict = text.index(/\[ok\] No violation found/i)
        ordered = positions.values + [verdict]
        success = exit_status == 0 && failure_index.nil? &&
                  ordered.all? && ordered.each_cons(2).all? { |a, b| a < b } &&
                  OBLIGATION_MARKERS.values.all? { |marker| text.scan(marker).one? } &&
                  text.scan(/\[ok\] No violation found/i).one? &&
                  !text.match?(/\b(?:timeout|timed out|interrupted|unknown|unsupported)\b/i)
        last_before_failure = positions.values.compact.select { |position| failure_index && position < failure_index }.max
        results = OBLIGATION_MARKERS.map do |name, _marker|
          position = positions.fetch(name)
          status = if position.nil?
            "missing"
          elsif success
            "passed"
          elsif failure_index.nil?
            "unverified"
          elsif last_before_failure.nil?
            "not_checked"
          elsif position == last_before_failure
            "failed"
          elsif position < last_before_failure
            "passed"
          else
            "not_checked"
          end
          {
            "name" => name,
            "status" => status,
            "basis" => "veil_inductive_check",
            "exit_status" => exit_status,
            "output_sha256" => Digest::SHA256.hexdigest(text),
            "command" => command,
            "artifact" => artifact,
            "tool_version" => tool_version
          }
        end
        {
          "exit_status" => exit_status,
          "output" => text,
          "classification" => success ? "obligations_passed" : "obligation_failed",
          "obligations" => results,
          "command" => command,
          "artifact" => artifact,
          "output_sha256" => Digest::SHA256.hexdigest(text),
          "tool_version" => tool_version
        }
      end

      def self.synthesize(properties:, model:, runner:, obligations: nil, mapping: nil, reduced_model: nil,
                          obligation_runner: nil, reduced_runner: nil, full_ir: nil, reduced_ir: nil,
                          abstraction: nil)
        gate = approved_properties(properties)
        results = gate.fetch("approved").map do |property|
          raw = runner.call(model:, property: property)
          classification = raw["classification"] || classify(raw["exit_status"], raw["output"])
          certificate = certificate_status(raw["certificate"], model:, property:,
                                           execution: raw["execution"], require_binding: true)
          obligation_results = if obligation_runner && certificate.fetch("status") == "valid" && raw["inductive_invariant"]
            checked = obligation_runner.call(model:, property:, candidate: raw["inductive_invariant"],
                                             certificate: raw["certificate"])
            checked.is_a?(Hash) && checked["obligations"].is_a?(Array) ? checked["obligations"] : checked
          else
            obligations || raw["obligations"]
          end
          if obligation_results.is_a?(Array) && raw["certificate"].is_a?(Hash)
            certificate_sha = Digest::SHA256.hexdigest(JSON.generate(raw["certificate"]))
            obligation_results = obligation_results.map do |obligation|
              obligation.merge("certificate_theorem" => raw.dig("certificate", "theorem"),
                               "certificate_sha256" => certificate_sha)
            end
          end
          obligation_report = obligation_status(obligation_results)
          preservation = if mapping && reduced_model
            reduced_raw = reduced_runner&.call(model: reduced_model, property: property)
            ReducedModelPreservation.audit(
              full_model: model, reduced_model:, mapping:, property:, reduced_result: reduced_raw,
              require_proof: true,
              full_ir: full_ir || model["canonical_ir"],
              reduced_ir: reduced_ir || reduced_model["canonical_ir"],
              abstraction: abstraction || mapping["abstraction"] || mapping
            )
          else
            { "status" => "not_checked" }
          end
          proved = classification == "invariant_found" &&
                   certificate.fetch("status") == "valid" &&
                   obligation_report.fetch("status") == "passed" &&
                   execution_evidence?(raw, obligation_results) &&
                   %w[preserved not_checked].include?(preservation.fetch("status"))
          {
            "id" => property.fetch("id"),
            "expression" => property.fetch("expression"),
            "model_sha256" => model["sha256"],
            "classification" => classification,
            "status" => proved ? "proved" : unproved_status(classification, certificate, obligation_report, preservation),
            "certificate" => certificate,
            "obligations" => obligation_report,
            "preservation" => preservation,
            "proof" => proof_evidence(raw, obligation_results, model, property),
            "raw_exit_status" => raw["exit_status"],
            "resource_usage" => raw["resource_usage"],
            "reason" => proved ? nil : unproved_reason(classification, certificate, obligation_report, preservation)
          }
        end
        {
          "schema_version" => 2,
          "kind" => "rails_formal_veil_updr_synthesis",
          "model" => model,
          "results" => results,
          "rejected" => gate.fetch("rejected"),
          "summary" => {
            "approved" => gate.fetch("approved").length,
            "rejected" => gate.fetch("rejected").length,
            "proved" => results.count { _1.fetch("status") == "proved" },
            "cti" => results.count { _1.fetch("classification") == "cti" },
            "reachable_violation" => results.count { _1.fetch("classification") == "reachable_violation" },
            "unknown" => results.count { _1.fetch("status") == "unknown" },
            "unsupported" => results.count { _1.fetch("status") == "unsupported" },
            "not_preserved" => results.count { _1.fetch("status") == "not_preserved" },
            "preservation_structural_only" => results.count { _1.dig("preservation", "status") == "structural_only" },
            "preservation_unknown" => results.count { _1.dig("preservation", "status") == "unknown" },
            "preservation_unsupported" => results.count { _1.dig("preservation", "status") == "unsupported" }
          },
          "limitations" => [
            "UPDR proves an inductive invariant for the supplied Quint model; it does not prove Rails/ActiveRecord refinement.",
            "A certificate is accepted only when kernel_checked, standard_axioms_only, and the model/property/execution/artifact digests bind.",
            "The init/closure/implication obligations come from a separate Veil check; a certificate alone does not supply them.",
            "A structural mapping plus a reduced-side certificate is structural_only, not a preservation proof for the full model.",
            "Preservation is promoted only by the independent finite-state initial/simulation/implication check or a real proof scope.",
            "CTI is not a reachable violation; a reachable violation requires a concrete counterexample trace."
          ]
        }
      end

      def self.execution_evidence?(raw, obligations)
        execution = raw["execution"]
        return false unless execution.is_a?(Hash) && execution["command"].is_a?(Array) && !execution["command"].empty?
        return false unless execution["exit_status"] == 0 && execution["timed_out"] == false && !execution["signal"]

        certificate = raw["certificate"]
        return false unless certificate.is_a?(Hash)
        return false unless certificate["artifact"].is_a?(Hash) &&
                            certificate["artifact"]["sha256"].to_s.match?(/\A[0-9a-f]{64}\z/) &&
                            certificate["output_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)

        Array(obligations).all? do |obligation|
          obligation["exit_status"] == 0 &&
            obligation["command"].is_a?(Array) && !obligation["command"].empty? &&
            obligation["artifact"].is_a?(Hash) &&
            obligation["artifact"]["sha256"] == obligation["output_sha256"] &&
            obligation["artifact"]["sha256"].to_s.match?(/\A[0-9a-f]{64}\z/) &&
            obligation["output_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
        end
      end

      def self.proof_evidence(raw, obligations, model, property)
        certificate = raw["certificate"]
        return nil unless certificate.is_a?(Hash)

        commands = [raw["execution"] && raw["execution"]["command"]]
        commands.concat(Array(obligations).map { |obligation| obligation["command"] })
        artifacts = [certificate["artifact"]]
        artifacts.concat(Array(obligations).map { |obligation| obligation["artifact"] })
        {
          "adapter" => "veil_updr",
          "tool" => "veil",
          "tool_version" => raw["tool_version"] || certificate["tool_version"],
          "model" => { "path" => model["path"], "sha256" => model["sha256"] },
          "property" => { "id" => property["id"], "expression" => property["expression"],
                          "sha256" => property_sha256(property) },
          "certificate" => certificate,
          "certificate_binding_sha256" => certificate["binding_sha256"],
          "obligations" => obligations,
          "execution" => raw["execution"],
          "commands" => commands.compact.uniq,
          "artifacts" => artifacts.compact
        }
      end

      def self.certificate_status(certificate, model:, property:, execution: nil, require_binding: false)
        return { "status" => "unverified", "reason" => "no certificate", "issues" => ["no certificate"] } unless certificate.is_a?(Hash)

        issues = []
        issues << "certificate is not kernel_checked" unless certificate["kernel_checked"] == true
        issues << "certificate does not use standard axioms only" unless certificate["standard_axioms_only"] == true
        issues << "certificate has no theorem name" if certificate["theorem"].to_s.strip.empty?
        axioms = Array(certificate["axioms"])
        if axioms.empty?
          issues << "certificate does not list its axioms"
        elsif !(axioms - STANDARD_AXIOMS).empty?
          issues << "certificate uses non-standard axioms: #{(axioms - STANDARD_AXIOMS).join(', ')}"
        end
        expected_model_digest = model["sha256"] || model["source_sha256"]
        model_digest = certificate["model_sha256"].to_s
        if !model_digest.match?(/\A[0-9a-f]{64}\z/)
          issues << "certificate model digest is missing"
        elsif model_digest != expected_model_digest
          issues << "certificate model digest does not match"
        end
        expected_property = property_sha256(property)
        property_digest = certificate["property_sha256"].to_s
        if !property_digest.match?(/\A[0-9a-f]{64}\z/)
          issues << "certificate property digest is missing"
        elsif property_digest != expected_property
          issues << "certificate property digest does not match"
        end
        if certificate["property"] && ![property["expression"], property["id"]].include?(certificate["property"])
          issues << "certificate property does not match"
        end

        binding_digest = certificate["binding_sha256"].to_s
        binding_checked = false
        if binding_digest.empty?
          issues << "certificate has no binding digest" if require_binding
        elsif !binding_digest.match?(/\A[0-9a-f]{64}\z/)
          issues << "certificate binding digest is malformed"
        elsif binding_digest != certificate_binding_sha256(certificate)
          issues << "certificate binding digest does not match (certificate was modified)"
        else
          binding_checked = true
        end

        execution_bound = false
        if execution.is_a?(Hash) && !execution.empty?
          execution_bound = true
          if require_binding
            issues << "execution did not finish successfully" unless execution["exit_status"] == 0 &&
              execution["timed_out"] == false && !execution["signal"]
            issues << "execution output is missing" unless execution["output"].is_a?(String)
            if execution.dig("artifact", "sha256") != execution["output_sha256"]
              issues << "execution artifact differs from captured output"
            end
          end
          artifact = certificate["artifact"]
          unless artifact.is_a?(Hash) && artifact["sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
            issues << "certificate artifact digest is missing"
          end
          if require_binding && !certificate["command"].is_a?(Array)
            issues << "certificate command is missing"
          end
          if require_binding && certificate["tool_version"].to_s.strip.empty?
            issues << "certificate tool version is missing"
          end
          unless execution.dig("artifact", "sha256").to_s.match?(/\A[0-9a-f]{64}\z/)
            issues << "execution artifact digest is missing"
          end
          if artifact.is_a?(Hash) && execution["artifact"].is_a?(Hash) && artifact["sha256"] != execution.dig("artifact", "sha256")
            issues << "certificate artifact digest does not match the execution artifact"
          end
          if certificate["output_sha256"].to_s != execution["output_sha256"].to_s
            issues << "certificate output digest does not match the execution output"
          end
          if certificate["command"] && Array(certificate["command"]) != Array(execution["command"])
            issues << "certificate command does not match the execution command"
          end
          if certificate["tool_version"] && execution["tool_version"] &&
             certificate["tool_version"] != execution["tool_version"]
            issues << "certificate tool version does not match the execution tool version"
          end
          if execution["output"].is_a?(String)
            text = execution["output"]
            if require_binding && classify(execution["exit_status"], text) != "invariant_found"
              issues << "execution output does not establish an inductive invariant"
            end
            unless Digest::SHA256.hexdigest(text) == execution["output_sha256"].to_s
              issues << "execution output digest does not match the captured output"
            end
            certified = text[/Certified:\s*theorem\s+([^\s,]+)/, 1]
            if certified.nil?
              issues << "execution output has no certified theorem"
            elsif certificate["theorem"] != certified
              issues << "certificate theorem does not match the execution output"
            end
            unless text.match?(/kernel-checked, standard axioms only/)
              issues << "execution output does not claim a kernel-checked standard-axioms proof"
            end
            reported = text.scan(/Certified:\s*theorem\s+([^\s,]+),\s*on the axioms ([^;]+);\s*kernel-checked, standard axioms only/)
            unless reported.size == 1 && reported.first.first == certificate["theorem"] &&
                   reported.first.last.split(",").map(&:strip).sort == axioms.map(&:to_s).sort
              issues << "execution theorem or axiom list differs from the certificate"
            end
          end
        elsif require_binding
          issues << "certificate has no execution evidence"
        end

        {
          "status" => issues.empty? ? "valid" : "invalid",
          "kernel_checked" => certificate["kernel_checked"] == true,
          "standard_axioms_only" => certificate["standard_axioms_only"] == true,
          "axioms" => axioms,
          "bound_model" => model_digest == expected_model_digest,
          "bound_property" => property_digest == expected_property,
          "bound_property_sha256" => expected_property,
          "binding_checked" => binding_checked,
          "execution_bound" => execution_bound,
          "theorem" => certificate["theorem"],
          "issues" => issues
        }
      end

      def self.obligation_status(obligations)
        return { "status" => "missing", "reason" => "no obligation results" } unless obligations.is_a?(Array) && !obligations.empty?

        by_name = obligations.to_h { [_1.fetch("name"), _1] }
        issues = OBLIGATIONS.reject do |name|
          entry = by_name[name]
          obligations.count { |item| item["name"] == name } == 1 && entry["status"] == "passed" &&
            !entry["basis"].to_s.strip.empty? &&
            entry["output_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
        end
        {
          "status" => issues.empty? ? "passed" : "failed",
          "missing_or_failed" => issues,
          "evidence_required" => "each obligation needs basis and output_sha256 from a real check",
          "results" => obligations
        }
      end

      def self.unproved_status(classification, certificate, obligations, preservation)
        return "proved" if classification == "invariant_found" && certificate["status"] == "valid" && obligations["status"] == "passed" &&
                           %w[preserved not_checked].include?(preservation["status"])
        return "not_preserved" if preservation["status"] == "not_preserved"
        return "unknown" if preservation["status"] == "unknown"
        return "unsupported" if %w[unsupported unverified structural_only].include?(preservation["status"])
        return "unverified" if classification == "invariant_found"
        return "unsupported" if %w[unsupported error no_universal_invariant].include?(classification)
        return "unknown" if classification == "unknown"
        return "cti" if classification == "cti"
        return "reachable_violation" if classification == "reachable_violation"

        "unverified"
      end

      def self.unproved_reason(classification, certificate, obligations, preservation)
        return "certificate is not valid: #{Array(certificate['issues']).join('; ')}" if classification == "invariant_found" && certificate["status"] != "valid"
        return "obligations failed: #{obligations['missing_or_failed'].join(', ')}" if classification == "invariant_found" && obligations["status"] != "passed"
        if preservation["status"] == "not_preserved"
          return "reduced model preservation failed: #{Array(preservation['issues']).join('; ')}"
        end
        return "reduced model preservation is unknown: #{Array(preservation['issues']).join('; ')}" if preservation["status"] == "unknown"
        if preservation["status"] == "structural_only"
          return "reduced model preservation is structural_only; no initial/simulation/implication check was run"
        end
        return "reduced model preservation is not supported: #{Array(preservation['issues']).join('; ')}" if preservation["status"] == "unsupported"
        return "reduced model proof is not verified: #{Array(preservation['issues']).join('; ')}" if preservation["status"] == "unverified"
        return "execution command/artifact evidence is incomplete" if classification == "invariant_found"
        return "UPDR returned a counterexample to induction" if classification == "cti"
        return "UPDR found a reachable violation" if classification == "reachable_violation"

        "UPDR did not produce a proved invariant (#{classification})"
      end

      # #31 Executes real Veil commands and keeps the command, exit status,
      # output digest, and log for every run. The separate obligation check
      # appends a candidate invariant definition to a copy of the model and
      # runs Veil's three-step inductive-invariant check.
      class VeilCliRunner
        attr_reader :local_model_path, :artifact_dir

        def initialize(command:, local_model_path:, root: Dir.pwd, artifact_dir: nil, path_mapper: nil,
                       timeout_seconds: 180)
          @command = Array(command).map(&:to_s)
          raise ArgumentError, "veil command must be a nonempty argv array" if @command.empty?

          @root = File.expand_path(root)
          @local_model_path = File.expand_path(local_model_path, @root)
          @artifact_dir = File.expand_path(artifact_dir || Dir.mktmpdir("veil-updr-", @root), @root)
          FileUtils.mkdir_p(@artifact_dir)
          @path_mapper = path_mapper || ->(path) { path }
          @timeout_seconds = timeout_seconds
          @tool_version = nil
        end

        def call(model:, property:, candidate: nil, certificate: nil)
          return check_obligations(model:, property:, candidate:, certificate:) if candidate

          run_synthesis(model:, property:)
        end

        def verified_source(model, property)
          require_relative "spec_views" unless defined?(RailsFormal::SpecViews::QuintModel)
          bytes = File.binread(@local_model_path)
          expected = model["sha256"] || model["source_sha256"]
          raise ArgumentError, "Veil model digest mismatch" unless Digest::SHA256.hexdigest(bytes) == expected

          source = bytes.force_encoding(Encoding::UTF_8)
          parsed = RailsFormal::SpecViews::QuintModel.parse(source, path: @local_model_path)
          name = property["name"] || property["id"]
          definitions = parsed.fetch("invariants", []).select { |item| item["id"] == name }
          unless parsed["parse_status"] == "parsed" && definitions.one? &&
                 definitions.first.fetch("expression").strip == property.fetch("expression").strip
            raise ArgumentError, "Veil invariant does not match the approved expression"
          end
          source
        end

        def run_synthesis(model:, property:)
          verified_source(model, property)
          property_name = property["name"] || property["id"] || property["expression"]
          argv = [*@command, "verify", command_model_path, "--backend=veil", "--verbosity=3",
                  "--invariant=#{property_name}", "--synthesize-invariant=#{property_name}"]
          execution = execute(argv, label: "synthesis")
          verified_source(model, property)
          parsed = UpdrSynthesis.parse_veil_output(
            execution.fetch("exit_status"), execution.fetch("output"), model: model, property: property,
            tool_version: tool_version, command: argv, artifact: execution.fetch("artifact")
          )
          parsed["classification"] = "unknown" if execution.fetch("timed_out")
          parsed.merge("command" => argv, "execution" => execution,
                       "tool_version" => tool_version, "artifact" => execution.fetch("artifact"))
        end

        # The candidate is the strengthening clause printed by Veil. Conjoining
        # it with the target property makes the third (implication) obligation
        # meaningful while still checking that the strengthening itself is
        # initial and inductive.
        def check_obligations(model:, property:, candidate:, certificate: nil)
          raise ArgumentError, "candidate invariant is required" if candidate.to_s.strip.empty?

          property_expression = UpdrSynthesis.quint_expression(property.fetch("expression"))
          candidate_expression = UpdrSynthesis.quint_expression(candidate)
          definition = "invariant __updr_obligation_candidate = (#{property_expression}) and (#{candidate_expression})"
          source = verified_source(model, property)
          digest = Digest::SHA256.hexdigest("#{source}\n#{definition}")[0, 16]
          temp_model = File.join(@artifact_dir, "obligation_model_#{digest}.qnt")
          closing = source.rindex("}")
          raise ArgumentError, "model has no closing module brace" if closing.nil?

          injected = source[0...closing] + "\n  #{definition}\n" + source[closing..]
          File.binwrite(temp_model, injected)
          property_name = property["name"] || property["id"] || property_expression
          argv = [*@command, "verify", @path_mapper.call(temp_model), "--backend=veil", "--verbosity=3",
                  "--invariant=#{property_name}", "--inductive-invariant=__updr_obligation_candidate"]
          execution = execute(argv, label: "obligations")
          raise ArgumentError, "Veil obligation model changed during verification" unless File.binread(temp_model) == injected.b
          parsed = UpdrSynthesis.parse_obligation_output(
            execution.fetch("exit_status"), execution.fetch("output"), command: argv,
            artifact: execution.fetch("artifact"), tool_version: tool_version
          )
          parsed.merge("execution" => execution,
                       "obligation_model" => temp_model, "tool_version" => tool_version)
        end

        def tool_version
          @tool_version ||= begin
            stdout, _stderr, status = Open3.capture3(*@command, "--version", chdir: @root)
            status.success? ? stdout.to_s.dup.force_encoding(Encoding::UTF_8).scrub.strip.lines.first.to_s.strip : "unknown"
          rescue SystemCallError
            "unknown"
          end
        end

        private

        def command_model_path
          @path_mapper.call(@local_model_path)
        end

        def execute(argv, label:)
          started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
          stdout = ""
          stderr = ""
          status = nil
          timed_out = false
          begin
            Timeout.timeout(@timeout_seconds) do
              stdout, stderr, status = Open3.capture3(*argv, chdir: @root)
            end
          rescue Timeout::Error
            timed_out = true
          end
          duration = Process.clock_gettime(Process::CLOCK_MONOTONIC) - started
          stdout = stdout.to_s.dup.force_encoding(Encoding::UTF_8).scrub
          stderr = stderr.to_s.dup.force_encoding(Encoding::UTF_8).scrub
          output = "#{stdout}#{stderr}"
          file = File.join(@artifact_dir, "#{label}_#{Time.now.utc.strftime('%Y%m%dT%H%M%S%L')}_#{Digest::SHA256.hexdigest(output)[0, 12]}.log")
          File.binwrite(file, output)
          artifact = { "path" => relative_path(file), "sha256" => Digest::SHA256.file(file).hexdigest }
          {
            "adapter" => "quint_veil",
            "command" => argv,
            "cwd" => @root,
            "exit_status" => status&.exitstatus,
            "signal" => status&.termsig,
            "timed_out" => timed_out,
            "duration_seconds" => duration.round(3),
            "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
            "stderr_sha256" => Digest::SHA256.hexdigest(stderr),
            "output_sha256" => Digest::SHA256.hexdigest(output),
            "artifact" => artifact,
            "tool_version" => tool_version,
            "output" => output
          }
        end

        def relative_path(path)
          expanded = File.expand_path(path)
          expanded.start_with?("#{@root}/") ? expanded.sub("#{@root}/", "") : expanded
        end
      end

      # #31 Canonical transition-system IR for model reductions. The IR is built
      # from the same bounded Quint declaration parser used by the spec views, so
      # the abstraction map, initial states, transition relation, and property
      # are all checked over the same representation instead of over ad-hoc
      # model metadata.
      class CanonicalTransitionSystem
        BOOL_DOMAIN = [false, true].freeze

        def self.from_quint(source, path: nil, domains: {})
          require_relative "spec_views" unless defined?(RailsFormal::SpecViews::QuintModel)

          parsed = RailsFormal::SpecViews::QuintModel.parse(source, path: path)
          unless parsed.fetch("parse_status") == "parsed"
            raise InvalidDomain, "Quint model parse failed: #{Array(parsed['errors']).join('; ')}"
          end

          build(variables: parsed.fetch("variables"), actions: parsed.fetch("actions"),
                properties: parsed.fetch("invariants"), init_action: "init", path:,
                module_name: parsed["module"], source_sha256: parsed.fetch("sha256"), domains:)
        end

        def self.build(variables:, actions:, properties:, init_action: "init", path: nil, module_name: nil,
                       source_sha256: nil, domains: {}, init: nil)
          normalized_variables = Array(variables).map do |variable|
            variable = variable.transform_keys(&:to_s)
            name = variable.fetch("name").to_s
            type = variable["type"].to_s
            declared = variable["domain"] || domains[name] || domains[name.to_sym]
            domain = declared || infer_domain(type)
            {
              "name" => name,
              "type" => type,
              "domain" => domain,
              "domain_status" => domain.nil? ? "unbounded_or_unsupported" : "finite",
              "domain_source" => declared ? "declared" : (domain ? "inferred_bool" : "none")
            }
          end
          normalized_actions = Array(actions).map do |action|
            action = action.transform_keys(&:to_s)
            branches = if action["branches"]
              Array(action["branches"])
            elsif action.key?("guard") || action.key?("updates")
              [{ "guard" => action["guard"] || "true", "updates" => action["updates"] || {} }]
            else
              []
            end
            {
              "id" => action.fetch("id").to_s,
              "composition" => Array(action["composition"]).map(&:to_s),
              "branches" => branches.map do |branch|
                branch = branch.transform_keys(&:to_s)
                {
                  "guard" => (branch["guard"] || "true").to_s,
                  "updates" => (branch["updates"] || {}).transform_keys(&:to_s).transform_values(&:to_s)
                }
              end
            }
          end
          normalized_properties = Array(properties).map do |entry|
            entry = entry.transform_keys(&:to_s)
            id = (entry["id"] || entry["name"]).to_s
            expression = entry.fetch("expression").to_s
            { "id" => id, "expression" => expression,
              "sha256" => UpdrSynthesis.property_sha256({ "id" => id, "expression" => expression }) }
          end
          init_definition = if init.is_a?(Hash)
            init.transform_keys(&:to_s)
          else
            found = normalized_actions.find { _1.fetch("id") == init_action.to_s }
            found && { "action" => found.fetch("id"), "branches" => found.fetch("branches") }
          end
          source_digest = source_sha256 || Digest::SHA256.hexdigest(
            UpdrSynthesis.canonical_json(
              "variables" => normalized_variables, "actions" => normalized_actions,
              "init" => init_definition, "properties" => normalized_properties,
              "module" => module_name
            )
          )
          payload = {
            "schema_version" => 1,
            "kind" => "rails_formal_canonical_transition_system",
            "module" => module_name,
            "path" => path,
            "source_sha256" => source_digest,
            "source_digest_origin" => source_sha256 ? "source_text" : "canonical_ir",
            "variables" => normalized_variables,
            "actions" => normalized_actions,
            "init" => init_definition,
            "properties" => normalized_properties
          }
          payload.merge("digest" => Digest::SHA256.hexdigest(UpdrSynthesis.canonical_json(payload)))
        end

        def self.infer_domain(type)
          BOOL_DOMAIN if type.to_s.strip == "bool"
        end
      end

      # #31 Independent finite-state preservation checker. It consumes the
      # canonical IR (not the synthesis result) and checks:
      #   * initial correspondence: alpha maps every full initial state to a
      #     reduced initial state;
      #   * simulation: every reachable full transition is matched by a reduced
      #     transition, or by an explicitly allowed stutter;
      #   * property implication: the reduced property at alpha(s) implies the
      #     full property at s for every reachable full state.
      # `preserved` is returned only for a completed finite-domain check.
      # Structural mappings and reduced-side certificates are structural_only.
      class PreservationChecker
        MAX_STATES = 4096
        class UnsupportedExpression < StandardError; end

        def self.check(full:, reduced:, abstraction:, property:, reduced_proof: nil,
                       require_reduced_proof: false, full_model: nil, reduced_model: nil,
                       max_states: MAX_STATES)
          full = CanonicalTransitionSystem.build(**full.transform_keys(&:to_sym)) unless canonical?(full)
          reduced = CanonicalTransitionSystem.build(**reduced.transform_keys(&:to_sym)) unless canonical?(reduced)
          property = property.transform_keys(&:to_s)
          alpha = normalize_abstraction(abstraction, full:)
          issues = []
          structural = structural_issues(full:, reduced:, alpha:, property:, full_model:, reduced_model:)
          issues.concat(structural)

          full_space = state_space(full, max_states:)
          reduced_space = state_space(reduced, max_states:)
          if full_space.fetch("status") != "enumerated" || reduced_space.fetch("status") != "enumerated"
            reason = [full_space["reason"], reduced_space["reason"]].compact.join("; ")
            status = [full_space["status"], reduced_space["status"]].include?("unknown") ? "unknown" : "unsupported"
            return report(status:, issues: [reason], property:, alpha:, full:, reduced:,
                          full_space:, reduced_space:, scope_complete: false,
                          failure_kind: status == "unknown" ? "scope_limit" : "unsupported_syntax")
          end

          begin
            alpha_states = alpha_states_for(full_space.fetch("states"), alpha, reduced)
            full_init = init_states(full, full_space.fetch("states"))
            reduced_init = init_states(reduced, reduced_space.fetch("states"))
            full_transitions = transitions(full, full_space.fetch("states"))
            reduced_transitions = transitions(reduced, reduced_space.fetch("states"))
            initial = check_initial(full_init, reduced_init, alpha_states, alpha)
            simulation = check_simulation(full_init, full_transitions, reduced_init, reduced_transitions,
                                          alpha_states, alpha, reduced:)
            implication = check_implication(full_init, full_transitions, alpha_states, alpha, property, full, reduced)
          rescue UnsupportedExpression => error
            return report(status: "unsupported", issues: [error.message], property:, alpha:, full:, reduced:,
                          full_space:, reduced_space:, scope_complete: false,
                          failure_kind: "unsupported_syntax")
          end

          issues.concat(initial.fetch("failures"))
          issues.concat(simulation.fetch("failures"))
          issues.concat(implication.fetch("failures"))

          semantic_failed = [initial, simulation, implication].any? { _1.fetch("status") != "passed" }
          scope_complete = full_space.fetch("complete") && reduced_space.fetch("complete")
          status = if !structural.empty? || issues.any? { _1.match?(/canonical IR|mapping|does not exist|unsupported/i) }
            "unsupported"
          elsif semantic_failed
            "not_preserved"
          elsif !scope_complete
            "unknown"
          else
            "preserved"
          end
          failure_kind = if status == "not_preserved"
            if initial.fetch("status") != "passed"
              "initial_state_mismatch"
            elsif simulation.fetch("status") != "passed"
              "simulation_failure"
            else
              "property_implication_failure"
            end
          elsif status == "unknown"
            "scope_limit"
          elsif status == "unsupported"
            "structural_or_syntax"
          end
          proof = reduced_proof_evidence(reduced_proof, reduced, property:, require: require_reduced_proof)
          if require_reduced_proof && proof.fetch("status") != "valid" && status == "preserved"
            status = "unverified"
            failure_kind = "reduced_proof_unverified"
            issues.concat(proof.fetch("issues"))
          end

          report(status:, issues: issues.uniq, property:, alpha:, full:, reduced:, full_space:, reduced_space:,
                 full_init:, reduced_init:, full_transitions:, reduced_transitions:,
                 initial:, simulation:, implication:, scope_complete:, failure_kind:, reduced_proof: proof)
        end

        def self.canonical?(model)
          model.is_a?(Hash) && model["kind"] == "rails_formal_canonical_transition_system"
        end

        def self.normalize_abstraction(abstraction, full:)
          abstraction = (abstraction || {}).transform_keys(&:to_s)
          state_variables = Array(abstraction["state_variables"]).filter_map do |entry|
            pair = case entry
                   when Hash then [entry["full"] || entry["from"], entry["reduced"] || entry["to"]]
                   when Array then entry
                   else [entry, entry]
                   end
            pair.map { |item| item&.to_s } if pair.compact.length == 2
          end
          action_map = Array(abstraction["actions"]).filter_map do |entry|
            pair = case entry
                   when Hash then [entry["full"] || entry["from"], entry["reduced"] || entry["to"]]
                   when Array then entry
                   else [entry, entry]
                   end
            pair.map { |item| item&.to_s } if pair.compact.length == 2
          end
          property_map = Array(abstraction["properties"]).filter_map do |entry|
            pair = case entry
                   when Hash then [entry["full"] || entry["from"], entry["reduced"] || entry["to"] || entry["full"]]
                   when Array then entry
                   else [entry, entry]
                   end
            pair.map { |item| item&.to_s } if pair.compact.length == 2
          end
          {
            "state_variables" => state_variables,
            "erased" => Array(abstraction["erased"]).map(&:to_s),
            "erased_justification" => Array(abstraction["erased_justification"]).map(&:to_s),
            "actions" => action_map,
            "erased_actions" => Array(abstraction["erased_actions"]).map(&:to_s),
            "erased_actions_justification" => Array(abstraction["erased_actions_justification"]).map(&:to_s),
            "allowed_stutters" => Array(abstraction["allowed_stutters"]).map(&:to_s),
            "constants" => (abstraction["constants"] || {}).transform_keys(&:to_s),
            "properties" => property_map,
            "digest" => Digest::SHA256.hexdigest(UpdrSynthesis.canonical_json(abstraction))
          }
        end

        def self.structural_issues(full:, reduced:, alpha:, property:, full_model:, reduced_model:)
          issues = []
          full_vars = full.fetch("variables").map { _1.fetch("name") }
          reduced_vars = reduced.fetch("variables").map { _1.fetch("name") }
          full_actions = full.fetch("actions").reject { _1.fetch("composition").any? }.map { _1.fetch("id") } - ["init"]
          mapped = alpha.fetch("state_variables").to_h
          unmapped = full_vars - mapped.keys - alpha.fetch("erased")
          issues << "unmapped full state variables: #{unmapped.join(', ')}" unless unmapped.empty?
          mapped.each do |full_name, reduced_name|
            issues << "state variable #{full_name} is mapped to missing #{reduced_name}" unless reduced_vars.include?(reduced_name)
          end
          alpha.fetch("erased").each do |name|
            issues << "erased state variable #{name} is not in the full model" unless full_vars.include?(name)
          end
          if alpha.fetch("erased").length != alpha.fetch("erased_justification").length
            issues << "erased state variables need a justification"
          end
          uncovered_reduced = reduced_vars - mapped.values - alpha.fetch("constants").keys
          issues << "abstraction does not assign reduced state variables: #{uncovered_reduced.join(', ')}" unless uncovered_reduced.empty?
          action_map = alpha.fetch("actions").to_h
          unmapped_actions = full_actions - action_map.keys - alpha.fetch("erased_actions") - ["init"]
          issues << "unmapped full actions: #{unmapped_actions.join(', ')}" unless unmapped_actions.empty?
          action_map.each do |full_action, reduced_action|
            next if reduced_action == "stutter" || expand_action_names(reduced, reduced_action).any?

            issues << "action #{full_action} is mapped to missing #{reduced_action}"
          end
          alpha.fetch("erased_actions").each do |name|
            issues << "erased action #{name} is not in the full model" unless full_actions.include?(name)
          end
          if alpha.fetch("erased_actions").length != alpha.fetch("erased_actions_justification").length
            issues << "erased actions need a justification"
          end
          target = property.fetch("id")
          reduced_property = reduced_property_for(alpha, target, reduced)
          issues << "target property #{target.inspect} is not declared in the mapping" if reduced_property.nil?
          if reduced_property
            full_property = full.fetch("properties").find { _1.fetch("id") == target }
            issues << "target property #{target.inspect} is not declared in the full model" if full_property.nil?
            if full_property && full_property.fetch("sha256") != UpdrSynthesis.property_sha256(property)
              issues << "property expression does not match the canonical IR"
            end
          end
          if full_model && full_model["sha256"] && full.fetch("source_sha256") != full_model["sha256"]
            issues << "canonical IR source digest does not match the full model sha256"
          end
          if reduced_model && reduced_model["sha256"] && reduced.fetch("source_sha256") != reduced_model["sha256"]
            issues << "canonical IR source digest does not match the reduced model sha256"
          end
          issues
        end

        def self.reduced_property_for(alpha, target, reduced)
          pair = alpha.fetch("properties").find { |full, _reduced| full == target }
          return nil unless pair

          reduced_name = pair.last
          reduced.fetch("properties").find { _1.fetch("id") == reduced_name }
        end

        def self.state_space(ir, max_states:)
          unbounded = ir.fetch("variables").reject { _1["domain"].is_a?(Array) && !_1["domain"].empty? }
          unless unbounded.empty?
            return { "status" => "unsupported", "reason" => "unbounded or unsupported domains: #{unbounded.map { _1['name'] }.join(', ')}" }
          end
          size = ir.fetch("variables").inject(1) { |product, variable| product * variable.fetch("domain").length }
          if size > max_states
            return { "status" => "unknown", "reason" => "state space #{size} exceeds the limit #{max_states}" }
          end
          states = ir.fetch("variables").inject([{}]) do |rows, variable|
            rows.flat_map do |row|
              variable.fetch("domain").map { |value| row.merge(variable.fetch("name") => value) }
            end
          end
          { "status" => "enumerated", "states" => states, "size" => size, "complete" => true,
            "limit" => max_states }
        end

        def self.alpha_states_for(states, alpha, reduced)
          mapped = alpha.fetch("state_variables").to_h
          constants = alpha.fetch("constants")
          reduced_vars = reduced.fetch("variables").map { _1.fetch("name") }
          states.to_h do |state|
            abstract = reduced_vars.to_h do |reduced_name|
              if constants.key?(reduced_name)
                [reduced_name, constants.fetch(reduced_name)]
              else
                full_name = mapped.key(reduced_name)
                raise UnsupportedExpression, "abstraction does not assign reduced variable #{reduced_name}" unless full_name

                [reduced_name, state.fetch(full_name)]
              end
            end
            [state_key(state), abstract]
          end
        end

        def self.init_states(ir, states)
          definition = ir["init"]
          raise UnsupportedExpression, "canonical IR has no init definition" if definition.nil?

          branches = Array(definition["branches"])
          raise UnsupportedExpression, "canonical IR init has no branches" if branches.empty?

          states.filter_map do |state|
            branch = branches.find { |candidate| evaluate(candidate.fetch("guard"), state) }
            next nil unless branch

            apply_updates(ir, state, branch.fetch("updates"))
          end.uniq { state_key(_1) }
        end

        def self.transitions(ir, states)
          leaves = transition_leaves(ir)
          transitions = []
          states.each do |state|
            leaves.each do |action|
              Array(action["branches"]).each_with_index do |branch, index|
                next unless evaluate(branch.fetch("guard"), state)

                after = apply_updates(ir, state, branch.fetch("updates"))
                transitions << { "action" => action.fetch("id"), "from" => state, "to" => after,
                                 "from_key" => state_key(state), "to_key" => state_key(after),
                                 "branch" => index }
              end
            end
          end
          transitions
        end

        def self.transition_leaves(ir)
          init_id = ir.dig("init", "action") || "init"
          step = ir.fetch("actions").find { _1.fetch("id") == "step" }
          roots = if step && step.fetch("composition").any?
            step.fetch("composition")
          else
            ir.fetch("actions").map { _1.fetch("id") } - [init_id]
          end
          roots.flat_map { |name| expand_actions(ir, name) }.uniq { _1.fetch("id") }
        end

        def self.expand_action_names(ir, name)
          action = ir.fetch("actions").find { _1.fetch("id") == name }
          action ? expand_actions(ir, name).map { _1.fetch("id") } : []
        end

        def self.expand_actions(ir, name, seen = [])
          raise UnsupportedExpression, "cyclic action composition at #{name}" if seen.include?(name)

          action = ir.fetch("actions").find { _1.fetch("id") == name }
          raise UnsupportedExpression, "action #{name} is not in the canonical IR" unless action
          return [action] if action.fetch("composition").empty?

          action.fetch("composition").flat_map { |child| expand_actions(ir, child, seen + [name]) }
        end

        def self.check_initial(full_init, reduced_init, alpha_states, alpha)
          failures = []
          full_init.each do |state|
            abstract = alpha_states.fetch(state_key(state))
            unless reduced_init.any? { state_key(_1) == state_key(abstract) }
              failures << "initial state mismatch: alpha(#{state_key(state)}) = #{state_key(abstract)} is not a reduced initial state"
            end
          end
          failures << "full model has no initial states" if full_init.empty?
          failures << "reduced model has no initial states" if reduced_init.empty?
          { "name" => "initial_correspondence", "status" => failures.empty? ? "passed" : "failed",
            "checked" => full_init.length, "failures" => failures,
            "full_initial_states" => full_init.length, "reduced_initial_states" => reduced_init.length }
        end

        def self.check_simulation(full_init, full_transitions, reduced_init, reduced_transitions, alpha_states, alpha, reduced:)
          failures = []
          reachable = reachable_states(full_init, full_transitions)
          reduced_index = Hash.new { |hash, key| hash[key] = [] }
          reduced_transitions.each do |transition|
            reduced_index[[transition.fetch("from_key"), transition.fetch("action")]] << transition
          end
          action_map = alpha.fetch("actions").to_h
          stutters = alpha.fetch("erased_actions") + alpha.fetch("allowed_stutters")
          checked = 0
          full_transitions.each do |transition|
            next unless reachable.include?(transition.fetch("from_key"))

            checked += 1
            from_alpha = alpha_states.fetch(transition.fetch("from_key"))
            to_alpha = alpha_states.fetch(transition.fetch("to_key"))
            action = transition.fetch("action")
            target = action_map[action]
            if stutters.include?(action) || target == "stutter"
              next if state_key(from_alpha) == state_key(to_alpha)

              failures << "erased/stutter action #{action} changes the abstract state from #{state_key(from_alpha)} to #{state_key(to_alpha)}"
              next
            end
            if target.nil?
              failures << "unmapped full action #{action}"
              next
            end
            targets = expand_action_names(reduced, target)
            candidates = targets.flat_map { |name| reduced_index[[state_key(from_alpha), name]] }
            next if candidates.any? { _1.fetch("to_key") == state_key(to_alpha) }

            failures << "simulation failure: #{action} #{state_key(transition.fetch('from'))} -> #{state_key(transition.fetch('to'))} " \
                        "is not matched by #{target} from alpha state #{state_key(from_alpha)} to #{state_key(to_alpha)}"
          end
          { "name" => "simulation", "status" => failures.empty? ? "passed" : "failed",
            "checked_transitions" => checked, "reachable_full_states" => reachable.length,
            "failures" => failures.first(20) }
        end

        def self.check_implication(full_init, full_transitions, alpha_states, alpha, property, full, reduced)
          failures = []
          reachable = reachable_states(full_init, full_transitions)
          target = property.fetch("id")
          reduced_property = reduced_property_for(alpha, target, reduced)
          full_property = full.fetch("properties").find { _1.fetch("id") == target }
          unless reduced_property && full_property
            return { "name" => "property_implication", "status" => "failed",
                     "failures" => ["target property #{target.inspect} is missing from the full or reduced model"] }
          end

          states = (full_init.map { [_1, alpha_states.fetch(state_key(_1))] } +
                    full_transitions.select { reachable.include?(_1.fetch("from_key")) }
                                    .map { [_1.fetch("from"), alpha_states.fetch(_1.fetch("from_key"))] }).uniq { state_key(_1.first) }
          states.each do |state, abstract|
            reduced_holds = evaluate(reduced_property.fetch("expression"), abstract)
            full_holds = evaluate(full_property.fetch("expression"), state)
            unless reduced_holds
              failures << "reduced property is false on abstract reachable state #{state_key(abstract)}"
              next
            end
            next if full_holds

            failures << "property implication failure: reduced property holds at #{state_key(abstract)} " \
                        "but the full property is false at #{state_key(state)}"
          end
          { "name" => "property_implication", "status" => failures.empty? ? "passed" : "failed",
            "checked_states" => states.length, "failures" => failures.first(20) }
        end

        def self.reachable_states(init, transitions)
          seen = init.map { state_key(_1) }.to_set
          queue = init.map { state_key(_1) }
          adjacency = transitions.group_by { _1.fetch("from_key") }
          until queue.empty?
            key = queue.shift
            Array(adjacency[key]).each do |transition|
              next_key = transition.fetch("to_key")
              next if seen.include?(next_key)

              seen << next_key
              queue << next_key
            end
          end
          seen
        end

        def self.apply_updates(ir, state, updates)
          result = state.dup
          updates.each do |name, expression|
            result[name] = evaluate(expression, state)
          end
          ir.fetch("variables").each do |variable|
            domain = variable["domain"]
            next unless domain.is_a?(Array)
            next if domain.include?(result.fetch(variable.fetch("name")))

            raise UnsupportedExpression,
                  "update moves #{variable.fetch('name')} outside its declared domain: #{result.fetch(variable.fetch('name')).inspect}"
          end
          result
        end

        def self.evaluate(expression, state)
          PE.evaluate(PE.parse(UpdrSynthesis.quint_expression(expression)), state)
        rescue PE::UnsupportedSyntax, PE::EvaluationError => error
          raise UnsupportedExpression, "#{error.class}: #{error.message} in #{expression.inspect}"
        end

        def self.state_key(state)
          state.each_with_object({}) { |(key, value), result| result[key.to_s] = value }
        end

        def self.reduced_proof_evidence(result, reduced, property:, require:)
          return { "status" => require ? "missing" : "not_required",
                   "issues" => require ? ["reduced model proof was not checked"] : [] } unless result

          classification = result["classification"] || UpdrSynthesis.classify(result["exit_status"], result["output"])
          certificate = UpdrSynthesis.certificate_status(
            result["certificate"], model: reduced, property:,
            execution: result["execution"], require_binding: true
          )
          issues = []
          issues << "reduced model did not prove the property (#{classification})" unless classification == "invariant_found"
          issues.concat(Array(certificate["issues"]).map { |issue| "reduced certificate: #{issue}" }) unless certificate["status"] == "valid"
          { "status" => issues.empty? ? "valid" : "invalid", "classification" => classification,
            "certificate" => certificate, "issues" => issues }
        end

        def self.report(status:, issues:, property:, alpha:, full:, reduced:, full_space: {}, reduced_space: {},
                        full_init: [], reduced_init: [], full_transitions: [], reduced_transitions: [],
                        initial: nil, simulation: nil, implication: nil, scope_complete: false,
                        failure_kind: nil, reduced_proof: nil)
          obligations = {
            "initial_correspondence" => initial || { "name" => "initial_correspondence", "status" => "not_checked" },
            "simulation" => simulation || { "name" => "simulation", "status" => "not_checked" },
            "property_implication" => implication || { "name" => "property_implication", "status" => "not_checked" }
          }
          {
            "schema_version" => 1,
            "kind" => "rails_formal_model_preservation_check",
            "status" => status,
            "guarantee" => status == "preserved" ? "safety_preservation_for_declared_finite_domains" : "none",
            "failure_kind" => failure_kind,
            "issues" => issues,
            "alpha" => alpha,
            "properties" => begin
              reduced_id = alpha.fetch("properties").find { |full_id, _| full_id == property["id"] }&.last
              reduced_entry = reduced.fetch("properties").find { _1.fetch("id") == reduced_id }
              {
                "full" => property,
                "full_sha256" => property && UpdrSynthesis.property_sha256(property),
                "reduced" => reduced_entry,
                "reduced_sha256" => reduced_entry && reduced_entry["sha256"]
              }
            end,
            "proof_binding" => {
              "mapping_sha256" => alpha["digest"],
              "full_model_sha256" => full["source_sha256"],
              "reduced_model_sha256" => reduced["source_sha256"],
              "full_property_sha256" => property && UpdrSynthesis.property_sha256(property),
              "reduced_property_sha256" => begin
                reduced_id = alpha.fetch("properties").find { |full_id, _| full_id == property["id"] }&.last
                reduced.fetch("properties").find { _1.fetch("id") == reduced_id }&.fetch("sha256")
              end,
              "theorem" => reduced_proof && reduced_proof.dig("certificate", "theorem"),
              "certificate_status" => reduced_proof && reduced_proof.dig("certificate", "status"),
              "assumptions" => [
                "alpha is total and functional over the declared full states",
                "every full initial state maps into the reduced initial states",
                "every reachable full transition is simulated by a reduced transition or an allowed stutter",
                "the reduced property at alpha(s) implies the full property at s"
              ]
            },
            "model_binding" => {
              "full" => { "path" => full["path"], "sha256" => full["source_sha256"], "ir_digest" => full["digest"] },
              "reduced" => { "path" => reduced["path"], "sha256" => reduced["source_sha256"], "ir_digest" => reduced["digest"] }
            },
            "obligations" => obligations,
            "state_space" => {
              "full" => full_space.slice("size", "limit", "complete"),
              "reduced" => reduced_space.slice("size", "limit", "complete")
            },
            "transitions" => {
              "full" => full_transitions.length,
              "reduced" => reduced_transitions.length,
              "reachable_full_states" => simulation ? simulation.fetch("reachable_full_states", 0) : 0
            },
            "reduced_proof" => reduced_proof || { "status" => "not_checked" },
            "proof_scope" => {
              "method" => "exhaustive_finite_state",
              "complete" => scope_complete,
              "declared_domains_only" => true,
              "full_states" => full_space["size"],
              "reduced_states" => reduced_space["size"],
              "max_states" => full_space["limit"] || reduced_space["limit"],
              "trust_boundary" => [
                "The declaration parser is bounded and only understands the sample Quint fragment.",
                "Guards and updates are evaluated by RailsFormal::PolicyExpression over declared finite domains.",
                "Quint type checking, imports, instances, temporal operators, and Rails/ActiveRecord semantics are outside this check."
              ],
              "limitations" => [
                "A preserved result is a safety-preservation result for the supplied canonical IR and property, not a general refinement theorem.",
                "The result is complete only when the declared finite state space is fully enumerated and all expressions are supported.",
                "A state/domain limit, unsupported expression, or missing action is reported as unknown/unsupported and is never promoted to preserved."
              ]
            },
            "limitations" => [
              "Oracle/model mismatch is outside this checker; the caller must bind the canonical IR to the measured source hashes.",
              "Reachability is over the canonical transition relation, not Rails request paths or database behavior.",
              "Finite exploration is not a proof of unbounded state-space completeness."
            ]
          }
        end
      end

      # #31 Reduced-model preservation. Structural mapping alone is deliberately
      # classified as structural_only. A completed semantic check over the
      # canonical IR is required before anything is promoted to preserved.
      class ReducedModelPreservation
        def self.audit(full_model:, reduced_model:, mapping:, property: nil, reduced_result: nil,
                       require_proof: false, full_ir: nil, reduced_ir: nil, abstraction: nil)
          mapping = (mapping || {}).transform_keys(&:to_s)
          abstraction ||= mapping["abstraction"] || mapping
          full_ir ||= mapping.dig("canonical_ir", "full") || mapping["full_ir"] || full_model["canonical_ir"]
          reduced_ir ||= mapping.dig("canonical_ir", "reduced") || mapping["reduced_ir"] || reduced_model["canonical_ir"]
          full_vars = Array(full_model["state_variables"])
          reduced_vars = Array(reduced_model["state_variables"])
          full_actions = Array(full_model["actions"])
          reduced_actions = Array(reduced_model["actions"])
          issues = []
          mapped = Array(mapping["state_variables"]).to_h
          unmapped = full_vars - mapped.keys - Array(mapping["erased"])
          issues << "unmapped full state variables: #{unmapped.join(', ')}" unless unmapped.empty?
          mapped.each do |full, reduced|
            issues << "state variable #{full} is mapped to missing #{reduced}" unless reduced_vars.include?(reduced)
          end
          erased = Array(mapping["erased"])
          issues << "erased state variables need a justification" unless Array(mapping["erased_justification"]).length == erased.length
          action_map = Array(mapping["actions"]).to_h
          unmapped_actions = full_actions - action_map.keys - Array(mapping["erased_actions"])
          issues << "unmapped full actions: #{unmapped_actions.join(', ')}" unless unmapped_actions.empty?
          action_map.each do |full, reduced|
            issues << "action #{full} is mapped to missing #{reduced}" unless reduced_actions.include?(reduced)
          end
          properties = Array(mapping["properties"]).map do |entry|
            case entry
            when Hash then entry["full"] || entry["from"] || entry["id"]
            when Array then entry.first
            else entry
            end.to_s
          end
          missing_properties = properties - Array(reduced_model["properties"])
          issues << "target properties are missing from the reduced model: #{missing_properties.join(', ')}" unless missing_properties.empty?
          target = property && (property["id"] || property["expression"])
          if property && !properties.include?(target)
            issues << "target property #{target.inspect} is not declared in the mapping"
          end

          certificate = nil
          if reduced_result && property
            classification = reduced_result["classification"] || UpdrSynthesis.classify(reduced_result["exit_status"], reduced_result["output"])
            certificate = UpdrSynthesis.certificate_status(
              reduced_result["certificate"], model: reduced_model, property:,
              execution: reduced_result["execution"], require_binding: true
            )
            issues << "reduced model did not prove the property (#{classification})" unless classification == "invariant_found"
            issues.concat(Array(certificate["issues"]).map { |issue| "reduced certificate: #{issue}" }) unless certificate["status"] == "valid"
          elsif require_proof
            issues << "reduced model proof was not checked"
          end

          semantic = nil
          if property && full_ir && reduced_ir && abstraction
            semantic = PreservationChecker.check(
              full: full_ir, reduced: reduced_ir, abstraction:, property:, reduced_proof: reduced_result,
              require_reduced_proof: require_proof, full_model:, reduced_model:
            )
            issues.concat(semantic.fetch("issues"))
          end

          status = if semantic && semantic.fetch("status") == "not_preserved"
            "not_preserved"
          elsif semantic && %w[unknown unsupported].include?(semantic.fetch("status"))
            semantic.fetch("status")
          elsif semantic && semantic.fetch("status") == "preserved"
            if require_proof && semantic.fetch("reduced_proof", {}).fetch("status") != "valid"
              "unverified"
            elsif !issues.empty? && !issues.all? { |issue| issue.include?("reduced certificate:") }
              "unsupported"
            else
              "preserved"
            end
          elsif issues.empty?
            "structural_only"
          elsif issues.all? { |issue| issue.include?("reduced model proof was not checked") }
            "structural_only"
          else
            "unsupported"
          end
          {
            "status" => status,
            "failure_kind" => if semantic && semantic["failure_kind"]
              semantic["failure_kind"]
            elsif status == "structural_only"
              "structural_only"
            elsif status == "unverified"
              "reduced_proof_unverified"
            else
              "structural_mismatch"
            end,
            "issues" => issues.uniq,
            "mapped_state_variables" => mapped.length,
            "erased_state_variables" => erased.length,
            "mapped_actions" => action_map.length,
            "properties" => properties,
            "full_property_sha256" => property && UpdrSynthesis.property_sha256(property),
            "reduced_certificate" => certificate,
            "model_binding" => semantic && semantic["model_binding"],
            "proof_binding" => semantic && semantic["proof_binding"],
            "proof_checked" => !semantic.nil?,
            "structural_only" => semantic.nil?,
            "semantic_check" => semantic,
            "proof_scope" => semantic ? semantic["proof_scope"] : {
              "method" => "structural_mapping_only",
              "complete" => false,
              "trust_boundary" => ["Only variable/action names, erased justifications, and a reduced-side proof were checked."]
            },
            "guarantee" => status == "preserved" ? semantic["guarantee"] : "none",
            "note" => "A structural mapping plus a reduced-model certificate is structural_only. " \
                      "Preservation requires the independent initial/simulation/implication obligations over the canonical IR."
          }
        end
      end
    end

    # #29 Descriptive vs normative specification governance.
    class NormativeGovernance
      def initialize(descriptive:, normative:, domains: {}, reviewer_keys: {}, trusted_reviewers: [],
                     revoked_approval_ids: [], now: Time.now.utc)
        @descriptive = descriptive
        @normative = normative
        @domains = domains
        @reviewer_keys = reviewer_keys || {}
        @trusted_reviewers = trusted_reviewers || []
        @revoked_approval_ids = Array(revoked_approval_ids).map(&:to_s)
        @now = now
      end

      def audit
        issues = []
        %w[version source].each do |key|
          issues << "descriptive spec has no #{key}" if @descriptive[key].to_s.strip.empty?
          issues << "normative spec has no #{key}" if @normative[key].to_s.strip.empty?
        end
        issues << "normative spec has no requirement id" if (@normative["id"] || @normative["requirement_id"]).to_s.strip.empty?
        issues.concat(approval_issues)
        issues << "normative spec claims implementation-derived content" if @normative["derived_from_implementation"] == true
        {
          "schema_version" => 1,
          "kind" => "rails_formal_normative_governance",
          "descriptive" => @descriptive,
          "normative" => @normative,
          "same_expression" => @descriptive["expression"] == @normative["expression"],
          "semantic_difference" => semantic_difference,
          "approval" => approval_verification,
          "issues" => issues,
          "status" => issues.empty? ? "approved" : "invalid",
          "limitations" => [
            "An approval record does not prove that the natural-language requirement is complete.",
            "Implementation-derived descriptive specs are observations and cannot be promoted into the normative spec automatically.",
            "A reviewer name without a signed approval from a configured key is not approval."
          ]
        }
      end

      # #29 Descriptive and normative expressions are compared independently of
      # their approval status. String equality is not a semantic answer; a
      # supplied domain is checked exhaustively and Z3 is asked for a symbolic
      # witness over that domain plus integer boundaries.
      def semantic_difference
        descriptive = @descriptive["expression"].to_s
        normative = @normative["expression"].to_s
        return { "status" => "not_compared", "reason" => "both expressions are required" } if descriptive.empty? || normative.empty?
        return { "status" => "domain_not_supplied", "reason" => "supply domains for a semantic comparison" } if @domains.empty?

        report = SemanticDiff.expressions(old_source: descriptive, new_source: normative, domains: @domains, smt: true)
        {
          "status" => report.fetch("status"),
          "method" => report.fetch("method"),
          "witnesses" => report["witnesses"],
          "smt" => report["smt"],
          "note" => "A found witness is a question for the reviewer; an approval record does not make the expressions equivalent."
        }
      rescue SemanticDiff::InvalidDiff => error
        { "status" => "incomparable", "reason" => "#{error.class}: #{error.message}" }
      end

      def review_change(change, approvals:, reviewer_keys: @reviewer_keys,
                        trusted_reviewers: @trusted_reviewers, now: @now,
                        revoked_approval_ids: @revoked_approval_ids)
        normative = change["changes_normative"] == true
        return { "status" => "approved", "human_approval" => false } unless normative

        requirement_id = change["id"] || change["requirement_id"]
        if requirement_id.to_s.strip.empty? || change["version"].to_s.strip.empty?
          raise UnsafePromotion, "normative changes must cite a requirement id and version"
        end
        approval = Array(approvals).find { |item| item.is_a?(Hash) && item["kind"] == "normative_spec" }
        raise UnsafePromotion, "normative changes require an authenticated human approval record" unless approval

        verified = TrustedApproval.verify(
          approval, reviewer_keys: reviewer_keys, trusted_reviewers: trusted_reviewers, now: now,
          revoked_ids: Array(revoked_approval_ids).map(&:to_s),
          expected: {
            "kind" => "normative_spec",
            "requirement_id" => requirement_id,
            "requirement_version" => change["version"]
          },
          required_authority: "normative_requirement_approval",
          subject_scope: requirement_id
        )
        if %w[system ci bot automated auto agent].include?(verified["reviewer"].to_s.downcase)
          raise TrustedApproval::Invalid, "automated reviewer #{verified['reviewer'].inspect} cannot approve"
        end
        { "status" => "approved", "human_approval" => true, "approval" => verified }
      rescue TrustedApproval::Invalid => error
        raise UnsafePromotion, "normative changes require an authenticated human approval record: #{error.message}"
      end

      private

      def approval_verification
        approval = @normative["approval"]
        return { "valid" => false, "issues" => ["normative spec has no signed approval record"] } unless approval.is_a?(Hash)

        verified = TrustedApproval.verify(
          approval, reviewer_keys: @reviewer_keys, trusted_reviewers: @trusted_reviewers,
          now: @now, revoked_ids: @revoked_approval_ids,
          expected: {
            "kind" => "normative_spec",
            "requirement_id" => @normative["id"] || @normative["requirement_id"],
            "requirement_version" => @normative["version"],
            "formal_sha256" => formal_digest,
            "natural_language_sha256" => natural_language_digest
          }.compact,
          required_authority: "normative_requirement_approval",
          subject_scope: @normative["id"] || @normative["requirement_id"]
        )
        if %w[system ci bot automated auto agent].include?(verified["reviewer"].to_s.downcase)
          raise TrustedApproval::Invalid, "automated reviewer #{verified['reviewer'].inspect} cannot approve"
        end
        { "valid" => true, "approval" => verified, "issues" => [] }
      rescue TrustedApproval::Invalid => error
        { "valid" => false, "issues" => ["normative spec approval is not authenticated: #{error.message}"] }
      end

      def approval_issues
        verification = approval_verification
        verification.fetch("valid") ? [] : verification.fetch("issues")
      end

      def formal_digest
        source = if @normative["formal"].is_a?(Hash)
          @normative.dig("formal", "expression")
        else
          @normative["expression"]
        end
        Digest::SHA256.hexdigest(source.to_s)
      end

      def natural_language_digest
        natural = @normative["natural_language"]
        text = natural.is_a?(Hash) ? natural["text"] : natural
        Digest::SHA256.hexdigest(text.to_s)
      end
    end

    # #32 Liveness/fairness boundary report.
    class LivenessReport
      def initialize(properties)
        @properties = properties
      end

      def evaluate
        issues = []
        rows = @properties.map do |property|
          kind = property.fetch("kind")
          issues << "unknown property kind #{kind.inspect}" unless %w[safety liveness].include?(kind)
          if kind == "liveness"
            issues << "liveness property #{property['id']} has no fairness assumption" if property["fairness"].to_s.empty?
            issues << "liveness property #{property['id']} has no finite bound" unless property["bounds"].is_a?(Hash)
          end
          {
            "id" => property.fetch("id"),
            "kind" => kind,
            "fairness" => property["fairness"],
            "bounds" => property["bounds"],
            "result" => property.fetch("result", "unknown"),
            "status" => if kind == "liveness"
              property["result"] == "proved" ? "proved_liveness" : "bounded_liveness_or_unknown"
            else
              property["result"] == "proved" ? "proved_safety" : "bounded_or_unknown_safety"
            end,
            "counterexample" => property["counterexample"]
          }
        end
        {
          "schema_version" => 1,
          "kind" => "rails_formal_liveness_report",
          "properties" => rows,
          "issues" => issues.uniq,
          "status" => issues.empty? ? "well_formed" : "incomplete",
          "limitations" => [
            "Bounded simulation is not a liveness proof.",
            "Fairness is an assumption about the environment, not a fact about the implementation.",
            "A timeout or unknown result remains unknown."
          ]
        }
      end
    end
  end
end
