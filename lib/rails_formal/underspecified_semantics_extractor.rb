# frozen_string_literal: true

require "digest"
require "json"
require "time"
require_relative "generic_counterexample_engine"

module RailsFormal
  # Work 4 (#198 W-RF01.3 / #211): Underspecified Semantics & Distinguishing Input Extractor.
  #
  # Uses `GenericCounterexampleEngine` (NEVER hardcoding `(101, 10)` or domain-specific
  # answers in the search engine) to discover and shrink inputs where two surviving
  # candidate specifications disagree, formats human-facing clarification prompts,
  # distinguishes single-point answers from general rule approval, and tracks opened
  # evaluation examples so they are permanently excluded from held-out evaluation.
  module UnderspecifiedSemanticsExtractor
    SCHEMA_VERSION = 1
    KIND = "rails_formal_distinguishing_input"
    MAX_EXHAUSTIVE_DOMAIN_SIZE = 4096
    MAX_EXHAUSTIVE_DOMAIN_BYTES = 1_048_576
    MAX_CANDIDATE_PAIRS = 4096

    module_function

    # Searches generically for a minimal input where `candidate_a` and `candidate_b` disagree.
    def find_distinguishing_input(domain:, candidate_a:, candidate_b:, seed: 20_261_217, trials: 60)
      if domain.is_a?(Hash) && domain.transform_keys(&:to_s)["type"] == "enum" &&
         domain.transform_keys(&:to_s)["values"] == []
        return {
          "schema_version" => SCHEMA_VERSION, "kind" => KIND, "status" => "search_unknown",
          "candidate_a_id" => candidate_a.fetch("id"), "candidate_b_id" => candidate_b.fetch("id"),
          "reason" => "empty_enum_domain", "search_is_exhaustive" => false
        }
      end

      finite = exhaustive_domain(domain)
      if finite
        finite_domain, search_scope, enumeration_order = finite.values_at(:values, :scope, :order)
        a = candidate_a.fetch("eval")
        b = candidate_b.fetch("eval")
        mismatches = []
        evaluated_count = 0
        repeatable = finite_domain.all? do |input|
          output_a = a.call(input)
          repeated_a = a.call(input)
          output_b = b.call(input)
          repeated_b = b.call(input)
          evaluated_count += 1
          next false unless output_a == repeated_a && output_b == repeated_b

          mismatches << { input: input, output_a: output_a, output_b: output_b } unless output_a == output_b
          true
        end
        unless repeatable
          return {
            "schema_version" => SCHEMA_VERSION, "kind" => KIND, "status" => "search_unknown",
            "candidate_a_id" => candidate_a.fetch("id"), "candidate_b_id" => candidate_b.fetch("id"),
            "search_scope" => search_scope, "search_is_exhaustive" => false,
            "reason" => "candidate_evaluator_not_repeatable",
            "search_space" => { "domain" => domain, "domain_size" => finite_domain.length,
                                "inputs_repeatability_checked" => evaluated_count },
            "tested_input_count" => evaluated_count
          }
        end
        mismatch = mismatches.first
        common = {
          "schema_version" => SCHEMA_VERSION,
          "kind" => KIND,
          "candidate_a_id" => candidate_a.fetch("id"),
          "candidate_b_id" => candidate_b.fetch("id"),
          "search_scope" => search_scope,
          "search_is_exhaustive" => true,
          "candidate_evaluator_assumption" => "candidate evaluators are deterministic and side-effect free; each output was repeated once per domain value",
          "search_space" => { "domain" => domain, "unique_inputs_tested" => finite_domain.length,
                              "enumeration_order" => enumeration_order,
                              "domain_values_enumerated" => finite_domain },
          "tested_input_count" => finite_domain.length
        }
        return common.merge("status" => "no_distinguishing_input_found_in_domain") unless mismatch

        return common.merge("status" => "distinguishing_input_found", "distinguishing_input" => mismatch.fetch(:input),
                            "output_a" => mismatch.fetch(:output_a), "output_b" => mismatch.fetch(:output_b),
                            "witness_selection" => "first_mismatch_in_enumeration_order",
                            "local_minimum_proved" => false, "budget_exhausted" => false)
      end

      search = GenericCounterexampleEngine.search(
        domain: domain,
        seed: seed,
        trials: trials,
        max_boundary: 64,
        shrink_max_steps: 64,
        observe: candidate_a.fetch("eval"),
        expect: candidate_b.fetch("eval")
      )

      unless search["counterexample_found"]
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => KIND,
          "status" => "no_distinguishing_input_found_in_search_space",
          "search_scope" => "bounded_sample",
          "search_is_exhaustive" => false,
          "candidate_a_id" => candidate_a.fetch("id"),
          "candidate_b_id" => candidate_b.fetch("id"),
          "search_space" => search["search_space"],
          "tested_input_count" => search.dig("search_space", "unique_inputs_tested")
        }
      end

      min_ce = search.fetch("minimal_counterexample")
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "status" => "distinguishing_input_found",
        "search_scope" => "bounded_sample",
        "search_is_exhaustive" => false,
        "candidate_a_id" => candidate_a.fetch("id"),
        "candidate_b_id" => candidate_b.fetch("id"),
        "distinguishing_input" => min_ce.fetch("minimized_input"),
        "output_a" => min_ce.fetch("observed"),
        "output_b" => min_ce.fetch("expected"),
        "shrink_steps" => min_ce["shrink_steps"],
        "minimality" => min_ce["minimality"],
        "local_minimum_proved" => min_ce["local_minimum_proved"],
        "budget_exhausted" => min_ce["budget_exhausted"],
        "final_neighborhood_candidate_count" => min_ce["final_neighborhood_candidate_count"],
        "final_neighborhood_evaluated_count" => min_ce["final_neighborhood_evaluated_count"],
        "search_space" => search["search_space"],
        "distinguishing_sha256" => search["counterexample_sha256"]
      }
    rescue StandardError => error
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "status" => "search_unknown",
        "candidate_a_id" => candidate_a.is_a?(Hash) ? candidate_a["id"] : nil,
        "candidate_b_id" => candidate_b.is_a?(Hash) ? candidate_b["id"] : nil,
        "reason" => "search_execution_failed",
        "error_class" => error.class.name
      }
    end

    # Searches every unordered pair so a same-output first pair cannot hide a
    # disagreement between later surviving candidates. Every negative result
    # remains explicitly scoped to the supplied finite search configuration.
    def find_all_distinguishing_inputs(domain:, candidates:, seed: 20_261_217, trials: 60)
      candidate_rows = Array(candidates)
      if candidate_rows.length < 2
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => KIND,
          "status" => candidate_rows.empty? ? "no_candidates_to_distinguish" : "single_candidate_no_pair",
          "candidate_count" => candidate_rows.length,
          "search_is_exhaustive" => false,
          "candidate_pair_count" => 0,
          "distinguishing_pair_count" => 0,
          "pair_results" => []
        }
      end

      total_pair_count = candidate_rows.length * (candidate_rows.length - 1) / 2
      pairs = candidate_rows.combination(2).take(MAX_CANDIDATE_PAIRS).map do |candidate_a, candidate_b|
        result = find_distinguishing_input(
          domain: domain, candidate_a: candidate_a, candidate_b: candidate_b,
          seed: seed, trials: trials
        )
        result
      end
      found = pairs.any? { |result| result["status"] == "distinguishing_input_found" }
      incomplete = total_pair_count > pairs.length || pairs.any? { |result| result["status"] == "search_unknown" }
      exhaustive = total_pair_count == pairs.length && !pairs.empty? && pairs.all? { |result| result["search_is_exhaustive"] == true }

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "status" => if incomplete
          "search_incomplete"
        elsif found
          "distinguishing_inputs_found"
        elsif exhaustive
          "no_distinguishing_input_found_in_domain"
        else
          "no_distinguishing_input_found_in_search_space"
        end,
        "candidate_pair_count" => total_pair_count,
        "evaluated_candidate_pair_count" => pairs.length,
        "pair_budget" => MAX_CANDIDATE_PAIRS,
        "pair_budget_exhausted" => total_pair_count > pairs.length,
        "search_is_exhaustive" => exhaustive,
        "distinguishing_pair_count" => pairs.count { |result| result["status"] == "distinguishing_input_found" },
        "incomplete_pair_count" => pairs.count { |result| result["status"] == "search_unknown" },
        "pair_results" => pairs
      }
    end

    def exhaustive_domain(domain)
      return unless domain.is_a?(Hash)

      normalized = domain.transform_keys(&:to_s)
      case normalized["type"]
      when "int"
        min = normalized["min"]
        max = normalized["max"]
        return unless min.is_a?(Integer) && max.is_a?(Integer) && min <= max
        return if max - min + 1 > MAX_EXHAUSTIVE_DOMAIN_SIZE

        finite_values((min..max).to_a, "finite_integer_domain", "ascending_integer")
      when "bool"
        finite_values([false, true], "finite_boolean_domain", "false_then_true")
      when "enum"
        values = normalized["values"]
        return unless values.is_a?(Array) && !values.empty? && values.length <= MAX_EXHAUSTIVE_DOMAIN_SIZE
        return unless values.all? do |value|
          case value
          when NilClass, TrueClass, FalseClass, Integer then true
          when Float then value.finite?
          when String then value.valid_encoding?
          else false
          end
        end

        immutable_values = values.map { |value| value.is_a?(String) ? value.dup.freeze : value }.uniq
        finite_values(immutable_values, "finite_enum_domain", "declared_value_order")
      end
    end

    def finite_values(values, scope, order)
      return if JSON.generate(values).bytesize > MAX_EXHAUSTIVE_DOMAIN_BYTES

      { values: values, scope: scope, order: order }
    rescue JSON::GeneratorError, EncodingError
      nil
    end

    def format_discount_clarification(price:, rate:, output_a:, output_b:)
      "#{price}円を#{rate}%引きにした結果は#{output_a}円と#{output_b}円のどちらか。端数はどの段階で処理するか"
    end

    # Refines surviving candidates using an approved requirement or independent test.
    # Records rejected candidates with reasons, distinguishes `single_point_answer`
    # from `general_rule_approval`, and marks opened examples as excluded from holdout.
    def narrow_candidates(candidates:, decision_kind:, approved_input: nil, approved_output: nil, approved_rule_id: nil, opened_eval_ids: [])
      raise ArgumentError, "decision_kind must be single_point_answer or general_rule_approval" unless %w[single_point_answer general_rule_approval].include?(decision_kind)

      surviving = []
      rejected = []

      Array(candidates).each do |cand|
        if decision_kind == "general_rule_approval"
          if cand.fetch("id") == approved_rule_id
            surviving << cand.merge("approval_scope" => "general_rule_approved")
          else
            rejected << {
              "candidate_id" => cand.fetch("id"),
              "rejection_reason" => "superseded_by_general_rule_approval:#{approved_rule_id}"
            }
          end
        else
          actual = cand.fetch("eval").call(approved_input)
          if actual == approved_output
            surviving << cand.merge("approval_scope" => "consistent_with_single_point_only")
          else
            rejected << {
              "candidate_id" => cand.fetch("id"),
              "rejection_reason" => "disagreed_on_approved_input:#{JSON.generate(approved_input)} (got #{actual.inspect}, expected #{approved_output.inspect})"
            }
          end
        end
      end

      {
        "decision_kind" => decision_kind,
        "general_rule_normatively_approved" => (decision_kind == "general_rule_approval" && surviving.length == 1),
        "surviving_candidate_ids" => surviving.map { |c| c["id"] },
        "rejected_candidates" => rejected,
        "excluded_from_future_holdout_eval" => Array(opened_eval_ids).uniq.sort
      }
    end
  end
end
