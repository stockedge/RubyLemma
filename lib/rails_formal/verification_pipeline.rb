# frozen_string_literal: true

require "digest"
require "json"
require "time"

module RailsFormal
  # Phases 4-7: Independent Specification Governance, Structured AI Hypothesis
  # Validation, 7-State Verification Outcome Classifier, and Comparative
  # Multi-Arm Benchmark Aggregator (with Wilson 95% CIs & Balanced Accuracy).
  #
  # Enforces anti-circularity:
  #   - Implementation-inferred or AI-proposed specifications CANNOT become
  #     normative without independent approval or an independent normative source
  #     (explicit_business_spec, existing_rspec_minitest, db_constraint, api_contract).
  #   - Only a reproduced violation of an independently normative specification
  #     may be classified as `ConfirmedDefect`.
  module VerificationPipeline
    SCHEMA_VERSION = 1

    SPEC_REQUIRED_FIELDS = %w[
      specification_id
      source
      source_revision
      precondition
      postcondition
      invariant
      observable_effects
      assumptions
      approval_status
      confidence
      provenance
    ].freeze

    INDEPENDENT_SPEC_SOURCES = %w[
      explicit_business_spec
      existing_rspec_minitest
      db_constraint
      activerecord_association_validation
      rbs_steep_type_spec
      api_contract
      existing_regression_test
    ].freeze

    NON_NORMATIVE_SOURCES = %w[
      implementation_inferred
      execution_trace
      cross_code_inconsistency
      ai_hypothesis
    ].freeze

    HYPOTHESIS_REQUIRED_FIELDS = %w[
      target_code
      suspected_root_cause
      violated_specification_id
      specification_basis
      initial_state
      operation_sequence
      input_value
      expected_result
      observed_target
      recommended_method
    ].freeze

    FINAL_OUTCOMES = %w[
      ConfirmedDefect
      ReproducedBehavior
      SuspectedDefect
      ModelCounterexample
      RefutedHypothesis
      Unknown
      Unsupported
    ].freeze

    module_function

    def validate_specification(raw_spec)
      return { "valid" => false, "normative_eligible" => false, "errors" => ["specification_must_be_hash"] } unless raw_spec.is_a?(Hash)

      spec = raw_spec.transform_keys(&:to_s)
      missing = SPEC_REQUIRED_FIELDS.select { |k| !spec.key?(k) || spec[k].nil? }
      errors = missing.map { |k| "missing_field:#{k}" }

      source = spec["source"].to_s
      all_sources = INDEPENDENT_SPEC_SOURCES + NON_NORMATIVE_SOURCES
      errors << "invalid_source:#{source}" unless all_sources.include?(source)

      approval = spec["approval_status"].to_s
      normative_eligible =
        errors.empty? &&
        (INDEPENDENT_SPEC_SOURCES.include?(source) || approval == "independently_approved")

      {
        "valid" => errors.empty?,
        "normative_eligible" => normative_eligible,
        "errors" => errors,
        "specification_id" => spec["specification_id"],
        "source" => source,
        "approval_status" => approval,
        "spec_sha256" => Digest::SHA256.hexdigest(JSON.generate(spec))
      }
    end

    def validate_hypothesis(raw_hypothesis)
      return { "valid" => false, "errors" => ["hypothesis_must_be_hash"] } unless raw_hypothesis.is_a?(Hash)

      h = raw_hypothesis.transform_keys(&:to_s)
      missing = HYPOTHESIS_REQUIRED_FIELDS.select { |k| !h.key?(k) || h[k].nil? }
      errors = missing.map { |k| "missing_field:#{k}" }
      errors << "operation_sequence_must_be_array" unless h["operation_sequence"].is_a?(Array)

      {
        "valid" => errors.empty?,
        "errors" => errors,
        "hypothesis_sha256" => Digest::SHA256.hexdigest(JSON.generate(h))
      }
    end

    # Strictly maps verification evidence into one of the 7 allowed final states.
    def classify_outcome(
      specification:,
      hypothesis: nil,
      real_runtime_reproduced: false,
      model_counterexample_found: false,
      static_or_ai_suspected: false,
      refuted: false,
      unsupported: false,
      execution_error_or_timeout: false
    )
      return { "outcome" => "Unsupported", "reason" => "unsupported_construct_or_environment" } if unsupported
      return { "outcome" => "Unknown", "reason" => "execution_error_or_timeout" } if execution_error_or_timeout

      if hypothesis
        h_check = validate_hypothesis(hypothesis)
        return { "outcome" => "Unknown", "reason" => "invalid_hypothesis_schema:#{h_check['errors'].join(',')}" } unless h_check["valid"]
      end

      return { "outcome" => "RefutedHypothesis", "reason" => "hypothesis_refuted_by_execution_or_model" } if refuted

      spec_check = validate_specification(specification)
      unless spec_check["valid"]
        return { "outcome" => "Unknown", "reason" => "invalid_specification_schema:#{spec_check['errors'].join(',')}" }
      end

      if real_runtime_reproduced
        if spec_check["normative_eligible"]
          { "outcome" => "ConfirmedDefect", "reason" => "independently_normative_spec_violation_reproduced_in_real_runtime" }
        else
          { "outcome" => "ReproducedBehavior", "reason" => "behavior_reproduced_but_spec_lacks_independent_normative_authority" }
        end
      elsif model_counterexample_found
        { "outcome" => "ModelCounterexample", "reason" => "counterexample_found_in_formal_model_pending_real_runtime_replay" }
      elsif static_or_ai_suspected
        { "outcome" => "SuspectedDefect", "reason" => "candidate_flagged_without_reproduction" }
      else
        { "outcome" => "Unknown", "reason" => "insufficient_verification_evidence" }
      end
    end

    def wilson_ci95(successes, total)
      return { "lower" => nil, "upper" => nil } if total <= 0

      z = 1.959963984540054
      p_hat = successes.to_f / total
      denom = 1.0 + (z * z) / total
      center = (p_hat + (z * z) / (2.0 * total)) / denom
      margin = (z * Math.sqrt((p_hat * (1.0 - p_hat) + (z * z) / (4.0 * total)) / total)) / denom
      {
        "lower" => [[center - margin, 0.0].max, 1.0].min.round(6),
        "upper" => [[center + margin, 0.0].max, 1.0].min.round(6)
      }
    end

    # Compares multiple verification arms on identical metrics with explicit
    # denominators, Wilson 95% confidence intervals, Balanced Accuracy, and
    # decidable / unknown rates.
    def compare_arms(arms)
      summaries = Array(arms).map do |raw|
        a = raw.transform_keys(&:to_s)
        tp = a.fetch("tp", 0).to_i
        fp = a.fetch("fp", 0).to_i
        fn = a.fetch("fn", 0).to_i
        tn = a.fetch("tn", 0).to_i
        unk = a.fetch("unknown", 0).to_i
        not_run = a.fetch("not_run", 0).to_i

        total = tp + fp + fn + tn + unk + not_run
        decided = tp + fp + fn + tn
        pos_decided = tp + fn
        neg_decided = fp + tn
        flagged = tp + fp

        precision = flagged.positive? ? (tp.to_f / flagged).round(6) : nil
        recall = pos_decided.positive? ? (tp.to_f / pos_decided).round(6) : nil
        fpr = neg_decided.positive? ? (fp.to_f / neg_decided).round(6) : nil
        tpr = recall
        tnr = neg_decided.positive? ? (tn.to_f / neg_decided).round(6) : nil
        bal_acc = (tpr && tnr) ? ((tpr + tnr) / 2.0).round(6) : nil

        {
          "arm_id" => a.fetch("arm_id"),
          "counts" => { "tp" => tp, "fp" => fp, "fn" => fn, "tn" => tn, "unknown" => unk, "not_run" => not_run },
          "total_targets" => total,
          "decidable_rate" => total.positive? ? (decided.to_f / total).round(6) : nil,
          "unknown_rate" => total.positive? ? (unk.to_f / total).round(6) : nil,
          "precision" => precision,
          "precision_ci95" => wilson_ci95(tp, flagged),
          "recall_decided" => recall,
          "recall_ci95" => wilson_ci95(tp, pos_decided),
          "control_fpr_decided" => fpr,
          "control_fpr_ci95" => wilson_ci95(fp, neg_decided),
          "balanced_accuracy" => bal_acc,
          "cost_usd_per_target" => a["cost_usd_per_target"],
          "median_seconds_per_target" => a["median_seconds_per_target"]
        }
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_comparative_arm_evaluation",
        "evaluated_at" => Time.now.utc.iso8601,
        "arm_count" => summaries.length,
        "arms" => summaries
      }
    end
  end
end
