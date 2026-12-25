# frozen_string_literal: true

require "digest"
require "json"
require "time"
require_relative "gap_47_g33_adjudication"

module RailsFormal
  # Issue #47 (G3): Comparative multi-arm benchmark scaffolding for defect
  # discovery increment.
  #
  # Provides:
  # - Pre-registered false-positive budget schema, canonical digest stamping,
  #   and validation.
  # - Required comparison arms (real AI-only, AI+verification,
  #   verification-only, spec-absent, independent property exploration) that
  #   are explicitly marked `not_run` when no external data is supplied.
  # - Offline evaluator reporting target-unit and warning-unit metrics
  #   separately: TP/FP/FN/TN, class-specific unknown, detection rate among all
  #   positives, verification-adjudicated FPR among positives, precision,
  #   warning counts, cost, Wilson 95% intervals, paired incremental
  #   detections/misses.
  # - Supremacy assessment that refuses any superiority claim unless a valid
  #   locked pre-registered FP budget exists, all required arms are measured,
  #   the combined arm is within budget, and it strictly beats both standalone
  #   methods without more false positives.
  module Gap47ComparativeArms
    SCHEMA_VERSION = 1
    KIND = "rails_formal_gap_47_g33_comparative_arms"
    ISSUE_ID = 47
    WORK_ID = "G3"

    PLAN_KIND = "rails_formal_gap_47_preregistered_fp_budget"
    PLAN_SCHEMA_VERSION = 1

    REQUIRED_ARMS = %w[
      ai_only
      ai_plus_verification
      verification_only
      spec_absent
      independent_property_exploration
    ].freeze

    STANDALONE_ARMS = %w[
      ai_only
      verification_only
    ].freeze

    COMBINED_ARM = "ai_plus_verification"

    ARM_ALIASES = {
      "ai" => "ai_only",
      "ai_standalone" => "ai_only",
      "ai_review_only" => "ai_only",
      "ai_verified" => "ai_plus_verification",
      "verification_adjudicated" => "ai_plus_verification",
      "verification_without_ai" => "verification_only",
      "without_spec" => "spec_absent",
      "independent_property_search" => "independent_property_exploration"
    }.freeze

    OUTCOME_ALIASES = {
      "detected" => "detected",
      "true_positive" => "detected",
      "tp" => "detected",
      "missed" => "missed",
      "false_negative" => "missed",
      "fn" => "missed",
      "false_positive" => "false_positive",
      "fp" => "false_positive",
      "flagged" => "false_positive",
      "true_negative" => "true_negative",
      "tn" => "true_negative",
      "not_flagged" => "true_negative",
      "unknown" => "unknown",
      "inconclusive" => "unknown",
      "not_run" => "not_run",
      "skipped" => "not_run",
      "out_of_scope" => "out_of_scope",
      "excluded" => "out_of_scope"
    }.freeze

    WIN_RULE = "combined_strictly_more_target_tp_and_no_more_target_fp_than_each_standalone_within_fp_budget"

    class InvalidInput < ArgumentError; end

    module_function

    def stringify(value)
      case value
      when Hash
        value.each_with_object({}) do |(key, item), out|
          out[key.to_s] = stringify(item)
        end
      when Array
        value.map { |item| stringify(item) }
      else
        value
      end
    end

    def deep_sort(value)
      case value
      when Hash
        value.keys.map(&:to_s).sort.each_with_object({}) do |key, out|
          out[key] = deep_sort(value[key])
        end
      when Array
        value.map { |item| deep_sort(item) }
      else
        value
      end
    end

    def canonical_digest(value)
      Digest::SHA256.hexdigest(JSON.generate(deep_sort(stringify(value))))
    end

    def normalize_arm_id(value)
      text = value.to_s.strip
      raise InvalidInput, "arm_id must not be empty" if text.empty?

      ARM_ALIASES.fetch(text.downcase, text)
    end

    def normalize_outcome(value)
      text = value.to_s.strip.downcase
      OUTCOME_ALIASES.fetch(text) do
        raise InvalidInput, "unknown outcome #{value.inspect}"
      end
    end

    def normalize_truth(value)
      text = value.to_s.strip.downcase
      text = "defect" if %w[defect positive true defect_target].include?(text)
      text = "normal" if %w[normal control normal_control negative].include?(text)
      unless %w[defect normal out_of_scope unknown].include?(text)
        raise InvalidInput, "unknown ground_truth #{value.inspect}"
      end

      text
    end

    def stamp_plan(plan)
      normalized = stringify(plan)
      normalized.delete("plan_sha256")
      normalized["plan_sha256"] = plan_digest(normalized)
      normalized
    end

    def plan_digest(plan)
      core = stringify(plan).reject { |key, _value| key == "plan_sha256" }
      canonical_digest(core)
    end

    # Builds a fixed, locked pre-registration plan for a future evaluation on a
    # fixed target set. Existing completed runs are not retroactively covered.
    def build_preregistered_plan(target_ids:, registered_at:, limits: {}, scope: "real_oss",
                                 plan_id: "gap47-g33-fp-budget-v1", notes: nil)
      ids = Array(target_ids).map(&:to_s).uniq.sort
      raise InvalidInput, "target_ids must be non-empty to pre-register a plan" if ids.empty?

      default_limits = {
        "max_false_positive_target_rate" => 0.10,
        "max_false_positive_warning_rate" => 0.15,
        "max_warnings_per_target" => 2,
        "cost_ceiling_usd_per_target" => 0.01,
        "wall_time_ceiling_seconds_per_target" => 30.0
      }
      merged_limits = default_limits.merge(stringify(limits))
      plan = {
        "schema_version" => PLAN_SCHEMA_VERSION,
        "kind" => PLAN_KIND,
        "plan_id" => plan_id.to_s,
        "scope" => scope.to_s,
        "registered_at" => registered_at.to_s,
        "locked_before_evaluation" => true,
        "retroactive_application_allowed" => false,
        "target_count" => ids.length,
        "target_set_sha256" => Digest::SHA256.hexdigest(JSON.generate(ids)),
        "budget_limits" => merged_limits,
        "primary_comparison" => {
          "combined_arm" => COMBINED_ARM,
          "standalone_arms" => STANDALONE_ARMS.dup,
          "win_rule" => WIN_RULE
        }
      }
      plan["notes"] = notes if notes
      stamp_plan(plan)
    end

    def plan_validation(plan, target_ids: nil)
      errors = []
      unless plan.is_a?(Hash)
        return {
          "valid" => false,
          "errors" => ["missing_or_invalid_preregistered_budget_plan"],
          "plan_sha256" => nil,
          "computed_sha256" => nil,
          "budget_limits" => nil
        }
      end

      p = stringify(plan)
      if p["kind"].to_s != PLAN_KIND
        errors << "invalid_plan_kind"
      end
      if p["plan_sha256"].to_s !~ /\A[0-9a-f]{64}\z/i
        errors << "missing_plan_sha256"
      elsif p["plan_sha256"] != plan_digest(p)
        errors << "plan_digest_mismatch"
      end
      errors << "not_locked_before_evaluation" unless p["locked_before_evaluation"] == true
      errors << "retroactive_application_not_allowed" if p["retroactive_application_allowed"] == true
      errors << "missing_plan_id" if p["plan_id"].to_s.strip.empty?
      errors << "missing_registered_at" if p["registered_at"].to_s.strip.empty?
      unless valid_iso8601?(p["registered_at"])
        errors << "invalid_registered_at"
      end
      unless p["target_set_sha256"].to_s =~ /\A[0-9a-f]{64}\z/i
        errors << "missing_target_set_sha256"
      end
      errors << "invalid_target_count" unless p["target_count"].is_a?(Integer) && p["target_count"].positive?

      if target_ids
        ids = Array(target_ids).map(&:to_s).uniq.sort
        expected_target_sha = Digest::SHA256.hexdigest(JSON.generate(ids))
        if p["target_set_sha256"] != expected_target_sha
          errors << "target_set_digest_mismatch"
        end
        if p["target_count"] != ids.length
          errors << "target_count_mismatch"
        end
      end

      limits = p["budget_limits"]
      if limits.is_a?(Hash)
        %w[max_false_positive_target_rate max_false_positive_warning_rate].each do |key|
          value = limits[key]
          unless value.is_a?(Numeric) && value >= 0.0 && value <= 1.0
            errors << "invalid_#{key}"
          end
        end
        max_warnings = limits["max_warnings_per_target"]
        unless max_warnings.is_a?(Integer) && max_warnings >= 0
          errors << "invalid_max_warnings_per_target"
        end
        cost = limits["cost_ceiling_usd_per_target"]
        unless cost.is_a?(Numeric) && cost >= 0.0
          errors << "invalid_cost_ceiling_usd_per_target"
        end
        wall = limits["wall_time_ceiling_seconds_per_target"]
        unless wall.is_a?(Numeric) && wall.positive?
          errors << "invalid_wall_time_ceiling_seconds_per_target"
        end
      else
        errors << "missing_budget_limits"
      end

      primary = p["primary_comparison"]
      unless primary.is_a?(Hash) &&
             primary["combined_arm"] == COMBINED_ARM &&
             Array(primary["standalone_arms"]).map(&:to_s).sort == STANDALONE_ARMS.sort &&
             primary["win_rule"] == WIN_RULE
        errors << "invalid_primary_comparison_rule"
      end

      {
        "valid" => errors.empty?,
        "errors" => errors.uniq,
        "plan_sha256" => p["plan_sha256"],
        "computed_sha256" => plan_digest(p),
        "budget_limits" => limits
      }
    end

    def validate_plan!(plan, target_ids: nil)
      result = plan_validation(plan, target_ids: target_ids)
      unless result["valid"]
        raise InvalidInput, "invalid preregistered FP budget plan: #{result['errors'].join('; ')}"
      end

      result
    end

    def valid_iso8601?(value)
      return false unless value.is_a?(String) && !value.strip.empty?

      Time.iso8601(value)
      true
    rescue ArgumentError
      false
    end

    def arm_scaffold(target_ids:, reason: "no_external_arm_data_supplied")
      ids = Array(target_ids).map(&:to_s).uniq.sort
      REQUIRED_ARMS.map do |arm_id|
        {
          "arm_id" => arm_id,
          "status" => "not_run",
          "measured" => false,
          "target_ids" => ids.dup,
          "reason" => reason
        }
      end
    end

    def wilson_ci95(successes, total, z = 1.96)
      return { "method" => "wilson_95", "lower" => nil, "upper" => nil } unless total.to_i.positive?

      n = total.to_f
      p = successes.to_f / n
      denom = 1.0 + ((z * z) / n)
      center = (p + ((z * z) / (2.0 * n))) / denom
      margin = z * Math.sqrt(((p * (1.0 - p)) + ((z * z) / (4.0 * n))) / n) / denom
      {
        "method" => "wilson_95",
        "lower" => [center - margin, 0.0].max.round(6),
        "upper" => [center + margin, 1.0].min.round(6)
      }
    end

    def ratio(numerator, denominator)
      return nil unless denominator.to_i.positive?

      (numerator.to_f / denominator).round(6)
    end

    def resolve_target_ids(arms, target_ids)
      return Array(target_ids).map(&:to_s).uniq.sort unless target_ids.nil?

      Array(arms).each do |raw_arm|
        next unless raw_arm.is_a?(Hash)

        arm = stringify(raw_arm)
        declared = arm["target_ids"] || arm["targets"]
        return Array(declared).map(&:to_s).uniq.sort if declared.is_a?(Array) && !declared.empty?

        results = arm["target_results"] || arm["results"]
        if results.is_a?(Array) && !results.empty?
          ids = results.map { |row| stringify(row)["target_id"] || stringify(row)["id"] }.compact.map(&:to_s).uniq.sort
          return ids unless ids.empty?
        end
      end
      nil
    end

    def evaluate(arms:, preregistered_budget: nil, target_ids: nil, targets: nil)
      raw_arms = Array(arms)
      target_ids = resolve_target_ids(raw_arms, target_ids)
      target_ids = Array(target_ids).map(&:to_s).uniq.sort unless target_ids.nil?
      target_meta_by_id = {}
      if targets.is_a?(Array)
        derived_ids = []
        targets.each do |raw_target|
          t = stringify(raw_target)
          if t["id"].nil?
            raise InvalidInput, "targets entries must include id"
          end
          target_meta_by_id[t["id"].to_s] = t
          derived_ids << t["id"].to_s
        end
        if target_ids.nil?
          target_ids = derived_ids.uniq.sort
        elsif target_ids.sort != derived_ids.uniq.sort
          raise InvalidInput, "targets ids differ from target_ids argument"
        end
      end

      plan_validation_result = plan_validation(preregistered_budget, target_ids: target_ids)
      evaluated_arms = raw_arms.map do |raw_arm|
        evaluate_arm(raw_arm, target_ids: target_ids, target_meta_by_id: target_meta_by_id)
      end
      arms_by_id = evaluated_arms.to_h { |arm| [arm["arm_id"], arm] }

      missing_arms = REQUIRED_ARMS.reject { |arm_id| arms_by_id.key?(arm_id) }
      not_run_arms = REQUIRED_ARMS.select { |arm_id| arms_by_id[arm_id] && !arms_by_id[arm_id]["measured"] }
      measured_required = REQUIRED_ARMS.count { |arm_id| arms_by_id[arm_id] && arms_by_id[arm_id]["measured"] }
      overall_status =
        if measured_required == REQUIRED_ARMS.length
          "measured"
        elsif measured_required.zero?
          "not_run"
        else
          "partial_not_run"
        end

      paired = paired_incremental(evaluated_arms, target_ids: target_ids)
      supremacy = assess_supremacy(arms_by_id, plan_validation_result, target_ids: target_ids)

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "issue_id" => ISSUE_ID,
        "work_id" => WORK_ID,
        "evaluated_at" => Time.now.utc.iso8601,
        "status" => overall_status,
        "measured" => measured_required == REQUIRED_ARMS.length,
        "required_arms" => REQUIRED_ARMS.dup,
        "missing_arms" => missing_arms,
        "not_run_arms" => (missing_arms + not_run_arms).uniq,
        "arms" => evaluated_arms,
        "arms_by_id" => arms_by_id,
        "paired_incremental" => paired,
        "preregistered_budget" => {
          "provided" => !preregistered_budget.nil?,
          "validation" => plan_validation_result,
          "requires_valid_locked_preregistration_for_supremacy" => true
        },
        "supremacy_assessment" => supremacy,
        "units" => {
          "target_unit" => "TP/FP/FN/TN, unknown and precision/recall use one outcome per target only",
          "warning_unit" => "warning counts and warning classifications are reported separately and never added into target-unit counts"
        },
        "limitations" => [
          "Arms without supplied external evidence are marked not_run; their zero counts are placeholders, not measured zero performance.",
          "No supremacy claim is permitted without a valid locked pre-registered FP budget and measured arms beating both standalone methods.",
          "Verification-adjudicated FPR among positives counts only full G3.3 schema-valid, bound adjudications; unadjudicated or invalid positives remain unknown.",
          "Target-unit and warning-unit metrics are kept distinct."
        ]
      }
    end

    def evaluate_arm(raw_arm, target_ids:, target_meta_by_id:)
      unless raw_arm.is_a?(Hash)
        raise InvalidInput, "each arm must be an object"
      end

      arm = stringify(raw_arm)
      arm_id = normalize_arm_id(arm["arm_id"])
      declared_not_run = %w[not_run blocked unmeasured not_executed skipped].include?(arm["status"].to_s.downcase) ||
                         arm["measured"] == false
      rows = arm["target_results"] || arm["results"] || []
      unless rows.is_a?(Array)
        raise InvalidInput, "arm #{arm_id}: target_results must be an array"
      end

      if rows.empty? || declared_not_run
        count_targets = target_ids ? target_ids.length : 0
        return not_run_arm_summary(
          arm_id: arm_id,
          arm: arm,
          target_count: count_targets,
          targets_known: !target_ids.nil?,
          reason: arm["reason"] || "no_measured_target_results"
        )
      end

      evaluate_measured_arm(arm_id, arm, rows, target_ids, target_meta_by_id)
    end

    def not_run_arm_summary(arm_id:, arm:, target_count:, targets_known:, reason:)
      {
        "arm_id" => arm_id,
        "status" => "not_run",
        "measured" => false,
        "not_run" => true,
        "reason" => reason.to_s,
        "target_count" => targets_known ? target_count : 0,
        "target_count_known" => targets_known,
        "counts" => {
          "tp" => 0, "fp" => 0, "fn" => 0, "tn" => 0,
          "unknown" => 0, "not_run" => target_count, "out_of_scope" => 0
        },
        "counts_meaning" => "not_run_placeholder_zeros",
        "precision" => nil,
        "precision_ci95" => wilson_ci95(0, 0),
        "recall_decided" => nil,
        "recall_ci95" => wilson_ci95(0, 0),
        "detection_rate_all_positives" => nil,
        "detection_rate_all_positives_ci95" => wilson_ci95(0, 0),
        "control_fpr_decided" => nil,
        "control_fpr_ci95" => wilson_ci95(0, 0),
        "balanced_accuracy" => nil,
        "unknown_by_class" => {},
        "verification_adjudicated_positives" => {
          "flagged_positives" => 0,
          "confirmed_true_positives" => 0,
          "confirmed_false_positives" => 0,
          "partial_matches" => 0,
          "unreviewed" => 0,
          "invalid_adjudications" => 0,
          "denominator" => 0,
          "fpr_among_positives" => nil,
          "fpr_ci95" => wilson_ci95(0, 0)
        },
        "warning_unit" => {
          "measured" => false,
          "total_warnings" => 0,
          "warning_counts" => { "tp" => 0, "fp" => 0, "unrelated" => 0, "unknown" => 0, "unclassified" => 0 },
          "warning_precision" => nil,
          "warning_false_positive_rate" => nil,
          "max_warnings_on_single_target" => 0
        },
        "flagged_target_count" => 0,
        "cost" => { "status" => "not_run", "total_usd" => nil, "per_target_usd" => nil },
        "cost_usd_per_target" => nil,
        "median_seconds_per_target" => nil
      }
    end

    def evaluate_measured_arm(arm_id, arm, rows, target_ids, target_meta_by_id)
      results = rows.each_with_index.map do |raw_row, idx|
        unless raw_row.is_a?(Hash)
          raise InvalidInput, "arm #{arm_id}: target_results[#{idx}] must be an object"
        end

        row = stringify(raw_row)
        tid = (row["target_id"] || row["id"]).to_s.strip
        raise InvalidInput, "arm #{arm_id}: target_results[#{idx}] missing target_id" if tid.empty?

        meta = target_meta_by_id[tid] || {}
        truth_raw = row["ground_truth"] || meta["ground_truth"] || "unknown"
        truth = normalize_truth(truth_raw)
        outcome = normalize_outcome(row["outcome"] || row["result"] || row["status"])
        defect_class = (row["defect_class"] || meta["defect_class"] || "unclassified").to_s
        if defect_class.strip.empty?
          defect_class = "unclassified"
        end
        bucket = classify_bucket(truth, outcome, arm_id, tid)
        warnings = row.key?("warnings") ? row["warnings"] : row["warning_count"]
        {
          "target_id" => tid,
          "truth" => truth,
          "outcome" => outcome,
          "bucket" => bucket,
          "defect_class" => defect_class,
          "warnings" => warnings,
          "verification_adjudication" => row["verification_adjudication"] || row["adjudication"],
          "source_sha256" => row["source_sha256"] || meta["source_sha256"]
        }
      end

      result_ids = results.map { |r| r["target_id"] }.sort
      duplicate_ids = results.group_by { |r| r["target_id"] }.select { |_id, list| list.length > 1 }.keys
      unless duplicate_ids.empty?
        raise InvalidInput, "arm #{arm_id}: duplicate target ids #{duplicate_ids.join(', ')}"
      end
      if target_ids && result_ids != target_ids
        missing = target_ids - result_ids
        extra = result_ids - target_ids
        raise InvalidInput,
              "arm #{arm_id}: same-target coverage violated (missing=#{missing.join(',')}, extra=#{extra.join(',')})"
      end

      counts = { "tp" => 0, "fp" => 0, "fn" => 0, "tn" => 0, "unknown" => 0, "not_run" => 0, "out_of_scope" => 0 }
      results.each { |r| counts[r["bucket"]] += 1 }

      class_totals = Hash.new(0)
      class_unknowns = Hash.new(0)
      results.each do |r|
        class_totals[r["defect_class"]] += 1
        class_unknowns[r["defect_class"]] += 1 if r["bucket"] == "unknown"
      end
      unknown_by_class = class_totals.keys.sort.to_h do |klass|
        unknown = class_unknowns[klass]
        total = class_totals[klass]
        [
          klass,
          {
            "unknown" => unknown,
            "targets" => total,
            "unknown_rate" => ratio(unknown, total)
          }
        ]
      end

      tp = counts["tp"]
      fp = counts["fp"]
      fn = counts["fn"]
      tn = counts["tn"]
      unknown = counts["unknown"]
      not_run = counts["not_run"]
      out_of_scope = counts["out_of_scope"]
      target_count = results.length
      defect_targets = results.count { |r| r["truth"] == "defect" }
      normal_targets = results.count { |r| r["truth"] == "normal" }
      decided_controls = fp + tn
      precision_denominator = tp + fp
      recall_denominator = tp + fn
      precision = ratio(tp, precision_denominator)
      recall = ratio(tp, recall_denominator)
      detection_all = ratio(tp, defect_targets)
      control_fpr = ratio(fp, decided_controls)
      tnr = ratio(tn, decided_controls)
      balanced_accuracy = (recall && tnr) ? ((recall + tnr) / 2.0).round(6) : nil

      flagged = results.select { |r| %w[tp fp unknown].include?(r["bucket"]) && %w[detected false_positive].include?(r["outcome"]) }
      verification = verification_positive_summary(flagged)
      warning_summary = warning_unit_summary(results)
      cost_summary = cost_summary(arm, target_count)
      mean_seconds = numeric_or_nil(arm["median_seconds_per_target"])

      {
        "arm_id" => arm_id,
        "status" => "measured",
        "measured" => true,
        "not_run" => false,
        "target_count" => target_count,
        "counts" => counts,
        "counts_meaning" => "measured_counts",
        "denominators" => {
          "targets" => target_count,
          "defect_targets" => defect_targets,
          "normal_controls" => normal_targets,
          "precision" => precision_denominator,
          "recall_decided" => recall_denominator,
          "decided_controls" => decided_controls,
          "unknown" => target_count,
          "not_run" => target_count
        },
        "precision" => precision,
        "precision_denominator" => precision_denominator,
        "precision_ci95" => wilson_ci95(tp, precision_denominator),
        "recall_decided" => recall,
        "recall_denominator" => recall_denominator,
        "recall_ci95" => wilson_ci95(tp, recall_denominator),
        "detection_rate_all_positives" => detection_all,
        "detection_rate_all_positives_denominator" => defect_targets,
        "detection_rate_all_positives_ci95" => wilson_ci95(tp, defect_targets),
        "control_fpr_decided" => control_fpr,
        "control_fpr_ci95" => wilson_ci95(fp, decided_controls),
        "true_negative_rate_decided" => tnr,
        "balanced_accuracy" => balanced_accuracy,
        "unknown_rate" => ratio(unknown, target_count),
        "not_run_rate" => ratio(not_run, target_count),
        "out_of_scope" => out_of_scope,
        "unknown_by_class" => unknown_by_class,
        "verification_adjudicated_positives" => verification,
        "warning_unit" => warning_summary,
        "flagged_target_count" => flagged.length,
        "cost" => cost_summary,
        "cost_usd_per_target" => cost_summary["per_target_usd"],
        "median_seconds_per_target" => mean_seconds,
        "_outcome_by_target" => results.to_h { |r| [r["target_id"], { "outcome" => r["outcome"], "bucket" => r["bucket"] }] },
        "_target_ids" => result_ids
      }
    end

    def classify_bucket(truth, outcome, arm_id, target_id)
      return "out_of_scope" if truth == "out_of_scope" || outcome == "out_of_scope"
      return "not_run" if outcome == "not_run"
      return "unknown" if truth == "unknown" || outcome == "unknown"

      case truth
      when "defect"
        case outcome
        when "detected" then "tp"
        when "missed" then "fn"
        else
          raise InvalidInput,
                "arm #{arm_id}: outcome #{outcome.inspect} incompatible with defect target #{target_id}"
        end
      when "normal"
        case outcome
        when "detected", "false_positive" then "fp"
        when "missed", "true_negative" then "tn"
        else
          raise InvalidInput,
                "arm #{arm_id}: outcome #{outcome.inspect} incompatible with normal target #{target_id}"
        end
      else
        "unknown"
      end
    end

    def verification_positive_summary(flagged_results)
      confirmed_tp = 0
      confirmed_fp = 0
      partial = 0
      unreviewed = 0
      invalid = 0

      flagged_results.each do |result|
        record = result["verification_adjudication"]
        if record.nil?
          unreviewed += 1
          next
        end
        begin
          validated = Gap47G33Adjudication.validate_record!(record)
          expected = { "target_id" => result["target_id"] }
          expected["source_sha256"] = result["source_sha256"] if result["source_sha256"]
          Gap47G33Adjudication.validate_binding!(validated, expected: expected)
        rescue Gap47G33Adjudication::InvalidAdjudication
          invalid += 1
          next
        end

        case validated["verdict"]
        when "exact_root_cause_match"
          confirmed_tp += 1
        when "unrelated_warning", "false_positive"
          confirmed_fp += 1
        when "partial_match"
          partial += 1
        else
          unreviewed += 1
        end
      end

      denominator = confirmed_tp + confirmed_fp
      {
        "flagged_positives" => flagged_results.length,
        "confirmed_true_positives" => confirmed_tp,
        "confirmed_false_positives" => confirmed_fp,
        "partial_matches" => partial,
        "unreviewed" => unreviewed,
        "invalid_adjudications" => invalid,
        "denominator" => denominator,
        "fpr_among_positives" => ratio(confirmed_fp, denominator),
        "fpr_ci95" => wilson_ci95(confirmed_fp, denominator)
      }
    end

    def warning_unit_summary(results)
      total_warnings = 0
      max_on_target = 0
      counts = { "tp" => 0, "fp" => 0, "unrelated" => 0, "unknown" => 0, "unclassified" => 0 }
      measured = false

      results.each do |result|
        warnings = result["warnings"]
        next if warnings.nil?

        measured = true
        per_target = 0
        case warnings
        when Integer
          raise InvalidInput, "warnings count must be non-negative" if warnings.negative?

          per_target = warnings
          counts["unclassified"] += warnings
        when Array
          per_target = warnings.length
          warnings.each do |warning|
            classification =
              if warning.is_a?(Hash)
                w = stringify(warning)
                (w["classification"] || w["verdict"] || w["outcome"]).to_s.strip.downcase
              else
                warning.to_s.strip.downcase
              end
            case classification
            when "tp", "true_positive", "detected", "exact_root_cause_match"
              counts["tp"] += 1
            when "fp", "false_positive", "flagged", "unrelated_warning"
              counts["fp"] += 1
            when "unrelated"
              counts["unrelated"] += 1
            when "unknown", ""
              counts["unknown"] += 1
            else
              counts["unclassified"] += 1
            end
          end
        else
          raise InvalidInput, "warnings must be an integer count or array"
        end

        total_warnings += per_target
        max_on_target = [max_on_target, per_target].max
      end

      classified_total = counts["tp"] + counts["fp"] + counts["unrelated"] + counts["unknown"] + counts["unclassified"]
      warning_precision = ratio(counts["tp"], counts["tp"] + counts["fp"] + counts["unrelated"])
      warning_fp_rate = measured && total_warnings.positive? ? ratio(counts["fp"], total_warnings) : (measured ? 0.0 : nil)

      {
        "measured" => measured,
        "total_warnings" => total_warnings,
        "warning_counts" => counts,
        "classified_warning_count" => classified_total,
        "warning_precision" => warning_precision,
        "warning_false_positive_rate" => warning_fp_rate,
        "max_warnings_on_single_target" => max_on_target,
        "note" => "warning-unit counts are separate from target-unit TP/FP/FN/TN"
      }
    end

    def cost_summary(arm, target_count)
      total = numeric_or_nil(arm["cost_usd"])
      per_target = numeric_or_nil(arm["cost_usd_per_target"])
      if total.nil? && !per_target.nil?
        total = (per_target * target_count).round(9)
      elsif !total.nil? && per_target.nil? && target_count.positive?
        per_target = (total / target_count.to_f).round(9)
      end
      status = total.nil? ? "not_reported" : "reported"
      {
        "status" => status,
        "total_usd" => total,
        "per_target_usd" => per_target
      }
    end

    def numeric_or_nil(value)
      return nil if value.nil?
      return value.to_f if value.is_a?(Numeric)

      nil
    end

    def paired_incremental(evaluated_arms, target_ids: nil)
      pairs = []
      arm_ids = evaluated_arms.map { |arm| arm["arm_id"] }
      arm_ids.combination(2).each do |arm_a_id, arm_b_id|
        arm_a = evaluated_arms.find { |arm| arm["arm_id"] == arm_a_id }
        arm_b = evaluated_arms.find { |arm| arm["arm_id"] == arm_b_id }
        if !arm_a["measured"] || !arm_b["measured"]
          pairs << {
            "arm_a" => arm_a_id,
            "arm_b" => arm_b_id,
            "status" => "not_run",
            "reason" => "one_or_both_arms_not_run",
            "a_incremental_detections" => nil,
            "a_incremental_misses" => nil,
            "a_only_tp_target_ids" => [],
            "b_only_tp_target_ids" => []
          }
          next
        end

        common_ids = (arm_a["_target_ids"] & arm_b["_target_ids"]).sort
        if target_ids && common_ids != target_ids.sort
          raise InvalidInput, "paired comparison target sets differ for #{arm_a_id} vs #{arm_b_id}"
        end

        a_by = arm_a["_outcome_by_target"]
        b_by = arm_b["_outcome_by_target"]
        a_only_tp = []
        b_only_tp = []
        both_tp = []
        common_ids.each do |tid|
          a_tp = a_by[tid]["bucket"] == "tp"
          b_tp = b_by[tid]["bucket"] == "tp"
          a_only_tp << tid if a_tp && !b_tp
          b_only_tp << tid if b_tp && !a_tp
          both_tp << tid if a_tp && b_tp
        end
        pairs << {
          "arm_a" => arm_a_id,
          "arm_b" => arm_b_id,
          "status" => "measured",
          "a_incremental_detections" => a_only_tp.length,
          "a_incremental_misses" => b_only_tp.length,
          "b_incremental_detections" => b_only_tp.length,
          "b_incremental_misses" => a_only_tp.length,
          "a_only_tp_target_ids" => a_only_tp.sort,
          "b_only_tp_target_ids" => b_only_tp.sort,
          "both_tp_target_ids" => both_tp.sort,
          "net_additional_detections_for_a" => a_only_tp.length - b_only_tp.length
        }
      end

      {
        "policy" => "Paired target-unit comparison: incremental detections/misses are paired on identical targets; not_run arms yield nil counts rather than fabricated zero increments.",
        "pairs" => pairs
      }
    end

    def assess_supremacy(arms_by_id, plan_validation_result, target_ids: nil)
      reasons = []
      unless plan_validation_result["valid"]
        reasons << "missing_or_invalid_preregistered_fp_budget"
      end

      missing_measured = (REQUIRED_ARMS + [COMBINED_ARM]).uniq.reject do |arm_id|
        arms_by_id[arm_id] && arms_by_id[arm_id]["measured"]
      end
      unless missing_measured.empty?
        reasons << "required_arms_not_run:#{missing_measured.join(',')}"
      end

      combined = arms_by_id[COMBINED_ARM]
      if combined && combined["measured"]
        if plan_validation_result["valid"]
          limits = plan_validation_result["budget_limits"]
          fpr = combined["control_fpr_decided"]
          if fpr.nil?
            reasons << "combined_control_fpr_not_measurable_zero_denominator"
          elsif fpr > limits["max_false_positive_target_rate"].to_f
            reasons << "combined_exceeds_fp_budget_target_unit"
          end

          warning_rate = combined.dig("warning_unit", "warning_false_positive_rate")
          if warning_rate.nil?
            reasons << "combined_warning_fp_rate_not_measured"
          elsif warning_rate > limits["max_false_positive_warning_rate"].to_f
            reasons << "combined_exceeds_fp_budget_warning_unit"
          end

          max_warnings = combined.dig("warning_unit", "max_warnings_on_single_target").to_i
          if max_warnings > limits["max_warnings_per_target"].to_i
            reasons << "combined_exceeds_max_warnings_per_target"
          end

          cost = combined.dig("cost", "per_target_usd")
          if cost.nil?
            reasons << "combined_cost_not_reported"
          elsif cost > limits["cost_ceiling_usd_per_target"].to_f
            reasons << "combined_exceeds_cost_budget"
          end

          seconds = combined["median_seconds_per_target"]
          if seconds.nil?
            reasons << "combined_runtime_not_reported"
          elsif seconds > limits["wall_time_ceiling_seconds_per_target"].to_f
            reasons << "combined_exceeds_wall_time_budget"
          end
        end

        STANDALONE_ARMS.each do |standalone_id|
          standalone = arms_by_id[standalone_id]
          next unless standalone && standalone["measured"]

          combined_tp = combined.dig("counts", "tp").to_i
          standalone_tp = standalone.dig("counts", "tp").to_i
          combined_fp = combined.dig("counts", "fp").to_i
          standalone_fp = standalone.dig("counts", "fp").to_i
          if combined_tp <= standalone_tp
            reasons << "combined_does_not_beat_#{standalone_id}_on_target_tp"
          end
          if combined_fp > standalone_fp
            reasons << "combined_has_more_target_fp_than_#{standalone_id}"
          end
        end
      end

      allowed = reasons.empty?
      {
        "supremacy_claim_allowed" => allowed,
        "status" => allowed ? "allowed_by_local_preregistered_rule" : "refused",
        "superior_to_both_standalone" => allowed,
        "reasons" => reasons.uniq,
        "rule" => "requires_valid_locked_preregistered_fp_budget; all required arms measured; combined within target/warning/cost/runtime budget; combined strict TP gain and no extra FP vs both ai_only and verification_only",
        "target_count" => target_ids ? target_ids.length : nil,
        "note" => "Refusal is fail-closed; no external superiority claim is made from not_run or unregistered evidence."
      }
    end
  end
end
