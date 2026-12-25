# frozen_string_literal: true

require "digest"
require "json"
require "time"

module RailsFormal
  # Issue #43 GAP.43.1/GAP.43.2 + RF43.W1-W3: human/AI/formal-spec five-arm
  # study protocol and aggregation engine.
  #
  # The module defines the five arms, preregistered controls, outcome
  # definitions, and computes per-arm outcomes from raw neutral human data.
  # It never promotes synthetic data or AI-only runs to human measurements:
  # such inputs are rejected with an explicit reason. When no human study has
  # been executed, callers must use `unverified_report` and report
  # `unverified` / `human_study_not_run` rather than claiming results or target
  # failure.
  module Gap43FiveArmStudy
    SCHEMA_VERSION = 1
    ISSUE_ID = 43
    PROTOCOL_KIND = "rails_formal_gap43_preregistered_protocol"
    DATASET_KIND = "rails_formal_gap43_five_arm_study_dataset"
    REPORT_KIND = "rails_formal_gap43_five_arm_study_report"
    PROTOCOL_VERSION = "gap43-five-arm-protocol-v1"

    ARMS = %w[
      code_only
      code_plus_docs
      code_plus_ai
      code_plus_formal
      code_plus_ai_plus_formal
    ].freeze
    CONTROL_AI_ARM = "code_plus_ai"
    PRIMARY_ARM = "code_plus_ai_plus_formal"
    PRIMARY_COMPARISON = [CONTROL_AI_ARM, PRIMARY_ARM].freeze
    SECONDARY_COMPARISONS = [
      %w[code_only code_plus_docs],
      %w[code_only code_plus_formal]
    ].freeze

    TARGET_TIME_REDUCTION_PERCENT = 30.0
    TARGET_IMPACT_GAIN_POINTS = 15.0

    DATA_ORIGIN_HUMAN = "human_independent"
    REJECTED_DATA_ORIGINS = %w[synthetic ai_only ai_alone simulated mock].freeze
    TASK_KINDS = %w[comprehension impact_prediction incident change].freeze
    OUTCOME_IDS = %w[
      comprehension_accuracy
      change_impact_prediction_accuracy
      comprehension_time_seconds
      incident_investigation_time_seconds
      incorrect_modification_rate
    ].freeze

    NON_CLAIM_FLAGS = %w[
      proof_count_is_comprehension
      loc_is_comprehension
      document_count_is_comprehension
      synthetic_data_is_human_measurement
      ai_only_is_human_measurement
    ].freeze
    FORBIDDEN_OVERCLAIM_KEYS = (
      NON_CLAIM_FLAGS + %w[
        human_study_complete
        defect_free
        language_wide_equivalence
      ]
    ).freeze

    DIRECT_IDENTIFIER_KEYS = %w[name real_name email employee_id student_id].freeze
    HASH_PATTERN = /\A[0-9a-f]{64}\z/i
    COMMIT_PATTERN = /\A[0-9a-f]{7,40}\z/i
    MAX_EVIDENCE_AGE_DAYS = 90

    class CheckError < StandardError
      attr_reader :reason

      def initialize(reason, detail)
        @reason = reason
        super(detail)
      end
    end

    module_function

    # ---- Canonical JSON / digest helpers ------------------------------------------------

    def canonical_value(value)
      case value
      when Hash
        value.keys.sort_by(&:to_s).to_h { |key| [key.to_s, canonical_value(value[key])] }
      when Array
        value.map { |item| canonical_value(item) }
      else
        value
      end
    end

    def canonical_json(value)
      JSON.generate(canonical_value(value))
    end

    def digest_json(value)
      Digest::SHA256.hexdigest(canonical_json(value))
    end

    def parse_time(value)
      return nil if value.nil? || value.to_s.strip.empty?

      Time.iso8601(value.to_s).utc
    rescue ArgumentError
      nil
    end

    def round6(value)
      return nil if value.nil?

      value.to_f.round(6)
    end

    # ---- Preregistered protocol ---------------------------------------------------------

    def outcome_definitions
      {
        "comprehension_accuracy" => {
          "definition" => "業務振る舞いの理解正答率: 認可判断・業務ルール理解課題の正答率（正解数/実施数、パーセント）",
          "unit" => "percent_correct",
          "higher_is_better" => true,
          "denominator" => "comprehension trials with independent oracle scoring"
        },
        "change_impact_prediction_accuracy" => {
          "definition" => "変更影響予測正答率: 変更課題で影響を受ける振る舞い・テスト・依存の予測正答率",
          "unit" => "percent_correct",
          "higher_is_better" => true,
          "denominator" => "impact_prediction trials scored against pre-authored change set"
        },
        "comprehension_time_seconds" => {
          "definition" => "理解所要時間: 理解課題の中央値（秒）。正答・誤答および中断を分離して記録する",
          "unit" => "seconds_median",
          "higher_is_better" => false,
          "denominator" => "comprehension trials with positive duration_seconds"
        },
        "incident_investigation_time_seconds" => {
          "definition" => "障害調査時間: 根本原因特定課題の中央値（秒）",
          "unit" => "seconds_median",
          "higher_is_better" => false,
          "denominator" => "incident trials with positive duration_seconds"
        },
        "incorrect_modification_rate" => {
          "definition" => "誤修正率: 初見の変更課題で誤った変更を行った割合（誤修正数/変更課題数）",
          "unit" => "percent",
          "higher_is_better" => false,
          "denominator" => "change trials"
        }
      }
    end

    def non_claims
      NON_CLAIM_FLAGS.to_h { |flag| [flag, false] }.merge(
        "scope_note" => "LOC、文書数、証明数、合成データ、AI単独試行を人間の理解度や #50 目標達成の代理にしない"
      )
    end

    def default_protocol
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => PROTOCOL_KIND,
        "protocol_version" => PROTOCOL_VERSION,
        "issue_id" => ISSUE_ID,
        "preregistered_at" => "2026-12-15T00:00:00Z",
        "arms" => [
          { "id" => "code_only", "materials" => "コードのみ", "ai_enabled" => false, "formal_spec_enabled" => false, "docs_enabled" => false },
          { "id" => "code_plus_docs", "materials" => "コード+短い仕様/RSpecドキュメント", "ai_enabled" => false, "formal_spec_enabled" => false, "docs_enabled" => true },
          { "id" => "code_plus_ai", "materials" => "コード+同一AI", "ai_enabled" => true, "formal_spec_enabled" => false, "docs_enabled" => false },
          { "id" => "code_plus_formal", "materials" => "コード+形式仕様ビュー+evidence graph", "ai_enabled" => false, "formal_spec_enabled" => true, "docs_enabled" => false },
          { "id" => "code_plus_ai_plus_formal", "materials" => "コード+同一AI+形式仕様ビュー+evidence graph", "ai_enabled" => true, "formal_spec_enabled" => true, "docs_enabled" => false }
        ],
        "primary_comparison" => {
          "control_arm" => CONTROL_AI_ARM,
          "treatment_arm" => PRIMARY_ARM,
          "same_model_and_budget" => true,
          "metric" => "change_impact_prediction_accuracy_gain_points",
          "note" => "主比較はAIありの2群。AIなし条件は副次比較として報告する"
        },
        "secondary_comparisons" => SECONDARY_COMPARISONS.map { |pair| { "control_arm" => pair[0], "treatment_arm" => pair[1] } },
        "outcomes" => outcome_definitions,
        "assignment" => {
          "design" => "between_subject_randomized_with_counterbalanced_task_order",
          "unit" => "independent_participant_assigned_to_one_arm",
          "order_effect_control" => "counterbalanced task sequences with washout and recorded sequence code",
          "prior_knowledge_control" => "stratified randomization by pre-study experience survey and prior Rails/formal-methods familiarity",
          "scoring_blinding" => "anonymous scoring by two independent raters with third-party adjudication"
        },
        "sample_size" => {
          "planned_participants_per_arm" => 24,
          "planned_total_participants" => 120,
          "alpha" => 0.05,
          "power" => 0.80,
          "effect_size_basis" => "powered for a 10 percentage-point impact-prediction difference and 20% comprehension-time difference using pilot variance; locked before first session",
          "attrition_allowance_percent" => 15.0
        },
        "ai_controls" => {
          "model_id" => "same_pinned_model_for_both_ai_arms",
          "model_version_policy" => "fixed before first session and logged per session",
          "budget_policy" => "identical token and wall-clock budget across both AI arms",
          "holdout_separation" => "held-out tasks never shared between arms or used for model tuning"
        },
        "scoring" => {
          "independent_oracle" => "authorization business-behavior oracle authored before data collection; proof count and LOC are not proxies",
          "rubric" => "binary correctness per task with pre-declared critical error list; impact prediction compared to pre-authored change set",
          "scorers" => 2,
          "adjudication" => "third independent reviewer resolves scoring disagreements",
          "negative_results" => "unmet targets, accuracy declines, attrition, and wrong answers are reported together"
        },
        "privacy" => {
          "anonymous_aggregation" => true,
          "direct_identifiers" => "forbidden; participant ids are pseudonymous codes only",
          "consent_and_withdrawal" => "recorded separately from outcome data; withdrawn participants are excluded and counted as attrition"
        },
        "human_execution" => {
          "status" => "not_run",
          "note" => "Protocol and engine only. Independent human measurement is required; synthetic or AI-only runs cannot substitute."
        },
        "non_claims" => non_claims
      }
    end

    def validate_protocol!(protocol)
      raise CheckError.new("invalid_protocol", "protocol must be a Hash") unless protocol.is_a?(Hash)

      arms = protocol["arms"]
      arm_ids = if arms.is_a?(Array)
                  arms.map { |entry| entry.is_a?(Hash) ? entry["id"] : nil }
                else
                  []
                end
      unless arm_ids.sort == ARMS.sort
        raise CheckError.new("invalid_protocol", "protocol must declare exactly the five arms")
      end

      primary = protocol["primary_comparison"]
      unless primary.is_a?(Hash) &&
             primary["control_arm"] == CONTROL_AI_ARM &&
             primary["treatment_arm"] == PRIMARY_ARM
        raise CheckError.new("invalid_protocol", "primary comparison must be code_plus_ai vs code_plus_ai_plus_formal")
      end
      unless primary["same_model_and_budget"] == true
        raise CheckError.new("invalid_protocol", "AI arms must share model version and budget")
      end

      outcomes = protocol["outcomes"]
      raise CheckError.new("invalid_protocol", "outcomes must be defined") unless outcomes.is_a?(Hash)

      OUTCOME_IDS.each do |outcome_id|
        entry = outcomes[outcome_id]
        unless entry.is_a?(Hash) && !entry["definition"].to_s.strip.empty?
          raise CheckError.new("invalid_protocol", "missing outcome definition: #{outcome_id}")
        end
      end

      %w[assignment sample_size ai_controls scoring privacy human_execution].each do |section|
        value = protocol[section]
        unless value.is_a?(Hash) && !value.empty?
          raise CheckError.new("invalid_protocol", "missing preregistration section: #{section}")
        end
      end

      true
    end

    # ---- Honest unverified report -------------------------------------------------------

    def unverified_report(protocol: default_protocol)
      validate_protocol!(protocol)
      report = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "issue_id" => ISSUE_ID,
        "status" => "unverified",
        "reason" => "human_study_not_run",
        "human_study_status" => "not_run",
        "human_measurement" => false,
        "protocol_version" => protocol["protocol_version"],
        "protocol_sha256" => digest_json(protocol),
        "planned_arms" => ARMS,
        "primary_comparison" => protocol["primary_comparison"],
        "outcomes" => protocol["outcomes"],
        "gap_50_target_alignment" => {
          "target_time_reduction_percent" => TARGET_TIME_REDUCTION_PERCENT,
          "target_impact_prediction_gain_points" => TARGET_IMPACT_GAIN_POINTS,
          "observed_time_reduction_percent" => nil,
          "observed_impact_prediction_gain_points" => nil,
          "time_target_met" => nil,
          "impact_target_met" => nil,
          "status" => "not_measured",
          "note" => "人間実験未実施は #50 目標未達とは区別し not_measured として報告する"
        },
        "unmeasured" => {
          "comprehension_accuracy" => true,
          "change_impact_prediction_accuracy" => true,
          "comprehension_time_seconds" => true,
          "incident_investigation_time_seconds" => true,
          "incorrect_modification_rate" => true
        },
        "non_claims" => non_claims,
        "scope_note" => "独立参加者による人間実測は未実施。プロトコルと評価エンジンのみが存在し、結果は主張しない。"
      }
      finalize_report(report)
    end

    # ---- Evaluation of supplied raw human data ------------------------------------------

    def rejection(reason, detail)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "issue_id" => ISSUE_ID,
        "status" => "rejected",
        "reason" => reason,
        "detail" => detail,
        "human_measurement" => false,
        "non_claims" => non_claims
      }
    end

    def ai_origin?(origin)
      text = origin.to_s.downcase
      text.include?("ai") || text.include?("model_alone")
    end

    def evaluate(dataset, protocol: default_protocol, now: Time.now.utc, max_age_days: MAX_EVIDENCE_AGE_DAYS)
      validate_protocol!(protocol)
      return rejection("invalid_dataset", "dataset must be a JSON object") unless dataset.is_a?(Hash)

      claims = dataset["claims"]
      if claims.is_a?(Hash) && claims.any? { |key, value| FORBIDDEN_OVERCLAIM_KEYS.include?(key.to_s) && value }
        return rejection("overclaim_not_allowed", "claims treat proxies, synthetic data, or AI-only runs as human comprehension")
      end

      origin = dataset["data_origin"].to_s
      return rejection("invalid_data_origin", "data_origin is required") if origin.empty?

      unless origin == DATA_ORIGIN_HUMAN
        reason = ai_origin?(origin) ? "ai_only_not_human_measurement" : "synthetic_data_not_human_measurement"
        return rejection(reason, "data_origin=#{origin} cannot be promoted to human study results")
      end
      unless dataset["human_measurement"] == true
        return rejection("not_human_measurement", "human_measurement must be true for human study results")
      end

      return rejection("invalid_schema_version", "schema_version mismatch") unless dataset["schema_version"] == SCHEMA_VERSION
      return rejection("invalid_kind", "dataset kind mismatch") unless dataset["kind"] == DATASET_KIND
      return rejection("invalid_issue_id", "issue_id mismatch") unless dataset["issue_id"] == ISSUE_ID

      unless dataset["protocol_version"] == protocol["protocol_version"]
        return rejection("stale_protocol_version", "protocol_version does not match the preregistered protocol")
      end
      unless dataset["protocol_sha256"] == digest_json(protocol)
        return rejection("protocol_digest_mismatch", "protocol_sha256 does not match the preregistered protocol")
      end

      unless dataset["artifact_sha256"].to_s.match?(HASH_PATTERN)
        return rejection("missing_or_invalid_artifact_sha256", "artifact_sha256 must be a 64-hex digest")
      end
      unless dataset["commit"].to_s.match?(COMMIT_PATTERN)
        return rejection("missing_or_invalid_commit", "commit must be a 7-40 hex SHA")
      end
      return rejection("non_anonymous_data", "anonymous must be true") unless dataset["anonymous"] == true

      observed = parse_time(dataset["observed_at"])
      return rejection("invalid_observed_at", "observed_at must be ISO8601") if observed.nil?
      return rejection("observed_at_in_future", "observed_at is in the future") if observed > now + 86_400

      if (now - observed) > (max_age_days * 86_400)
        return rejection("stale_evidence", "observed_at exceeds max_age_days=#{max_age_days}")
      end

      participants = dataset["participants"]
      trials = dataset["trials"]
      unless participants.is_a?(Array) && trials.is_a?(Array)
        return rejection("invalid_dataset", "participants and trials must be arrays")
      end

      nested_origins = (participants + trials).filter_map do |record|
        next nil unless record.is_a?(Hash)

        if record["synthetic"] == true
          "synthetic"
        elsif REJECTED_DATA_ORIGINS.include?(record["origin"].to_s)
          record["origin"].to_s
        end
      end
      unless nested_origins.empty?
        reason = nested_origins.any? { |item| ai_origin?(item) } ? "ai_only_not_human_measurement" : "synthetic_data_not_human_measurement"
        return rejection(reason, "synthetic/AI-only records mixed into human measurement data are rejected")
      end

      participant_arms = {}
      participants.each do |entry|
        return rejection("invalid_dataset", "participant record must be an object") unless entry.is_a?(Hash)

        participant_id = entry["id"]
        arm = entry["arm"]
        if participant_id.to_s.strip.empty? || !ARMS.include?(arm)
          return rejection("invalid_dataset", "participant id and valid arm are required")
        end
        if participant_arms.key?(participant_id)
          return rejection("duplicate_participant_id", "duplicate participant id: #{participant_id}")
        end
        if DIRECT_IDENTIFIER_KEYS.any? { |key| entry.key?(key) }
          return rejection("direct_identifier_present", "participant record contains a direct identifier key")
        end

        participant_arms[participant_id] = arm
      end

      trial_ids = {}
      trials.each do |entry|
        return rejection("invalid_dataset", "trial record must be an object") unless entry.is_a?(Hash)

        trial_id = entry["id"]
        participant_id = entry["participant_id"]
        arm = entry["arm"]
        task_kind = entry["task_kind"]
        if trial_id.to_s.strip.empty? || participant_id.to_s.strip.empty? ||
           !ARMS.include?(arm) || !TASK_KINDS.include?(task_kind)
          return rejection("invalid_dataset", "trial id, participant_id, valid arm, and task_kind are required")
        end
        if trial_ids.key?(trial_id)
          return rejection("duplicate_trial_id", "duplicate trial id: #{trial_id}")
        end
        unless participant_arms.key?(participant_id)
          return rejection("unknown_participant", "trial references unknown participant: #{participant_id}")
        end
        unless participant_arms[participant_id] == arm
          return rejection("trial_arm_mismatch", "trial arm does not match participant arm for #{trial_id}")
        end

        trial_ids[trial_id] = true

        if %w[comprehension impact_prediction change].include?(task_kind) &&
           ![true, false].include?(entry["correct"])
          return rejection("invalid_trial", "correct boolean required for #{task_kind} trial #{trial_id}")
        end
        if %w[comprehension incident].include?(task_kind)
          duration = entry["duration_seconds"]
          unless duration.is_a?(Numeric) && duration.positive?
            return rejection("invalid_trial", "positive duration_seconds required for #{task_kind} trial #{trial_id}")
          end
        end
      end

      summaries = {}
      arm_raw = {}
      ARMS.each do |arm|
        arm_participants = participants.select { |entry| entry["arm"] == arm }
        active_ids = arm_participants.reject { |entry| entry["withdrawn"] == true }.map { |entry| entry["id"] }
        arm_trials = trials.select { |entry| active_ids.include?(entry["participant_id"]) }

        comprehension = arm_trials.select { |entry| entry["task_kind"] == "comprehension" }
        impact = arm_trials.select { |entry| entry["task_kind"] == "impact_prediction" }
        incident = arm_trials.select { |entry| entry["task_kind"] == "incident" }
        change = arm_trials.select { |entry| entry["task_kind"] == "change" }

        comprehension_durations = comprehension.map { |entry| entry["duration_seconds"].to_f }
        incident_durations = incident.map { |entry| entry["duration_seconds"].to_f }
        comprehension_correct = comprehension.count { |entry| entry["correct"] == true }
        impact_correct = impact.count { |entry| entry["correct"] == true }
        change_wrong = change.count do |entry|
          entry["incorrect_modification"] == true ||
            (entry["incorrect_modification"].nil? && entry["correct"] == false)
        end

        summaries[arm] = {
          "arm" => arm,
          "participant_count" => active_ids.length,
          "attrition_count" => arm_participants.count { |entry| entry["withdrawn"] == true },
          "comprehension_trial_count" => comprehension.length,
          "comprehension_correct_count" => comprehension_correct,
          "comprehension_wrong_count" => comprehension.length - comprehension_correct,
          "comprehension_accuracy_percent" => percentage(comprehension_correct, comprehension.length),
          "comprehension_accuracy_ci95" => wilson_interval_percent(comprehension_correct, comprehension.length),
          "comprehension_time_median_seconds" => round6(median(comprehension_durations)),
          "comprehension_time_stddev_seconds" => round6(standard_deviation(comprehension_durations)),
          "impact_prediction_trial_count" => impact.length,
          "impact_prediction_correct_count" => impact_correct,
          "impact_prediction_wrong_count" => impact.length - impact_correct,
          "impact_prediction_accuracy_percent" => percentage(impact_correct, impact.length),
          "impact_prediction_accuracy_ci95" => wilson_interval_percent(impact_correct, impact.length),
          "incident_investigation_time_trial_count" => incident.length,
          "incident_investigation_time_median_seconds" => round6(median(incident_durations)),
          "incident_investigation_time_stddev_seconds" => round6(standard_deviation(incident_durations)),
          "change_trial_count" => change.length,
          "incorrect_modification_count" => change_wrong,
          "incorrect_modification_rate_percent" => percentage(change_wrong, change.length)
        }

        arm_raw[arm] = {
          comprehension_durations: comprehension_durations,
          comprehension_correct: comprehension_correct,
          comprehension_total: comprehension.length,
          impact_correct: impact_correct,
          impact_total: impact.length
        }
      end

      primary = build_comparison(CONTROL_AI_ARM, PRIMARY_ARM, summaries, arm_raw, primary: true)
      secondary = SECONDARY_COMPARISONS.map do |pair|
        build_comparison(pair[0], pair[1], summaries, arm_raw, primary: false)
      end

      report = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "issue_id" => ISSUE_ID,
        "status" => "evaluated",
        "reason" => "human_measurement_evaluated",
        "human_study_status" => "executed",
        "human_measurement" => true,
        "data_origin" => DATA_ORIGIN_HUMAN,
        "dataset_id" => dataset["dataset_id"],
        "protocol_version" => protocol["protocol_version"],
        "protocol_sha256" => digest_json(protocol),
        "commit" => dataset["commit"],
        "observed_at" => dataset["observed_at"],
        "artifact_sha256" => dataset["artifact_sha256"],
        "participant_count" => participants.length,
        "anonymous" => true,
        "measurement_complete" => measurement_complete?(summaries),
        "arms" => summaries,
        "primary_comparison" => primary,
        "secondary_comparisons" => secondary,
        "gap_50_target_alignment" => {
          "target_time_reduction_percent" => TARGET_TIME_REDUCTION_PERCENT,
          "target_impact_prediction_gain_points" => TARGET_IMPACT_GAIN_POINTS,
          "observed_time_reduction_percent" => primary["comprehension_time_median_reduction_percent"],
          "observed_impact_prediction_gain_points" => primary["impact_prediction_accuracy_gain_points"],
          "time_target_met" => primary["time_reduction_target_met"],
          "impact_target_met" => primary["impact_prediction_gain_target_met"],
          "status" => primary["gap_50_target_status"]
        },
        "accuracy_disclosure" => {
          "comprehension_accuracy_delta_points" => primary["comprehension_accuracy_delta_points"],
          "accuracy_declined" => primary["accuracy_declined"],
          "note" => "正答率の変化は目標達否に関わらず常に併記し、負の効果も隠さない"
        },
        "denominators" => ARMS.to_h do |arm|
          summary = summaries.fetch(arm)
          [
            arm,
            {
              "participants" => summary["participant_count"],
              "attrition" => summary["attrition_count"],
              "comprehension_trials" => summary["comprehension_trial_count"],
              "impact_prediction_trials" => summary["impact_prediction_trial_count"],
              "incident_trials" => summary["incident_investigation_time_trial_count"],
              "change_trials" => summary["change_trial_count"]
            }
          ]
        end,
        "non_claims" => non_claims,
        "scope_note" => "独立参加者による匿名集計。合成データ・AI単独試行は含まず、証明数/LOC/文書数を理解度の代理にしない。"
      }
      finalize_report(report)
    end

    def finalize_report(report)
      body = report.reject { |key, _| key == "report_sha256" }
      body.merge("report_sha256" => digest_json(body))
    end

    def measurement_complete?(summaries)
      ARMS.all? do |arm|
        summary = summaries.fetch(arm)
        summary["participant_count"].positive? &&
          summary["comprehension_trial_count"].positive? &&
          summary["impact_prediction_trial_count"].positive?
      end
    end

    def build_comparison(control_id, treatment_id, summaries, arm_raw, primary:)
      control_summary = summaries.fetch(control_id)
      treatment_summary = summaries.fetch(treatment_id)
      control_raw = arm_raw.fetch(control_id)
      treatment_raw = arm_raw.fetch(treatment_id)

      control_time = control_summary["comprehension_time_median_seconds"]
      treatment_time = treatment_summary["comprehension_time_median_seconds"]
      time_reduction = if control_time.is_a?(Numeric) && treatment_time.is_a?(Numeric) && control_time.positive?
                         round6(((control_time - treatment_time) / control_time.to_f) * 100.0)
                       end

      impact_gain = delta_percent(
        treatment_summary["impact_prediction_accuracy_percent"],
        control_summary["impact_prediction_accuracy_percent"]
      )
      comprehension_delta = delta_percent(
        treatment_summary["comprehension_accuracy_percent"],
        control_summary["comprehension_accuracy_percent"]
      )

      time_saved_ci = bootstrap_median_difference_ci(
        control_raw[:comprehension_durations],
        treatment_raw[:comprehension_durations]
      )
      impact_ci = difference_proportion_ci_points(
        treatment_raw[:impact_correct], treatment_raw[:impact_total],
        control_raw[:impact_correct], control_raw[:impact_total]
      )
      comprehension_ci = difference_proportion_ci_points(
        treatment_raw[:comprehension_correct], treatment_raw[:comprehension_total],
        control_raw[:comprehension_correct], control_raw[:comprehension_total]
      )

      time_target_met = time_reduction.nil? ? nil : time_reduction >= TARGET_TIME_REDUCTION_PERCENT
      impact_target_met = impact_gain.nil? ? nil : impact_gain >= TARGET_IMPACT_GAIN_POINTS
      target_status = if time_target_met.nil? || impact_target_met.nil?
                        "unmeasured"
                      elsif time_target_met && impact_target_met
                        "met"
                      else
                        "unmet"
                      end

      {
        "primary" => primary,
        "control_arm" => control_id,
        "treatment_arm" => treatment_id,
        "comprehension_time_median_reduction_percent" => time_reduction,
        "time_saved_seconds_ci95" => time_saved_ci&.map { |value| round6(value) },
        "impact_prediction_accuracy_gain_points" => impact_gain,
        "impact_prediction_accuracy_gain_ci95" => impact_ci,
        "comprehension_accuracy_delta_points" => comprehension_delta,
        "comprehension_accuracy_delta_ci95" => comprehension_ci,
        "accuracy_declined" => comprehension_delta.nil? ? nil : comprehension_delta.negative?,
        "time_reduction_target_met" => time_target_met,
        "impact_prediction_gain_target_met" => impact_target_met,
        "gap_50_target_status" => target_status
      }
    end

    # ---- Statistical helpers ------------------------------------------------------------

    def median(values)
      return nil if values.empty?

      sorted = values.sort
      mid = sorted.length / 2
      if sorted.length.odd?
        sorted[mid].to_f
      else
        (sorted[mid - 1] + sorted[mid]) / 2.0
      end
    end

    def standard_deviation(values)
      return nil if values.empty?
      return 0.0 if values.length == 1

      mean = values.sum.to_f / values.length
      variance = values.sum { |value| (value - mean)**2 } / (values.length - 1).to_f
      Math.sqrt(variance)
    end

    def percentile(values, quantile)
      sorted = values.sort
      index = ((sorted.length - 1) * quantile).round
      sorted[index]
    end

    def bootstrap_median_difference_ci(control_values, treatment_values, seed: 43, iterations: 200)
      return nil if control_values.empty? || treatment_values.empty?

      state = seed
      differences = Array.new(iterations) do
        control_sample = Array.new(control_values.length) do
          state = (state * 1_103_515_245 + 12_345) % 2_147_483_648
          control_values[state % control_values.length]
        end
        treatment_sample = Array.new(treatment_values.length) do
          state = (state * 1_103_515_245 + 12_345) % 2_147_483_648
          treatment_values[state % treatment_values.length]
        end
        median(control_sample) - median(treatment_sample)
      end
      [percentile(differences, 0.025), percentile(differences, 0.975)]
    end

    def percentage(correct, total)
      return nil if total.zero?

      round6((correct.to_f / total) * 100.0)
    end

    def wilson_interval_percent(successes, total, z: 1.96)
      return nil if total.zero?

      proportion = successes.to_f / total
      z2 = z * z
      denominator = 1.0 + (z2 / total)
      center = (proportion + (z2 / (2.0 * total))) / denominator
      margin = (z * Math.sqrt((proportion * (1.0 - proportion) / total) + (z2 / (4.0 * total * total)))) / denominator
      low = [center - margin, 0.0].max
      high = [center + margin, 1.0].min
      [round6(low * 100.0), round6(high * 100.0)]
    end

    def delta_percent(treatment, control)
      return nil if treatment.nil? || control.nil?

      round6(treatment.to_f - control.to_f)
    end

    def difference_proportion_ci_points(succ_treatment, total_treatment, succ_control, total_control, z: 1.96)
      return nil if total_treatment.zero? || total_control.zero?

      p_treatment = succ_treatment.to_f / total_treatment
      p_control = succ_control.to_f / total_control
      difference = (p_treatment - p_control) * 100.0
      standard_error = Math.sqrt(
        (p_treatment * (1.0 - p_treatment) / total_treatment) +
        (p_control * (1.0 - p_control) / total_control)
      )
      margin = z * standard_error * 100.0
      [round6(difference - margin), round6(difference + margin)]
    end
  end
end
