# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require "time"
require_relative "../lib/rails_formal/gap_50_release_gate"
require_relative "../lib/rails_formal/gap_178_verifier"

class Gap50ReleaseGateTest < Minitest::Test
  V = RailsFormal::Gap50ReleaseGate
  ROOT = File.expand_path("..", __dir__)
  NOW = Time.utc(2026, 12, 16, 12, 0, 0)
  OBSERVED_AT = "2026-12-16T00:00:00Z"
  COMMIT = "a" * 40
  ARTIFACT_SHA256 = "b" * 64

  def setup
    @criteria = V.load_criteria(root: ROOT)
  end

  def metric_row(report, metric_id)
    row = report.fetch("metrics").find { |entry| entry.fetch("metric_id") == metric_id }
    refute_nil row, "missing metric #{metric_id}"
    row
  end

  def criterion_metrics
    definitions = {}
    @criteria.fetch("criteria").each_value do |criterion|
      criterion.fetch("metrics").each { |metric| definitions[metric.fetch("id")] = metric }
    end
    definitions
  end

  def full_raw_data
    rule_records = []
    104.times do |index|
      if index < 96
        rule_records << { "id" => "rule-#{index}", "expected" => true, "detected" => true }
      elsif index < 100
        rule_records << { "id" => "rule-#{index}", "expected" => true, "detected" => false }
      else
        rule_records << { "id" => "rule-#{index}", "expected" => false, "detected" => true }
      end
    end

    defect_finding_records = []
    9.times { |index| defect_finding_records << { "id" => "finding-tp-#{index}", "expected" => true, "detected" => true } }
    defect_finding_records << { "id" => "finding-fp", "expected" => false, "detected" => true }
    defect_finding_records << { "id" => "finding-fn", "expected" => true, "detected" => false }

    comparative = 10.times.map do |index|
      {
        "id" => "comparison-#{index}",
        "defect_id" => "extra-defect-#{index}",
        "detected_by_method" => true,
        "detected_by_baseline" => false
      }
    end
    comparative << {
      "id" => "comparison-baseline-1",
      "defect_id" => "shared-defect-1",
      "detected_by_method" => true,
      "detected_by_baseline" => true
    }

    time_trials = [
      { "id" => "time-b-1", "condition" => "baseline", "duration_seconds" => 100 },
      { "id" => "time-b-2", "condition" => "baseline", "duration_seconds" => 110 },
      { "id" => "time-b-3", "condition" => "baseline", "duration_seconds" => 120 },
      { "id" => "time-a-1", "condition" => "ai_assisted", "duration_seconds" => 50 },
      { "id" => "time-a-2", "condition" => "ai_assisted", "duration_seconds" => 60 },
      { "id" => "time-a-3", "condition" => "ai_assisted", "duration_seconds" => 70 }
    ]

    impact_trials = []
    10.times do |index|
      impact_trials << {
        "id" => "impact-b-#{index}", "condition" => "baseline", "correct" => index < 6
      }
      impact_trials << {
        "id" => "impact-a-#{index}", "condition" => "ai_assisted", "correct" => index < 8
      }
    end

    accuracy_trials = []
    10.times do |index|
      accuracy_trials << {
        "id" => "accuracy-b-#{index}", "condition" => "baseline", "correct" => index < 8
      }
      accuracy_trials << {
        "id" => "accuracy-a-#{index}", "condition" => "ai_assisted", "correct" => index < 7
      }
    end

    warm_runs = 20.times.map do |index|
      { "id" => "warm-pr-#{index}", "duration_minutes" => 1.0 + index * 0.2 }
    end

    {
      "GAP.50.1" => {
        "required_ci_runs" => [
          { "id" => "ci-1", "required" => true, "status" => "success" },
          { "id" => "ci-2", "required" => true, "status" => "passed" }
        ],
        "known_false_success_counterexamples" => [
          { "id" => "negative-1", "rejected" => true },
          { "id" => "negative-2", "rejected" => true }
        ],
        "acceptance_conditions" => [
          { "id" => "condition-1", "issue_id" => 5, "evidence_ids" => ["evidence-1"] },
          { "id" => "condition-2", "issue_id" => 84, "evidence_ids" => ["evidence-2"] }
        ],
        "audited_scope_items" => [
          { "id" => "scope-1", "disclosure_state" => "disclosed" },
          { "id" => "scope-2", "disclosed" => true }
        ],
        "warm_pr_runs" => warm_runs,
        "external_adoption_recovery_checks" => [
          { "id" => "adoption-1", "kind" => "external_adoption", "passed" => true },
          { "id" => "recovery-1", "kind" => "recovery", "passed" => true }
        ]
      },
      "GAP.50.2" => {
        "rails_applications" => 5.times.map { |index| { "id" => "neutral-app-#{index}" } },
        "historical_real_defects" => 100.times.map do |index|
          { "id" => "real-defect-#{index}", "origin" => "real_defect" }
        end,
        "rule_extraction_records" => rule_records,
        "defect_finding_records" => defect_finding_records,
        "comparative_detections" => comparative,
        "counterexample_reproductions" => 20.times.map do |index|
          { "id" => "counterexample-#{index}", "minimal" => true, "reproduced" => true }
        end
      },
      "GAP.50.3" => {
        "comprehension_time_trials" => time_trials,
        "impact_prediction_trials" => impact_trials,
        "comprehension_accuracy_trials" => accuracy_trials,
        "real_refactorings" => 10.times.map do |index|
          {
            "id" => "real-refactoring-#{index}",
            "change_unit" => "change-unit-#{index}",
            "origin" => "real_refactoring",
            "semantic_preservation_verified" => true
          }
        end,
        "publication_records" => [
          { "id" => "publication-cost", "kind" => "maintenance_cost", "anonymous" => true, "public" => true },
          { "id" => "publication-negative", "kind" => "negative_result", "anonymous" => true, "public" => true }
        ]
      }
    }
  end

  def full_dataset
    {
      "schema_version" => V::SCHEMA_VERSION,
      "kind" => V::DATASET_KIND,
      "issue_id" => V::ISSUE_ID,
      "criteria_version" => V::CRITERIA_VERSION,
      "criteria_sha256" => V.digest_json(@criteria),
      "dataset_id" => "neutral-gap50-test-dataset",
      "commit" => COMMIT,
      "observed_at" => OBSERVED_AT,
      "artifact_sha256" => ARTIFACT_SHA256,
      "raw_data" => full_raw_data
    }
  end

  def evaluate!(dataset, separate: false)
    report = V.evaluate(dataset, criteria: @criteria, root: ROOT, now: NOW,
                                separate_artificial_mutations: separate)
    assert_equal "evaluated", report.fetch("status"), report.inspect
    report
  end

  # ---- Criteria definition -------------------------------------------------------------

  def test_criteria_define_thirteen_owned_areas_and_all_gap50_kpis
    assert_equal true, V.validate_criteria_shape!(@criteria)
    areas = @criteria.fetch("areas")
    assert_equal 13, areas.length
    assert_equal 13, areas.map { |area| area.fetch("id") }.uniq.length
    areas.each do |area|
      assert area.fetch("owner_issue").positive?, area.inspect
      refute_empty area.fetch("owner_issues")
      refute_empty area.fetch("criterion_ids")
    end
    assert_equal V::WORK_IDS.sort, areas.flat_map { |area| area.fetch("criterion_ids") }.uniq.sort
    assert_equal 23, @criteria.fetch("criteria").values.sum { |entry| entry.fetch("metrics").length }

    definitions = criterion_metrics
    assert_equal 5.0, definitions.fetch("warm_pr_p95_minutes").fetch("threshold")
    assert_equal "<=", definitions.fetch("warm_pr_p95_minutes").fetch("operator")
    assert_equal 5, definitions.fetch("rails_application_count").fetch("threshold")
    assert_equal 100, definitions.fetch("historical_real_defect_count").fetch("threshold")
    assert_equal 95.0, definitions.fetch("rule_extraction_precision_percent").fetch("threshold")
    assert_equal 80.0, definitions.fetch("rule_extraction_recall_percent").fetch("threshold")
    assert_equal 80.0, definitions.fetch("defect_finding_precision_percent").fetch("threshold")
    assert_equal 10, definitions.fetch("unique_additional_defect_detections").fetch("threshold")
    assert_equal 95.0, definitions.fetch("minimal_counterexample_reproduction_rate").fetch("threshold")
    assert_equal 30.0, definitions.fetch("comprehension_time_median_reduction_percent").fetch("threshold")
    assert_equal 15.0, definitions.fetch("impact_prediction_accuracy_gain_points").fetch("threshold")
    assert_equal 10, definitions.fetch("real_refactoring_count").fetch("threshold")

    V::NON_CLAIM_FLAGS.each do |flag|
      assert_equal false, @criteria.fetch("non_claims").fetch(flag)
    end

    invalid = V.deep_copy(@criteria)
    invalid["areas"].pop
    error = assert_raises(V::CheckError) { V.validate_criteria_shape!(invalid) }
    assert_equal "invalid_area_ownership", error.reason
  end

  # ---- GAP.50.1 ------------------------------------------------------------------------

  def test_gap_50_1_full_valid_dataset_meets_all_required_metrics
    report = evaluate!(full_dataset)

    %w[
      required_ci_success_rate
      known_false_success_rejection_rate
      acceptance_condition_evidence_mapping_rate
      unsupported_scope_disclosure_rate
      warm_pr_p95_minutes
      external_adoption_and_recovery_rate
    ].each do |metric_id|
      row = metric_row(report, metric_id)
      assert_equal "met", row.fetch("status"), "#{metric_id}: #{row.inspect}"
      assert_equal "complete", row.fetch("measurement_status")
    end
    assert_equal 100.0, metric_row(report, "required_ci_success_rate").fetch("value")
    assert_operator metric_row(report, "warm_pr_p95_minutes").fetch("value"), :<=, 5.0

    gap178 = RailsFormal::Gap178Verifier.verify_pinned_catalog(root: ROOT)
    assert_equal "verified", gap178.fetch("status"), gap178.inspect
    counterexample_records = gap178.fetch("observations").map do |observation|
      {
        "id" => observation.fetch("id"),
        "rejected" => observation.fetch("observed_verdict") == "rejected"
      }
    end
    refute_empty counterexample_records
    dataset = full_dataset
    dataset["raw_data"]["GAP.50.1"]["known_false_success_counterexamples"] = counterexample_records
    integrated = evaluate!(dataset)
    assert_equal "met", metric_row(integrated, "known_false_success_rejection_rate").fetch("status")
    assert_equal 100.0, metric_row(integrated, "known_false_success_rejection_rate").fetch("value")
  end

  def test_gap_50_1_empty_denominator_missing_and_stale_evidence_are_unmet
    dataset = full_dataset
    dataset["raw_data"]["GAP.50.1"]["required_ci_runs"] = []
    report = evaluate!(dataset)
    row = metric_row(report, "required_ci_success_rate")
    assert_equal "unmet", row.fetch("status")
    assert_equal "empty_denominator", row.fetch("reason")

    dataset = full_dataset
    dataset["raw_data"]["GAP.50.1"]["acceptance_conditions"] = []
    report = evaluate!(dataset)
    assert_equal "unmet", metric_row(report, "acceptance_condition_evidence_mapping_rate").fetch("status")

    dataset = full_dataset
    dataset["raw_data"]["GAP.50.1"]["known_false_success_counterexamples"] = []
    report = evaluate!(dataset)
    assert_equal "unmet", metric_row(report, "known_false_success_rejection_rate").fetch("status")

    dataset = full_dataset
    dataset["observed_at"] = "2026-12-01T00:00:00Z"
    report = evaluate!(dataset)
    row = metric_row(report, "warm_pr_p95_minutes")
    assert_equal "unmet", row.fetch("status")
    assert_equal "invalid", row.fetch("measurement_status")
    assert_includes row.fetch("reason"), "stale_evidence"
    assert_equal false, row.fetch("measurement_complete")

    dataset = full_dataset
    dataset.delete("artifact_sha256")
    report = evaluate!(dataset)
    row = metric_row(report, "warm_pr_p95_minutes")
    assert_equal "unmet", row.fetch("status")
    assert_includes row.fetch("reason"), "missing_or_invalid_artifact_sha256"

    dataset = full_dataset
    dataset["raw_data"].delete("GAP.50.1")
    report = evaluate!(dataset)
    row = metric_row(report, "required_ci_success_rate")
    assert_equal "unmet", row.fetch("status")
    assert_equal "missing_raw_data_section", row.fetch("reason")
    assert_equal "not_measured", row.fetch("measurement_status")
  end

  def test_gap_50_1_rejects_skipped_or_failed_ci_and_enforces_each_100_percent_threshold
    dataset = full_dataset
    dataset["raw_data"]["GAP.50.1"]["required_ci_runs"] = [
      { "id" => "ci-skipped", "required" => true, "status" => "skipped" },
      { "id" => "ci-timeout", "required" => true, "status" => "timed_out" },
      { "id" => "ci-unknown", "required" => true, "status" => "unknown" }
    ]
    report = evaluate!(dataset)
    row = metric_row(report, "required_ci_success_rate")
    assert_equal "unmet", row.fetch("status")
    assert_equal 0.0, row.fetch("value")

    dataset = full_dataset
    dataset["raw_data"]["GAP.50.1"]["known_false_success_counterexamples"][0]["rejected"] = false
    report = evaluate!(dataset)
    row = metric_row(report, "known_false_success_rejection_rate")
    assert_equal "unmet", row.fetch("status")
    assert_equal 50.0, row.fetch("value")

    dataset = full_dataset
    dataset["raw_data"]["GAP.50.1"]["acceptance_conditions"][0]["evidence_ids"] = []
    report = evaluate!(dataset)
    row = metric_row(report, "acceptance_condition_evidence_mapping_rate")
    assert_equal "unmet", row.fetch("status")
    assert_equal 50.0, row.fetch("value")

    dataset = full_dataset
    dataset["raw_data"]["GAP.50.1"]["audited_scope_items"][0]["disclosure_state"] = "not_disclosed"
    report = evaluate!(dataset)
    row = metric_row(report, "unsupported_scope_disclosure_rate")
    assert_equal "unmet", row.fetch("status")
    assert_equal 50.0, row.fetch("value")

    dataset = full_dataset
    dataset["raw_data"]["GAP.50.1"]["external_adoption_recovery_checks"].pop
    report = evaluate!(dataset)
    row = metric_row(report, "external_adoption_and_recovery_rate")
    assert_equal "unmet", row.fetch("status")
    assert_equal 50.0, row.fetch("value")
  end

  def test_gap_50_1_warm_pr_p95_nearest_rank_boundary
    dataset = full_dataset
    20.times do |index|
      duration = index < 18 ? 5.0 : 5.1
      dataset["raw_data"]["GAP.50.1"]["warm_pr_runs"][index]["duration_minutes"] = duration
    end
    report = evaluate!(dataset)
    row = metric_row(report, "warm_pr_p95_minutes")
    assert_equal "unmet", row.fetch("status")
    assert_equal 5.1, row.fetch("value")
    assert_equal "complete", row.fetch("measurement_status")

    dataset = full_dataset
    20.times { |index| dataset["raw_data"]["GAP.50.1"]["warm_pr_runs"][index]["duration_minutes"] = 5.0 }
    report = evaluate!(dataset)
    row = metric_row(report, "warm_pr_p95_minutes")
    assert_equal "met", row.fetch("status")
    assert_equal 5.0, row.fetch("value")
  end

  # ---- GAP.50.2 ------------------------------------------------------------------------

  def test_gap_50_2_full_valid_dataset_meets_all_independent_evaluation_kpis
    report = evaluate!(full_dataset)
    %w[
      rails_application_count
      historical_real_defect_count
      rule_extraction_precision_percent
      rule_extraction_recall_percent
      defect_finding_precision_percent
      unique_additional_defect_detections
      minimal_counterexample_reproduction_rate
    ].each do |metric_id|
      assert_equal "met", metric_row(report, metric_id).fetch("status"), metric_id
    end
    assert_equal 5, metric_row(report, "rails_application_count").fetch("value")
    assert_equal 100, metric_row(report, "historical_real_defect_count").fetch("value")
    assert_equal 96.0, metric_row(report, "rule_extraction_precision_percent").fetch("value")
    assert_equal 96.0, metric_row(report, "rule_extraction_recall_percent").fetch("value")
    assert_equal 90.0, metric_row(report, "defect_finding_precision_percent").fetch("value")
    assert_equal 10, metric_row(report, "unique_additional_defect_detections").fetch("value")
    assert_equal 100.0, metric_row(report, "minimal_counterexample_reproduction_rate").fetch("value")
  end

  def test_gap_50_2_artificial_mutations_are_rejected_or_separated_and_never_counted
    dataset = full_dataset
    dataset["raw_data"]["GAP.50.2"]["historical_real_defects"] << {
      "id" => "artificial-mutation-1", "origin" => "artificial_mutation"
    }
    rejected = V.evaluate(dataset, criteria: @criteria, root: ROOT, now: NOW)
    assert_equal "rejected", rejected.fetch("status"), rejected.inspect
    assert_equal "artificial_mutation_mixed_with_real_defects", rejected.fetch("reason")
    assert_equal "not_evaluated", rejected.fetch("release_status")
    refute rejected.key?("metrics")

    separated = evaluate!(dataset, separate: true)
    defect_row = metric_row(separated, "historical_real_defect_count")
    assert_equal "met", defect_row.fetch("status")
    assert_equal 100, defect_row.fetch("value")
    assert_equal 1, separated.fetch("separated_artificial_mutations").length
    assert_equal "separate", separated.fetch("artificial_mutation_mode")

    slim = full_dataset
    slim["raw_data"]["GAP.50.2"]["historical_real_defects"] =
      slim["raw_data"]["GAP.50.2"]["historical_real_defects"].first(99) +
      [{ "id" => "artificial-mutation-2", "origin" => "synthetic_mutation" }]
    separated_slim = evaluate!(slim, separate: true)
    defect_row = metric_row(separated_slim, "historical_real_defect_count")
    assert_equal "unmet", defect_row.fetch("status")
    assert_equal 99, defect_row.fetch("value")

    flagged = full_dataset
    flagged["raw_data"]["GAP.50.2"]["historical_real_defects"] << {
      "id" => "artificial-mutation-3", "origin" => "real_defect", "synthetic" => true
    }
    rejected_flagged = V.evaluate(flagged, criteria: @criteria, root: ROOT, now: NOW)
    assert_equal "rejected", rejected_flagged.fetch("status")
    assert_equal "artificial_mutation_mixed_with_real_defects", rejected_flagged.fetch("reason")
  end

  def test_gap_50_2_threshold_and_empty_denominator_failures
    dataset = full_dataset
    dataset["raw_data"]["GAP.50.2"]["defect_finding_records"] = [
      { "id" => "tp-1", "expected" => true, "detected" => true },
      { "id" => "tp-2", "expected" => true, "detected" => true },
      { "id" => "fp-1", "expected" => false, "detected" => true },
      { "id" => "fp-2", "expected" => false, "detected" => true }
    ]
    report = evaluate!(dataset)
    row = metric_row(report, "defect_finding_precision_percent")
    assert_equal "unmet", row.fetch("status")
    assert_equal 50.0, row.fetch("value")

    dataset = full_dataset
    dataset["raw_data"]["GAP.50.2"]["rule_extraction_records"] = []
    report = evaluate!(dataset)
    row = metric_row(report, "rule_extraction_precision_percent")
    assert_equal "unmet", row.fetch("status")
    assert_equal "empty_denominator", row.fetch("reason")

    dataset = full_dataset
    dataset["raw_data"]["GAP.50.2"]["comparative_detections"] =
      dataset["raw_data"]["GAP.50.2"]["comparative_detections"].first(9)
    report = evaluate!(dataset)
    row = metric_row(report, "unique_additional_defect_detections")
    assert_equal "unmet", row.fetch("status")
    assert_equal 9, row.fetch("value")

    dataset = full_dataset
    dataset["raw_data"]["GAP.50.2"]["counterexample_reproductions"] =
      dataset["raw_data"]["GAP.50.2"]["counterexample_reproductions"].each_with_index.map do |record, index|
        record.merge("reproduced" => index < 18)
      end
    report = evaluate!(dataset)
    row = metric_row(report, "minimal_counterexample_reproduction_rate")
    assert_equal "unmet", row.fetch("status")
    assert_equal 90.0, row.fetch("value")
  end

  def test_gap_50_2_unique_applications_and_missing_section_measurement_status
    dataset = full_dataset
    dataset["raw_data"]["GAP.50.2"]["rails_applications"] = [
      { "id" => "app-1" }, { "id" => "app-1" }, { "id" => "app-2" }, { "id" => "app-3" },
      { "id" => "app-4" }
    ]
    report = evaluate!(dataset)
    row = metric_row(report, "rails_application_count")
    assert_equal "unmet", row.fetch("status")
    assert_equal 4, row.fetch("value")

    dataset = full_dataset
    dataset["raw_data"].delete("GAP.50.2")
    report = evaluate!(dataset)
    row = metric_row(report, "rails_application_count")
    assert_equal "unmeasured", row.fetch("status")
    assert_equal "not_measured", row.fetch("measurement_status")
    assert_equal false, row.fetch("measurement_complete")
  end

  # ---- GAP.50.3 ------------------------------------------------------------------------

  def test_gap_50_3_full_valid_dataset_meets_metrics_and_discloses_accuracy_drop
    report = evaluate!(full_dataset)
    %w[
      comprehension_time_median_reduction_percent
      impact_prediction_accuracy_gain_points
      comprehension_accuracy_drop_disclosed
      real_refactoring_count
      maintenance_cost_and_negative_results_anonymous_publication_rate
    ].each do |metric_id|
      assert_equal "met", metric_row(report, metric_id).fetch("status"), metric_id
    end
    reduction = metric_row(report, "comprehension_time_median_reduction_percent")
    assert_operator reduction.fetch("value"), :>=, 30.0
    assert_equal 45.454545, reduction.fetch("value")

    gain = metric_row(report, "impact_prediction_accuracy_gain_points")
    assert_equal 20.0, gain.fetch("value")

    disclosure = metric_row(report, "comprehension_accuracy_drop_disclosed")
    assert_equal true, disclosure.dig("details", "accuracy_declined")
    assert_equal(-10.0, disclosure.dig("details", "accuracy_delta_points"))
    assert_equal true, report.dig("disclosures", "comprehension_accuracy", "accuracy_declined")
    assert_equal(-10.0, report.dig("disclosures", "comprehension_accuracy", "accuracy_delta_points"))
  end

  def test_gap_50_3_threshold_failures_and_artificial_refactoring_separation
    dataset = full_dataset
    dataset["raw_data"]["GAP.50.3"]["comprehension_time_trials"] = [
      { "id" => "b-1", "condition" => "baseline", "duration_seconds" => 100 },
      { "id" => "b-2", "condition" => "baseline", "duration_seconds" => 120 },
      { "id" => "a-1", "condition" => "ai_assisted", "duration_seconds" => 75 },
      { "id" => "a-2", "condition" => "ai_assisted", "duration_seconds" => 85 }
    ]
    report = evaluate!(dataset)
    row = metric_row(report, "comprehension_time_median_reduction_percent")
    assert_equal "unmet", row.fetch("status")
    assert_equal 27.272727, row.fetch("value")

    dataset = full_dataset
    dataset["raw_data"]["GAP.50.3"]["impact_prediction_trials"] =
      dataset["raw_data"]["GAP.50.3"]["impact_prediction_trials"].map do |record|
        if record.fetch("id").start_with?("impact-a-")
          record.merge("correct" => record.fetch("id").end_with?("1", "2", "3", "4", "5", "6", "7", "8", "9"))
        elsif record.fetch("id").start_with?("impact-b-")
          record.merge("correct" => true)
        else
          record
        end
      end
    report = evaluate!(dataset)
    row = metric_row(report, "impact_prediction_accuracy_gain_points")
    assert_equal "unmet", row.fetch("status")
    assert_operator row.fetch("value"), :<, 15.0

    dataset = full_dataset
    dataset["raw_data"]["GAP.50.3"]["comprehension_accuracy_trials"] = []
    report = evaluate!(dataset)
    row = metric_row(report, "comprehension_accuracy_drop_disclosed")
    assert_equal "unmet", row.fetch("status")

    dataset = full_dataset
    dataset["raw_data"]["GAP.50.3"]["real_refactorings"].pop
    report = evaluate!(dataset)
    row = metric_row(report, "real_refactoring_count")
    assert_equal "unmet", row.fetch("status")
    assert_equal 9, row.fetch("value")

    mixed = full_dataset
    mixed["raw_data"]["GAP.50.3"]["real_refactorings"] << {
      "id" => "synthetic-refactoring",
      "change_unit" => "change-unit-synthetic",
      "origin" => "synthetic_mutation",
      "semantic_preservation_verified" => true
    }
    rejected = V.evaluate(mixed, criteria: @criteria, root: ROOT, now: NOW)
    assert_equal "rejected", rejected.fetch("status")
    assert_equal "artificial_mutation_mixed_with_real_refactorings", rejected.fetch("reason")
    separated = evaluate!(mixed, separate: true)
    assert_equal 10, metric_row(separated, "real_refactoring_count").fetch("value")
    assert_equal 1, separated.fetch("separated_artificial_mutations").length

    dataset = full_dataset
    dataset["raw_data"]["GAP.50.3"]["publication_records"][0]["anonymous"] = false
    report = evaluate!(dataset)
    row = metric_row(report, "maintenance_cost_and_negative_results_anonymous_publication_rate")
    assert_equal "unmet", row.fetch("status")
    assert_equal "unsafe_publication_record", row.fetch("reason")

    dataset = full_dataset
    dataset["raw_data"]["GAP.50.3"]["publication_records"].pop
    report = evaluate!(dataset)
    row = metric_row(report, "maintenance_cost_and_negative_results_anonymous_publication_rate")
    assert_equal "unmet", row.fetch("status")
    assert_equal 50.0, row.fetch("value")
  end

  # ---- GAP.50.4 ------------------------------------------------------------------------

  def test_gap_50_4_same_version_regeneration_owner_display_and_measurement_separation
    dataset = full_dataset
    report = evaluate!(dataset)
    assert_equal "met", report.fetch("release_status")
    assert_equal true, report.fetch("measurement_complete")
    assert_equal true, report.fetch("all_targets_met")
    assert_equal 23, report.dig("summary", "metric_count")

    first_sha = report.fetch("report_sha256")
    second = evaluate!(full_dataset)
    assert_equal first_sha, second.fetch("report_sha256")
    assert_equal JSON.generate(V.canonical_value(report)), JSON.generate(V.canonical_value(second))

    verified = V.verify_regeneration(full_dataset, report: report, criteria: @criteria, root: ROOT)
    assert_equal "verified", verified.fetch("status"), verified.inspect
    assert_equal first_sha, verified.fetch("report_sha256")

    tampered_dataset = full_dataset
    tampered_dataset["raw_data"]["GAP.50.1"]["required_ci_runs"][0]["status"] = "failure"
    mismatch = V.verify_regeneration(tampered_dataset, report: report, criteria: @criteria, root: ROOT)
    assert_equal "rejected", mismatch.fetch("status")
    assert_equal "report_digest_mismatch", mismatch.fetch("reason")

    slow = full_dataset
    20.times { |index| slow["raw_data"]["GAP.50.1"]["warm_pr_runs"][index]["duration_minutes"] = 6.0 }
    report_unmet = evaluate!(slow)
    warm = metric_row(report_unmet, "warm_pr_p95_minutes")
    assert_equal "unmet", warm.fetch("status")
    assert_equal "complete", warm.fetch("measurement_status")
    assert_equal true, warm.fetch("measurement_complete")
    assert_equal true, report_unmet.fetch("measurement_complete")
    assert_equal false, report_unmet.fetch("all_targets_met")
    assert_equal "unmet", report_unmet.fetch("release_status")

    unmet = report_unmet.fetch("unmet_items").find { |item| item.fetch("metric_id") == "warm_pr_p95_minutes" }
    refute_nil unmet
    assert_includes unmet.fetch("owner_issues"), 45
    warm_criterion = report_unmet.fetch("criteria").find { |entry| entry.fetch("criterion_id") == "GAP.50.1" }
    assert_equal "unmet", warm_criterion.fetch("status")
    assert_includes warm_criterion.fetch("owner_issues"), 45

    no_gap503 = full_dataset
    no_gap503["raw_data"].delete("GAP.50.3")
    unmeasured_report = evaluate!(no_gap503)
    row = metric_row(unmeasured_report, "comprehension_time_median_reduction_percent")
    assert_equal "unmeasured", row.fetch("status")
    assert_equal "not_measured", row.fetch("measurement_status")
    assert_equal false, row.fetch("measurement_complete")
    assert_equal false, unmeasured_report.fetch("measurement_complete")
  end

  def test_gap_50_4_rejects_old_versions_digest_mismatch_and_overclaims
    dataset = full_dataset
    dataset["criteria_version"] = "gap50-release-criteria-v0"
    old = V.evaluate(dataset, criteria: @criteria, root: ROOT, now: NOW)
    assert_equal "rejected", old.fetch("status")
    assert_equal "stale_criteria_version", old.fetch("reason")
    assert_equal "not_evaluated", old.fetch("release_status")
    refute old.key?("metrics")

    dataset = full_dataset
    dataset["criteria_sha256"] = "c" * 64
    mismatch = V.evaluate(dataset, criteria: @criteria, root: ROOT, now: NOW)
    assert_equal "rejected", mismatch.fetch("status")
    assert_equal "criteria_digest_mismatch", mismatch.fetch("reason")

    dataset = full_dataset
    dataset["claims"] = { "defect_free" => true }
    overclaim = V.evaluate(dataset, criteria: @criteria, root: ROOT, now: NOW)
    assert_equal "rejected", overclaim.fetch("status")
    assert_equal "overclaim_not_allowed", overclaim.fetch("reason")

    report = evaluate!(full_dataset)
    V::NON_CLAIM_FLAGS.each do |flag|
      assert_equal false, report.fetch("non_claims").fetch(flag)
    end
    assert_includes report.fetch("non_claims").fetch("scope_note"), "no claim"

    stale_report = V.deep_copy(report)
    stale_report["criteria_version"] = "gap50-release-criteria-v0"
    stale = V.verify_regeneration(full_dataset, report: stale_report, criteria: @criteria, root: ROOT)
    assert_equal "rejected", stale.fetch("status")
    assert_equal "stale_report_version", stale.fetch("reason")
  end

  # ---- CLI -----------------------------------------------------------------------------

  def test_cli_help_criteria_evaluate_negative_cases_and_regeneration
    stdout, stderr, status = Open3.capture3(
      RbConfig.ruby, "tools/gap_50_release_gate.rb", "--help", chdir: ROOT
    )
    assert status.success?, stderr
    assert_includes stdout, "Usage:"
    assert_includes stdout, "verify-report"

    criteria_out, criteria_err, criteria_status = Open3.capture3(
      RbConfig.ruby, "tools/gap_50_release_gate.rb", "criteria", chdir: ROOT
    )
    assert criteria_status.success?, criteria_err
    criteria_report = JSON.parse(criteria_out)
    assert_equal "verified", criteria_report.fetch("status")
    assert_equal 13, criteria_report.fetch("area_count")
    assert_equal 23, criteria_report.fetch("metric_count")

    Dir.mktmpdir("gap50-cli") do |directory|
      valid_path = File.join(directory, "valid_dataset.json")
      File.write(valid_path, JSON.generate(full_dataset), encoding: "utf-8")
      out, err, eval_status = Open3.capture3(
        RbConfig.ruby, "tools/gap_50_release_gate.rb", "evaluate",
        "--input", valid_path, "--now", NOW.iso8601, chdir: ROOT
      )
      assert eval_status.success?, err
      report = JSON.parse(out)
      assert_equal "evaluated", report.fetch("status")
      assert_equal "met", report.fetch("release_status")

      report_path = File.join(directory, "report.json")
      File.write(report_path, out, encoding: "utf-8")
      regen_out, regen_err, regen_status = Open3.capture3(
        RbConfig.ruby, "tools/gap_50_release_gate.rb", "verify-report",
        "--input", valid_path, "--report", report_path, chdir: ROOT
      )
      assert regen_status.success?, regen_err
      assert_equal "verified", JSON.parse(regen_out).fetch("status")

      stale_report_path = File.join(directory, "stale_report.json")
      stale_report = JSON.parse(out)
      stale_report["criteria_version"] = "gap50-release-criteria-v0"
      File.write(stale_report_path, JSON.generate(stale_report), encoding: "utf-8")
      stale_out, _stale_err, stale_status = Open3.capture3(
        RbConfig.ruby, "tools/gap_50_release_gate.rb", "verify-report",
        "--input", valid_path, "--report", stale_report_path, chdir: ROOT
      )
      assert_equal 1, stale_status.exitstatus
      stale_json = JSON.parse(stale_out)
      assert_equal "rejected", stale_json.fetch("status")
      assert_equal "stale_report_version", stale_json.fetch("reason")

      mixed_dataset = full_dataset
      mixed_dataset["raw_data"]["GAP.50.2"]["historical_real_defects"] << {
        "id" => "cli-artificial", "origin" => "artificial_mutation"
      }
      mixed_path = File.join(directory, "mixed_dataset.json")
      File.write(mixed_path, JSON.generate(mixed_dataset), encoding: "utf-8")
      mixed_out, _mixed_err, mixed_status = Open3.capture3(
        RbConfig.ruby, "tools/gap_50_release_gate.rb", "evaluate",
        "--input", mixed_path, "--now", NOW.iso8601, chdir: ROOT
      )
      assert_equal 1, mixed_status.exitstatus
      mixed_report = JSON.parse(mixed_out)
      assert_equal "rejected", mixed_report.fetch("status")
      assert_equal "artificial_mutation_mixed_with_real_defects", mixed_report.fetch("reason")

      separated_out, separated_err, separated_status = Open3.capture3(
        RbConfig.ruby, "tools/gap_50_release_gate.rb", "evaluate",
        "--input", mixed_path, "--now", NOW.iso8601, "--separate-artificial-mutations", chdir: ROOT
      )
      assert separated_status.success?, separated_err
      separated_report = JSON.parse(separated_out)
      assert_equal "evaluated", separated_report.fetch("status")
      assert_equal 1, separated_report.fetch("separated_artificial_mutations").length

      old_dataset = full_dataset
      old_dataset["criteria_version"] = "gap50-release-criteria-v0"
      old_path = File.join(directory, "old_dataset.json")
      File.write(old_path, JSON.generate(old_dataset), encoding: "utf-8")
      old_out, _old_err, old_status = Open3.capture3(
        RbConfig.ruby, "tools/gap_50_release_gate.rb", "evaluate",
        "--input", old_path, "--now", NOW.iso8601, chdir: ROOT
      )
      assert_equal 1, old_status.exitstatus
      old_json = JSON.parse(old_out)
      assert_equal "rejected", old_json.fetch("status")
      assert_equal "stale_criteria_version", old_json.fetch("reason")

      missing_out, missing_err, missing_status = Open3.capture3(
        RbConfig.ruby, "tools/gap_50_release_gate.rb", "evaluate",
        "--input", File.join(directory, "missing.json"), chdir: ROOT
      )
      assert_equal 2, missing_status.exitstatus
      assert_empty missing_out
      assert_includes missing_err, "missing_file"
    end
  end

  # ---- Evidence record -----------------------------------------------------------------

  def test_gap_50_evidence_record_is_honest
    evidence_path = File.join(ROOT, "rails_formal/evidence/gap_50_evidence.json")
    evidence = JSON.parse(File.read(evidence_path, encoding: "utf-8"))
    assert_equal 50, evidence.fetch("issue_id")
    V::WORK_IDS.each do |work_id|
      assert_equal work_id, evidence.dig("criteria", work_id, "work_id")
    end
    assert_includes %w[not_run verified_locally_pending_clean_checkout_and_independent_review verified], evidence.fetch("status")
    refute_empty evidence.fetch("commands")
    evidence.fetch("commands").each do |command|
      if command.fetch("status") == "not_run"
        assert_nil command["exit_code"], command.inspect
      else
        assert_equal 0, command["exit_code"], command.inspect
      end
    end
    assert_equal 13, evidence.fetch("area_count")
    assert_equal false, evidence.dig("shared_files_modified", "value")
  end
end
