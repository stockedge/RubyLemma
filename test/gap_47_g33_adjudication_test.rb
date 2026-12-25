# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gap_47_g33_adjudication"
require_relative "../lib/rails_formal/gap_47_leak_free_evaluator"
require_relative "../lib/rails_formal/gap_47_independent_audit"
require_relative "../lib/rails_formal/gap_47_comparative_arms"

class Gap47G33AdjudicationTest < Minitest::Test
  A = RailsFormal::Gap47G33Adjudication
  E = RailsFormal::Gap47LeakFreeEvaluator
  AUDIT = RailsFormal::Gap47IndependentAudit
  C = RailsFormal::Gap47ComparativeArms
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "tools", "gap_47_g33_benchmark.rb")
  DATA_DIR = File.join(ROOT, "external_evaluations", "oss_5apps_100defects")

  def sha(text)
    Digest::SHA256.hexdigest(text.to_s)
  end

  def valid_record(target_id: "t1", source_sha256: sha("source-t1"), verdict: "exact_root_cause_match",
                   adjudicator: "independent_reviewer", model: "eval_model", run_id: "run-1")
    {
      "target_id" => target_id,
      "root_cause_id" => "rc-#{target_id}",
      "model" => model,
      "run_id" => run_id,
      "source_sha256" => source_sha256,
      "ai_response_sha256" => sha("ai-response-#{target_id}"),
      "verdict" => verdict,
      "adjudicator" => adjudicator,
      "adjudication_version" => "3.3.0",
      "target_specification" => "SPEC-#{target_id}",
      "rationale" => "Independently verified expected vs observed behavior.",
      "independent_spec_basis" => {
        "specification_id" => "SPEC-#{target_id}",
        "source" => "existing_regression_test",
        "source_revision" => "rev-1",
        "specification_sha256" => sha("spec-#{target_id}"),
        "independent_approval" => {
          "approval_id" => "approval-#{target_id}",
          "approver" => "independent_maintainer",
          "approver_role" => "maintainer",
          "source" => "independent_review_record",
          "approved_at" => "2026-12-18T00:00:00Z",
          "approval_record_sha256" => sha("approval-record-#{target_id}"),
          "independent_of_producer" => true
        }
      },
      "reachable_initial_state" => {
        "description" => "reachable initial state at pinned commit",
        "reachability_basis" => "constructed from repository commit"
      },
      "minimal_input" => {
        "input" => "minimal input #{target_id}",
        "minimality_basis" => "deterministic reducer result"
      },
      "expected_result" => "expected result",
      "observed_result" => "observed result",
      "real_environment_reproduction" => {
        "executed" => true,
        "environment" => "CRuby 4.0.10 unit fixture environment",
        "command" => "ruby test/gap_47_g33_adjudication_test.rb",
        "reproduced_at" => "2026-12-18T00:00:00Z",
        "reproduction_sha256" => sha("repro-#{target_id}")
      },
      "root_cause" => "root cause matches cited fix evidence",
      "regression_test" => {
        "test_id" => "reg-#{target_id}",
        "path" => "test/regression_test.rb",
        "sha256" => sha("regression-#{target_id}")
      },
      "pre_fix_failure_observed" => true,
      "post_fix_success_observed" => true
    }
  end

  def cli(*args)
    Open3.capture3(RbConfig.ruby, CLI, *args)
  end

  def test_strict_schema_accepts_complete_g33_record_and_rejects_every_missing_field
    record = valid_record
    validated = A.validate_record!(record)
    assert_equal "t1", validated["target_id"]
    assert_match(/\A[0-9a-f]{64}\z/, A.record_sha256(validated))

    A::REQUIRED_FIELDS.each do |field|
      incomplete = record.reject { |key, _value| key == field }
      error = assert_raises(A::InvalidAdjudication) do
        A.validate_record!(incomplete)
      end
      assert_includes error.message, field
      refute A.valid_record?(incomplete)
    end

    minimal_legacy = {
      "target_id" => "t1", "model" => "eval_model", "run_id" => "run-1",
      "source_sha256" => sha("source-t1"), "ai_response_sha256" => sha("ai"),
      "verdict" => "exact_root_cause_match", "adjudicator" => "independent_reviewer",
      "adjudication_version" => "1.0.0", "target_specification" => "SPEC-1",
      "rationale" => "old minimal schema"
    }
    legacy_error = assert_raises(A::InvalidAdjudication) { A.validate_record!(minimal_legacy) }
    assert_includes legacy_error.message, "independent_spec_basis"
  end

  def test_rejects_invented_incomplete_and_self_declared_evidence
    base = valid_record

    not_executed = JSON.parse(JSON.generate(base))
    not_executed["real_environment_reproduction"]["executed"] = false
    err = assert_raises(A::InvalidAdjudication) { A.validate_record!(not_executed) }
    assert_includes err.message, "executed_must_be_true"

    simulated = JSON.parse(JSON.generate(base))
    simulated["real_environment_reproduction"]["simulated"] = true
    err = assert_raises(A::InvalidAdjudication) { A.validate_record!(simulated) }
    assert_includes err.message, "simulated_or_model_only_not_accepted"

    pre_fix_false = JSON.parse(JSON.generate(base))
    pre_fix_false["pre_fix_failure_observed"] = false
    err = assert_raises(A::InvalidAdjudication) { A.validate_record!(pre_fix_false) }
    assert_includes err.message, "pre_fix_failure_observed_must_be_true"

    bad_regression = JSON.parse(JSON.generate(base))
    bad_regression["regression_test"]["sha256"] = "not-a-digest"
    err = assert_raises(A::InvalidAdjudication) { A.validate_record!(bad_regression) }
    assert_includes err.message, "sha256_must_be_64_hex"

    non_independent = JSON.parse(JSON.generate(base))
    non_independent["independent_spec_basis"]["source"] = "ai_hypothesis"
    err = assert_raises(A::InvalidAdjudication) { A.validate_record!(non_independent) }
    assert_includes err.message, "non_independent_source"

    self_declared = JSON.parse(JSON.generate(base))
    self_declared["independent_spec_basis"]["independent_approval"] = {
      "approval_status" => "independently_approved",
      "self_declared" => true
    }
    err = assert_raises(A::InvalidAdjudication) { A.validate_record!(self_declared) }
    assert_includes err.message, "self_declared_approval_not_independent"

    self_approver = JSON.parse(JSON.generate(base))
    self_approver["independent_spec_basis"]["independent_approval"]["approver"] = "self"
    err = assert_raises(A::InvalidAdjudication) { A.validate_record!(self_approver) }
    assert_includes err.message, "self_or_automated_approver_rejected"

    same_as_adjudicator = JSON.parse(JSON.generate(base))
    same_as_adjudicator["independent_spec_basis"]["independent_approval"]["approver"] = "independent_reviewer"
    err = assert_raises(A::InvalidAdjudication) { A.validate_record!(same_as_adjudicator) }
    assert_includes err.message, "approver_must_be_independent_of_adjudicator"

    marked = JSON.parse(JSON.generate(base))
    marked["self_declared"] = true
    err = assert_raises(A::InvalidAdjudication) { A.validate_record!(marked) }
    assert_includes err.message, "forbidden_fabrication_marker"
  end

  def test_auto_discovery_self_declared_approval_is_rejected_but_external_approval_record_is_valid
    self_declared = {
      "specification" => {
        "approval_status" => "independently_approved",
        "approval" => { "approval_status" => "independently_approved" }
      }
    }
    assert_equal false, A.auto_discovery_independent?(self_declared)
    err = assert_raises(A::InvalidAdjudication) { A.validate_auto_discovery_independence!(self_declared) }
    assert_match(/self_declared_approval|missing_required_field|must_be_an_object/, err.message)

    only_status = { "specification" => { "approval_status" => "independently_approved" } }
    assert_equal false, A.auto_discovery_independent?(only_status)
    status_error = assert_raises(A::InvalidAdjudication) { A.validate_auto_discovery_independence!(only_status) }
    assert_match(/self_declared_approval_status_alone_is_not_independent/, status_error.message)

    saved_auto_discovery_path = File.join(
      ROOT, "external_evaluations", "holdout_auto_discovery",
      "lobsters_comment_global_state_leak", "evidence.json"
    )
    saved = JSON.parse(File.read(saved_auto_discovery_path, encoding: "utf-8"))
    assert_equal "independently_approved", saved.dig("specification", "approval_status")
    assert_equal false, A.auto_discovery_independent?(saved)

    external = {
      "specification" => {
        "approval_status" => "independently_approved",
        "independent_approval" => {
          "approval_id" => "approval-ext-1",
          "approver" => "external_maintainer",
          "approver_role" => "maintainer",
          "source" => "signed_review_record",
          "approved_at" => "2026-12-18T00:00:00Z",
          "approval_record_sha256" => sha("external-approval"),
          "independent_of_producer" => true
        }
      },
      "producer" => "auto_discovery_tool"
    }
    assert_equal true, A.auto_discovery_independent?(external)
    assert_equal true, A.validate_auto_discovery_independence!(external)

    same_producer = JSON.parse(JSON.generate(external))
    same_producer["specification"]["independent_approval"]["approver"] = "auto_discovery_tool"
    assert_equal false, A.auto_discovery_independent?(same_producer)
  end

  def test_binding_mismatch_is_rejected
    record = valid_record(target_id: "t1", source_sha256: sha("source-t1"))
    assert_equal true, A.validate_binding!(record, expected: { "target_id" => "t1", "source_sha256" => sha("source-t1") })

    err = assert_raises(A::BindingMismatch) do
      A.validate_binding!(record, expected: { "target_id" => "t1", "source_sha256" => sha("other-source") })
    end
    assert_includes err.message, "source_sha256"

    err2 = assert_raises(A::BindingMismatch) do
      A.validate_binding!(record, expected: { "target_id" => "other-target" })
    end
    assert_includes err2.message, "target_id"
  end

  def test_evaluator_fails_closed_without_adjudication_and_uses_strict_adjudications_when_present
    clean = "class Clean\n  def f; 1 + 1; end\nend\n"
    flagged = "class Flagged\n  def f; params[:q].strip; end\nend\n"
    unsupported_normal = "class NormalDyn\n  def g; send(:other); end\nend\n"
    dirty_id = "u_dirty_control"

    targets = [
      {
        "id" => "u_clean_control", "app_id" => "app_a", "file_path" => "clean.rb",
        "commit" => "c1", "ground_truth" => "normal", "source_sha256" => sha(clean)
      },
      {
        "id" => dirty_id, "app_id" => "app_b", "file_path" => "flagged.rb",
        "commit" => "c1", "ground_truth" => "normal", "source_sha256" => sha(flagged)
      },
      {
        "id" => "u_unsupported_control", "app_id" => "app_c", "file_path" => "dyn.rb",
        "commit" => "c1", "ground_truth" => "normal",
        "source_sha256" => sha(unsupported_normal),
        "independent_evidence" => valid_record(
          target_id: "u_unsupported_control",
          source_sha256: sha(unsupported_normal),
          verdict: "true_negative"
        )
      }
    ]
    sources = {
      "u_clean_control" => clean,
      "u_dirty_control" => flagged,
      "u_unsupported_control" => unsupported_normal
    }
    split = RailsFormal::Gap47LeakFreeInput.split_holdout(
      targets, holdout_ratio: 0.3,
      app_splits: { "app_a" => "development", "app_b" => "development", "app_c" => "holdout" }
    )

    without = E.evaluate(
      targets: targets,
      holdout_split: split,
      source_loader: ->(sanitized) { sources[sanitized["target_id"]] }
    )
    rows_without = without["per_target"].to_h { |row| [row["target_id"], row] }
    assert_equal "unknown", rows_without["u_clean_control"]["outcome"]
    assert_equal "unadjudicated_normal_control", rows_without["u_clean_control"]["unknown_reason"]
    assert_equal "unknown", rows_without[dirty_id]["outcome"]
    assert_equal "unadjudicated_normal_control", rows_without[dirty_id]["unknown_reason"]
    assert_equal "unknown", rows_without["u_unsupported_control"]["outcome"]
    assert_equal "unsupported_constructs", rows_without["u_unsupported_control"]["unknown_reason"]
    assert_equal 3, without.dig("strata", "all", "counts", "unknown")
    assert_equal 0, without.dig("strata", "all", "counts", "tn")
    assert_equal 0, without.dig("strata", "all", "counts", "fp")
    assert_equal 2, without["normal_control_unadjudicated_count"]

    adjudications = {
      "schema_version" => A::SCHEMA_VERSION,
      "kind" => "rails_formal_gap_47_g33_adjudications",
      "entries" => [
        valid_record(target_id: "u_clean_control", source_sha256: sha(clean), verdict: "true_negative"),
        valid_record(target_id: dirty_id, source_sha256: sha(flagged), verdict: "true_negative")
      ]
    }
    with = E.evaluate(
      targets: targets,
      holdout_split: split,
      source_loader: ->(sanitized) { sources[sanitized["target_id"]] },
      adjudications: adjudications
    )
    rows_with = with["per_target"].to_h { |row| [row["target_id"], row] }
    assert_equal "true_negative", rows_with["u_clean_control"]["outcome"]
    assert_equal "independent_control_evidence", rows_with["u_clean_control"]["decision_basis"]
    assert_equal "valid_g33_true_negative", rows_with["u_clean_control"]["adjudication_status"]
    assert_equal "false_positive", rows_with[dirty_id]["outcome"]
    assert_equal "independent_control_evidence", rows_with[dirty_id]["decision_basis"]
    assert_equal "unknown", rows_with["u_unsupported_control"]["outcome"]
    assert_equal "unsupported_constructs", rows_with["u_unsupported_control"]["unknown_reason"]
    assert_equal 1, with.dig("strata", "all", "counts", "tn")
    assert_equal 1, with.dig("strata", "all", "counts", "fp")
    assert_equal 1, with.dig("strata", "all", "counts", "unknown")
    assert_equal 2, with["normal_control_adjudicated_count"]
    assert_equal 2, with["external_adjudications_supplied"]
  end

  def test_evaluator_treats_minimal_or_mismatched_adjudication_as_unknown_not_tn
    clean = "class Clean\n  def f; 1 + 1; end\nend\n"
    minimal_evidence = {
      "verdict" => "true_negative",
      "adjudicator" => "independent_reviewer",
      "evidence_id" => "legacy-ctrl",
      "target_id" => "u_min",
      "source" => "manual_review"
    }
    targets = [
      {
        "id" => "u_min", "app_id" => "app_a", "file_path" => "a.rb",
        "commit" => "c1", "ground_truth" => "normal",
        "source_sha256" => sha(clean), "independent_evidence" => minimal_evidence
      },
      {
        "id" => "u_mismatch", "app_id" => "app_b", "file_path" => "b.rb",
        "commit" => "c1", "ground_truth" => "normal", "source_sha256" => sha(clean)
      }
    ]
    split = RailsFormal::Gap47LeakFreeInput.split_holdout(
      targets, holdout_ratio: 0.3,
      app_splits: { "app_a" => "development", "app_b" => "holdout" }
    )
    wrong_binding = valid_record(
      target_id: "u_mismatch",
      source_sha256: sha("different-source"),
      verdict: "true_negative"
    )
    result = E.evaluate(
      targets: targets,
      holdout_split: split,
      source_loader: ->(_sanitized) { clean },
      adjudications: [wrong_binding]
    )
    rows = result["per_target"].to_h { |row| [row["target_id"], row] }
    assert_equal "unknown", rows["u_min"]["outcome"]
    assert_equal "invalid_adjudication", rows["u_min"]["unknown_reason"]
    assert_equal "unknown", rows["u_mismatch"]["outcome"]
    assert_equal "adjudication_binding_mismatch", rows["u_mismatch"]["unknown_reason"]
    assert_equal 0, result.dig("strata", "all", "counts", "tn")
    assert_equal 2, result.dig("strata", "all", "counts", "unknown")

    invalid_record = valid_record(target_id: "u_min", source_sha256: sha(clean), verdict: "true_negative")
    invalid_record.delete("regression_test")
    error = assert_raises(ArgumentError) do
      E.evaluate(
        targets: targets,
        holdout_split: split,
        source_loader: ->(_sanitized) { clean },
        adjudications: [invalid_record]
      )
    end
    assert_includes error.message, "regression_test"
  end

  def test_saved_legacy_adjudications_are_labeled_incomplete_not_g33_complete
    item = {
      "target_id" => "t1", "root_cause_id" => "rc:t1", "ground_truth" => "defect",
      "outcome" => "detected", "source_sha256" => sha("src"),
      "ai" => { "flagged" => true, "defect_class" => "logic_bug", "reason" => "real bug" }
    }
    minimal = {
      "target_id" => "t1", "model" => "m", "run_id" => "r",
      "source_sha256" => sha("src"), "ai_response_sha256" => AUDIT.canonical_response_sha256(item["ai"]),
      "verdict" => "exact_root_cause_match", "adjudicator" => "reviewer",
      "adjudication_version" => "1.0.0", "target_specification" => "SPEC-1",
      "rationale" => "old minimal adjudication"
    }
    assert_raises(ArgumentError) do
      AUDIT.score_run_with_adjudications(
        run_items: [item], adjudications: [minimal], model: "m", run_id: "r"
      )
    end
    legacy = AUDIT.score_run_with_adjudications(
      run_items: [item], adjudications: [minimal], model: "m", run_id: "r",
      adjudication_schema: :legacy
    )
    assert_equal false, legacy["g33_evidence_complete"]
    assert_equal "legacy_v1_incomplete_g33_evidence_fields", legacy["adjudication_schema"]
    assert_equal 1, legacy.dig("root_cause_strict", "confirmed_root_cause_tp")

    saved_report = AUDIT.audit_saved_pr234(
      data_dir: DATA_DIR,
      adjudications_path: File.join(DATA_DIR, "adjudications", "pr234_deepseek_adjudications.json"),
      pr233_path: File.join(DATA_DIR, "runs", "pr233_ai_review.json"),
      input_script_path: File.join(ROOT, "tools", "run_gap47_workers_ai_review.rb")
    )
    assert_equal false, saved_report["g33_evidence_complete"]
    assert_equal false, saved_report.dig("scoring", "g33_evidence_complete")
  end

  def test_gap_47_evidence_records_g3_unknown_and_not_run_status_honestly
    evidence = JSON.parse(File.read(File.join(ROOT, "rails_formal", "evidence", "gap_47_evidence.json"), encoding: "utf-8"))
    g3 = evidence.fetch("g3_gap_closure_local_status")
    schema = g3.fetch("adjudication_schema")
    assert_equal 0, schema["checked_in_g33_adjudication_records"]
    assert_equal 0, schema["normal_controls_adjudicated"]
    assert_equal "unknown_unadjudicated_normal_controls", schema["tn_fpr_balanced_accuracy_status"]
    assert_equal false, schema["saved_pr234_adjudications_g33_complete"]
    assert_equal true, schema["saved_auto_discovery_approval_is_self_declared_only"]

    arms = g3.fetch("comparative_arms")
    assert_equal "not_run", arms["status"]
    assert_equal C::REQUIRED_ARMS.sort, arms.fetch("arms_status").keys.sort
    assert arms.fetch("arms_status").values.all? { |value| value == "not_run" }
    assert_equal false, arms["supremacy_claim_allowed"]
    assert_equal false, arms.dig("preregistered_fp_budget", "retroactive_application_allowed")

    unsupported = g3.fetch("unsupported_construct_targets")
    assert_equal 17, unsupported["count"]
    assert_equal "unknown_unsupported_constructs", unsupported["status"]
    assert_equal false, unsupported["reclassified"]
  end

  def test_cli_validates_adjudications_strictly
    Dir.mktmpdir("gap47-g33-cli-") do |dir|
      valid_path = File.join(dir, "valid.json")
      File.write(valid_path, JSON.generate({
        "schema_version" => A::SCHEMA_VERSION,
        "kind" => "rails_formal_gap_47_g33_adjudications",
        "entries" => [valid_record]
      }))
      stdout, stderr, status = cli("validate-adjudications", "--input", valid_path)
      assert_equal 0, status.exitstatus, stderr
      parsed = JSON.parse(stdout)
      assert_equal "valid", parsed["status"]
      assert_equal 1, parsed["validated_count"]
      assert_match(/\A[0-9a-f]{64}\z/, parsed.dig("entries", 0, "record_sha256"))

      invalid = valid_record
      invalid.delete("minimal_input")
      invalid_path = File.join(dir, "invalid.json")
      File.write(invalid_path, JSON.generate({
        "schema_version" => A::SCHEMA_VERSION,
        "kind" => "rails_formal_gap_47_g33_adjudications",
        "entries" => [invalid]
      }))
      _stdout, stderr, status = cli("validate-adjudications", "--input", invalid_path)
      assert_equal 2, status.exitstatus
      assert_includes stderr, "minimal_input"
    end
  end
end
