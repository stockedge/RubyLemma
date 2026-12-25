# frozen_string_literal: true

require "digest"
require "json"
require "time"
require_relative "gap_47_g33_adjudication"
require_relative "gap_47_independent_audit"
require_relative "gap_47_leak_free_input"
require_relative "generic_semantic_analyzer"
require_relative "verification_pipeline"

module RailsFormal
  # Issue #47 (RF47.W3): Leak-free symmetric OSS evaluator & multi-arm comparator.
  #
  # Runs `GenericSemanticAnalyzer` over leak-free, symmetrically constructed
  # real OSS inputs (zero access to `changed_lines`, `fix_commit`, or `ground_truth`),
  # stratifies metrics across `all`, `train_dev`, and pre-locked `holdout`,
  # and produces a unified comparative benchmark report via `VerificationPipeline.compare_arms`.
  module Gap47LeakFreeEvaluator
    SCHEMA_VERSION = 1
    KIND = "rails_formal_gap_47_leak_free_evaluation"
    ISSUE_ID = 47
    WORK_ID = "RF47.W3"

    PHASE1_KNOWN_8 = %w[
      lobsters_defect_02
      lobsters_defect_11
      lobsters_defect_12
      lobsters_defect_15
      lobsters_defect_19
      rubygems_org_defect_07
      chatwoot_defect_09
      chatwoot_defect_20
    ].freeze

    module_function

    def evaluate(targets:, source_loader:, holdout_split:, max_lines: 10_000, adjudications: nil)
      t0 = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      split_validation = Gap47LeakFreeInput.validate_holdout_split!(targets, holdout_split)
      external_adjudications = normalize_external_adjudications(adjudications)
      external_by_target = external_adjudications.group_by { |entry| entry["target_id"] }
      built = Gap47LeakFreeInput.build_symmetric_inputs(
        targets: targets,
        source_loader: source_loader,
        max_lines: max_lines
      )
      manifest = built.fetch("manifest")
      input_audit = Gap47IndependentAudit.inspect_input_generation(input_manifest: manifest)

      target_meta = targets.to_h { |t| [t.fetch("id"), t] }
      holdout_set = Array(holdout_split["holdout_ids"]).to_h { |id| [id, true] }

      per_target = built.fetch("inputs").map do |inp|
        tid = inp.fetch("target_id")
        meta = target_meta.fetch(tid)
        split_name = holdout_set[tid] ? "holdout" : "train_dev"

        if inp["status"] != "ok" || inp["snippet"].nil?
          {
            "target_id" => tid,
            "app_id" => inp["app_id"],
            "file_path" => inp["file_path"],
            "commit" => inp["commit"],
            "split" => split_name,
            "ground_truth" => meta["ground_truth"],
            "sha256_matched" => false,
            "outcome" => "unknown",
            "unknown_reason" => "source_unavailable",
            "decision_basis" => "fail_closed_source_unavailable",
            "status" => "source_unavailable",
            "finding_count" => 0,
            "findings" => [],
            "unsupported_count" => 0
          }
        else
          expected_sha = meta["source_sha256"].to_s
          sha_ok = !expected_sha.empty? && inp["source_sha256"] == expected_sha
          analysis = GenericSemanticAnalyzer.analyze_source(inp["snippet"], file_path: inp["file_path"])
          flagged = analysis["finding_count"].to_i.positive?
          unsupported_count = analysis["unsupported_count"].to_i

          external_for_target = external_by_target[tid] || []
          control_status =
            if meta["ground_truth"] == "defect"
              nil
            else
              normal_control_adjudication_status(meta, expected_sha, external_for_target)
            end
          control_evidence = control_status ? control_status["valid"] == true : false
          defect_candidate = meta["ground_truth"] == "defect" ? external_for_target.first : nil
          defect_binding_error = nil
          if defect_candidate && external_for_target.length == 1
            begin
              Gap47G33Adjudication.validate_binding!(
                defect_candidate,
                expected: { "target_id" => tid, "source_sha256" => expected_sha }
              )
            rescue Gap47G33Adjudication::BindingMismatch => error
              defect_binding_error = error.message
            end
          elsif defect_candidate && external_for_target.length > 1
            defect_binding_error = "ambiguous_adjudication_records_for_target"
          end

          outcome, unknown_reason, decision_basis =
            if !sha_ok
              reason = expected_sha.empty? ? "source_sha_missing" : "source_sha_mismatch"
              ["unknown", reason, "fail_closed_source_integrity"]
            elsif analysis["status"] == "parse_error"
              ["unknown", "parse_error", "fail_closed_parse_error"]
            elsif unsupported_count.positive? || analysis["status"] == "analyzed_with_unsupported_constructs"
              ["unknown", "unsupported_constructs", "fail_closed_unsupported_constructs"]
            elsif meta["ground_truth"] == "defect"
              if defect_binding_error
                ["unknown", "adjudication_binding_mismatch", "fail_closed_adjudication_binding_mismatch"]
              else
                [flagged ? "detected" : "missed", nil, "hash_bound_static_analysis"]
              end
            elsif !control_evidence
              if control_status.fetch("reason") == "unadjudicated_normal_control"
                ["unknown", "unadjudicated_normal_control", "fail_closed_unadjudicated_control"]
              else
                ["unknown", control_status.fetch("reason"), "fail_closed_invalid_adjudication"]
              end
            else
              [flagged ? "false_positive" : "true_negative", nil, "independent_control_evidence"]
            end

          adjudication_status =
            if control_status
              control_evidence ? "valid_g33_true_negative" : control_status.fetch("reason")
            elsif defect_binding_error
              "adjudication_binding_mismatch"
            elsif defect_candidate
              "valid_g33_bound"
            end
          adjudication_errors =
            if control_status && !control_evidence
              control_status["errors"]
            elsif defect_binding_error
              [defect_binding_error]
            end

          {
            "target_id" => tid,
            "app_id" => inp["app_id"],
            "file_path" => inp["file_path"],
            "commit" => inp["commit"],
            "split" => split_name,
            "ground_truth" => meta["ground_truth"],
            "sha256_matched" => sha_ok,
            "outcome" => outcome,
            "unknown_reason" => unknown_reason,
            "decision_basis" => decision_basis,
            "adjudication_status" => adjudication_status,
            "adjudication_errors" => adjudication_errors,
            "adjudicated_verdict" => defect_candidate && defect_binding_error.nil? ? defect_candidate["verdict"] : nil,
            "status" => analysis["status"],
            "finding_count" => analysis["finding_count"].to_i,
            "check_ids" => analysis["findings"].map { |f| f["check_id"] }.uniq.sort,
            "findings" => analysis["findings"].first(5),
            "unsupported_count" => unsupported_count
          }
        end
      end

      elapsed = (Process.clock_gettime(Process::CLOCK_MONOTONIC) - t0).round(4)

      strata = {
        "all" => summarize_stratum("generic_prism_semantic_all", per_target),
        "train_dev" => summarize_stratum("generic_prism_semantic_train_dev", per_target.select { |r| r["split"] == "train_dev" }),
        "holdout" => summarize_stratum("generic_prism_semantic_holdout", per_target.select { |r| r["split"] == "holdout" })
      }

      unknown_holdout_candidates = per_target.select do |r|
        r["split"] == "holdout" &&
          r["ground_truth"] == "defect" &&
          r["outcome"] == "detected" &&
          !PHASE1_KNOWN_8.include?(r["target_id"])
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "issue_id" => ISSUE_ID,
        "work_id" => WORK_ID,
        "executed_at" => Time.now.utc.iso8601,
        "elapsed_seconds" => elapsed,
        "input_generation_manifest" => manifest,
        "input_generation_audit" => input_audit,
        "adjudication_schema_version" => Gap47G33Adjudication::SCHEMA_VERSION,
        "external_adjudications_supplied" => external_adjudications.length,
        "normal_control_adjudicated_count" => per_target.count { |r| r["ground_truth"] == "normal" && r["decision_basis"] == "independent_control_evidence" },
        "normal_control_unadjudicated_count" => per_target.count { |r| r["ground_truth"] == "normal" && r["unknown_reason"] == "unadjudicated_normal_control" },
        "holdout_split_sha256" => holdout_split["split_sha256"],
        "holdout_split_validation" => split_validation,
        "sha256_verified_count" => per_target.count { |r| r["sha256_matched"] },
        "total_targets" => per_target.length,
        "targets_with_unsupported_constructs" => per_target.count { |r| r["unsupported_count"].to_i.positive? },
        "unknown_by_reason" => per_target.select { |r| r["outcome"] == "unknown" }.group_by { |r| r["unknown_reason"] }.transform_values(&:length),
        "decision_basis_counts" => per_target.group_by { |r| r["decision_basis"] }.transform_values(&:length),
        "strata" => strata,
        "unknown_holdout_candidates" => unknown_holdout_candidates,
        "per_target" => per_target
      }
    end

    def normalize_external_adjudications(adjudications)
      return [] if adjudications.nil?

      if adjudications.is_a?(Hash)
        Gap47G33Adjudication.validate_document!(adjudications).fetch("entries")
      elsif adjudications.is_a?(Array)
        Gap47G33Adjudication.validate_records!(adjudications)
      else
        raise Gap47G33Adjudication::InvalidAdjudication,
              "adjudications must be an array or document object"
      end
    rescue Gap47G33Adjudication::InvalidAdjudication => error
      raise ArgumentError, error.message
    end

    def normal_control_adjudication_status(meta, expected_sha, external_records)
      if external_records.length > 1
        return { "valid" => false, "reason" => "ambiguous_adjudication_records_for_target", "errors" => ["multiple external adjudications for target"] }
      end

      unless external_records.empty?
        record = external_records.first
        begin
          Gap47G33Adjudication.validate_binding!(
            record,
            expected: { "target_id" => meta["id"].to_s, "source_sha256" => expected_sha.to_s }
          )
        rescue Gap47G33Adjudication::BindingMismatch => error
          return { "valid" => false, "reason" => "adjudication_binding_mismatch", "errors" => [error.message] }
        end
        if record["verdict"].to_s != "true_negative"
          return { "valid" => false, "reason" => "verdict_not_normal_control_confirmed", "errors" => [] }
        end

        return { "valid" => true, "reason" => "external_g33_adjudication", "errors" => [] }
      end

      evidence = meta["independent_evidence"]
      return { "valid" => false, "reason" => "unadjudicated_normal_control", "errors" => [] } if evidence.nil?
      unless evidence.is_a?(Hash)
        return { "valid" => false, "reason" => "invalid_adjudication", "errors" => ["independent_evidence must be an object"] }
      end

      begin
        record = Gap47G33Adjudication.validate_record!(evidence)
      rescue Gap47G33Adjudication::InvalidAdjudication => error
        return { "valid" => false, "reason" => "invalid_adjudication", "errors" => [error.message] }
      end

      begin
        Gap47G33Adjudication.validate_binding!(
          record,
          expected: { "target_id" => meta["id"].to_s, "source_sha256" => expected_sha.to_s }
        )
      rescue Gap47G33Adjudication::BindingMismatch => error
        return { "valid" => false, "reason" => "adjudication_binding_mismatch", "errors" => [error.message] }
      end

      unless record["verdict"].to_s == "true_negative"
        return { "valid" => false, "reason" => "verdict_not_normal_control_confirmed", "errors" => [] }
      end

      { "valid" => true, "reason" => "meta_g33_evidence", "errors" => [] }
    end

    def independent_normal_evidence?(meta, expected_sha)
      normal_control_adjudication_status(meta, expected_sha, [])["valid"] == true
    end

    def summarize_stratum(arm_id, rows)
      tp = rows.count { |r| r["outcome"] == "detected" }
      fp = rows.count { |r| r["outcome"] == "false_positive" }
      fn = rows.count { |r| r["outcome"] == "missed" }
      tn = rows.count { |r| r["outcome"] == "true_negative" }
      unk = rows.count { |r| r["outcome"] == "unknown" }

      VerificationPipeline.compare_arms([
        {
          "arm_id" => arm_id,
          "tp" => tp,
          "fp" => fp,
          "fn" => fn,
          "tn" => tn,
          "unknown" => unk,
          "not_run" => 0,
          "cost_usd_per_target" => 0.0
        }
      ]).fetch("arms").first
    end

    def build_comparative_benchmark(leak_free_eval:, audit_v2_doc:, legacy_compare_doc:)
      all_prism = leak_free_eval.dig("strata", "all")
      holdout_prism = leak_free_eval.dig("strata", "holdout")

      ds = audit_v2_doc.fetch("scoring")
      ds_counts = ds.fetch("counts")
      ds_tp = ds_counts.fetch("exact_root_cause_match")
      # For strict root-cause comparison on the 100 defects + 20 controls:
      # TP=8, FN=100-5(unknown)-8=87, FP_controls=3, TN_controls=11, unknown=11
      ds_strict_fn = 100 - ds_counts.fetch("defect_unknown") - ds_tp

      legacy_rf_rows = Array(legacy_compare_doc["rows"]).select { |r| r["method"] == "rails_formal" }
      rf_tp = legacy_rf_rows.count { |r| r["outcome"] == "detected" }
      rf_fp = legacy_rf_rows.count { |r| r["outcome"] == "false_positive" }
      rf_fn = legacy_rf_rows.count { |r| r["outcome"] == "missed" }
      rf_tn = legacy_rf_rows.count { |r| r["outcome"] == "true_negative" }
      rf_unk = legacy_rf_rows.count { |r| r["outcome"] == "unknown" }

      arms = [
        {
          "arm_id" => "generic_prism_semantic_leak_free_all_120",
          "tp" => all_prism.dig("counts", "tp"),
          "fp" => all_prism.dig("counts", "fp"),
          "fn" => all_prism.dig("counts", "fn"),
          "tn" => all_prism.dig("counts", "tn"),
          "unknown" => all_prism.dig("counts", "unknown"),
          "not_run" => 0,
          "cost_usd_per_target" => 0.0
        },
        {
          "arm_id" => "generic_prism_semantic_leak_free_holdout_30",
          "tp" => holdout_prism.dig("counts", "tp"),
          "fp" => holdout_prism.dig("counts", "fp"),
          "fn" => holdout_prism.dig("counts", "fn"),
          "tn" => holdout_prism.dig("counts", "tn"),
          "unknown" => holdout_prism.dig("counts", "unknown"),
          "not_run" => 0,
          "cost_usd_per_target" => 0.0
        },
        {
          "arm_id" => "rails_formal_legacy_deterministic_120",
          "tp" => rf_tp,
          "fp" => rf_fp,
          "fn" => rf_fn,
          "tn" => rf_tn,
          "unknown" => rf_unk,
          "not_run" => 0,
          "cost_usd_per_target" => 0.0
        },
        {
          "arm_id" => "deepseek_pr234_strict_root_cause_120_with_leakage_caveat",
          "tp" => ds_tp,
          "fp" => ds_counts.fetch("false_positive"),
          "fn" => ds_strict_fn,
          "tn" => ds_counts.fetch("true_negative"),
          "unknown" => ds_counts.fetch("defect_unknown") + ds_counts.fetch("control_unknown"),
          "not_run" => 0,
          "cost_usd_per_target" => 0.001
        },
        { "arm_id" => "rspec_baseline_120", "tp" => 0, "fp" => 0, "fn" => 0, "tn" => 0, "unknown" => 0, "not_run" => 120 },
        { "arm_id" => "smt_arm_120", "tp" => 0, "fp" => 0, "fn" => 0, "tn" => 0, "unknown" => 0, "not_run" => 120 },
        { "arm_id" => "quint_arm_120", "tp" => 0, "fp" => 0, "fn" => 0, "tn" => 0, "unknown" => 0, "not_run" => 120 },
        { "arm_id" => "lean_arm_120", "tp" => 0, "fp" => 0, "fn" => 0, "tn" => 0, "unknown" => 0, "not_run" => 120 }
      ]

      VerificationPipeline.compare_arms(arms).merge(
        "issue_id" => ISSUE_ID,
        "work_id" => WORK_ID,
        "caveats" => [
          "generic_prism_semantic_* arms report static SuspectedDefect candidates without per-target root-cause adjudication; they are NOT ConfirmedDefect counts.",
          "deepseek_pr234_strict_root_cause_120_with_leakage_caveat had input_generation_audit=leakage_detected (changed_lines windowing) and 30 unrelated warnings excluded from TP.",
          "rspec_baseline_120, smt_arm_120, quint_arm_120, and lean_arm_120 are honestly reported as not_run (120/120)."
        ]
      )
    end
  end
end
