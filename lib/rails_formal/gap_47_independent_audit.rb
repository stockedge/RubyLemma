# frozen_string_literal: true

require "digest"
require "json"
require "time"
require_relative "gap_47_g33_adjudication"

module RailsFormal
  # Issue #47 (RF47.W1 / Phase 0 Benchmark Reconstruction):
  # Independent audit and root-cause-level scoring over saved evaluation runs
  # (PR #233 and PR #234) without embedding any hardcoded answer IDs or
  # hardcoded leakage booleans.
  #
  # Design invariants:
  # - Zero hardcoded ground-truth / exact-match ID lists inside the scorer.
  # - External adjudication records bind (target_id, ai_response_sha256,
  #   source_sha256, model, run_id) plus adjudicator, rationale, target_spec,
  #   and adjudication_version.
  # - Missing adjudication -> `unreviewed` (never coerced to TP or unrelated).
  # - Hash/model/run mismatch -> `adjudication_mismatch` (old verdict rejected).
  # - Duplicate notifications sharing the same `root_cause_id` are deduplicated
  #   when computing `unique_root_cause_tp`.
  # - Leakage & symmetry audit inspects real input-generation script/manifest
  #   evidence; missing evidence yields `status: "unknown"`, `safe_confirmed: false`.
  module Gap47IndependentAudit
    SCHEMA_VERSION = 1
    KIND = "rails_formal_gap_47_independent_audit_v2"
    ISSUE_ID = 47
    WORK_ID = "RF47.W1"

    ADJUDICATION_VERDICTS = Gap47G33Adjudication::DEFECT_VERDICTS

    LEGACY_ADJUDICATION_VERDICTS = %w[
      exact_root_cause_match
      partial_match
      unrelated_warning
    ].freeze

    ITEM_CATEGORIES = %w[
      actual_defect
      spec_change
      refactoring
      feature_addition
      performance_improvement
      unreproducible
      pending_review
    ].freeze

    REQUIRED_ADJUDICATION_KEYS = Gap47G33Adjudication::REQUIRED_FIELDS

    # Minimal historical schema used only to read the already-archived PR #234
    # adjudication file, which predates full G3.3 evidence fields. New input
    # must pass REQUIRED_ADJUDICATION_KEYS (full G3.3 schema).
    LEGACY_REQUIRED_ADJUDICATION_KEYS = %w[
      target_id
      model
      run_id
      source_sha256
      ai_response_sha256
      verdict
      adjudicator
      adjudication_version
      target_specification
      rationale
    ].freeze

    module_function

    def sha256_file(path)
      Digest::SHA256.file(path).hexdigest
    end

    def canonical_response_sha256(ai_obj)
      h = ai_obj.is_a?(Hash) ? ai_obj.transform_keys(&:to_s) : {}
      payload = {
        "flagged" => h["flagged"],
        "defect_class" => h["defect_class"].to_s,
        "reason" => h["reason"].to_s
      }
      Digest::SHA256.hexdigest(JSON.generate(payload))
    end

    def wilson_ci95(successes, total, z = 1.96)
      return nil unless total.to_i.positive?

      n = total.to_f
      p = successes.to_f / n
      denom = 1.0 + ((z * z) / n)
      center = (p + ((z * z) / (2.0 * n))) / denom
      margin = z * Math.sqrt(((p * (1.0 - p)) + ((z * z) / (4.0 * n))) / n) / denom
      {
        "lower" => [center - margin, 0.0].max.round(6),
        "upper" => [center + margin, 1.0].min.round(6)
      }
    end

    # Inspects real input-generation code or saved input-generation manifest
    # evidence for future-fix leakage and defect/control window asymmetry.
    # Missing evidence MUST return `status: "unknown"`, `safe_confirmed: false`.
    def inspect_input_generation(script_path: nil, input_manifest: nil)
      has_script = script_path && File.file?(script_path)
      has_manifest = input_manifest.is_a?(Hash) && !input_manifest.empty?

      unless has_script || has_manifest
        return {
          "status" => "unknown",
          "leakage_detected" => nil,
          "symmetric" => nil,
          "safe_confirmed" => false,
          "reason" => "missing_input_generation_evidence",
          "violations" => [],
          "symmetry_mismatches" => []
        }
      end

      violations = []
      symmetry_mismatches = []
      inspected_sources = []

      if has_script
        src = File.read(script_path, encoding: "utf-8")
        inspected_sources << { "kind" => "script", "path" => script_path, "sha256" => Digest::SHA256.hexdigest(src) }
        if src.match?(/\bchanged_lines\b/)
          violations << "script_references_future_changed_lines"
        end
        if src.match?(/\b(?:after_commit|fix_commit)\b/) || src.match?(/\[["']patch["']\]/)
          violations << "script_references_future_fix_commit_or_patch"
        end
        if src.match?(/snippet.*\bground_truth\b|\bsubject\b.*snippet/i)
          violations << "script_references_ground_truth_or_subject_in_prompt"
        end
        # Detect asymmetric fallback (e.g., `return lines.first(80) if changed_lines.empty?`)
        if src.match?(/changed_lines\.empty\?/) && src.match?(/lines\.first\(/)
          symmetry_mismatches << {
            "field" => "window_strategy",
            "detail" => "script uses different windowing when changed_lines is empty (controls) vs non-empty (defects)"
          }
        end
      end

      if has_manifest
        m = input_manifest.transform_keys(&:to_s)
        inspected_sources << { "kind" => "manifest", "sha256" => Digest::SHA256.hexdigest(JSON.generate(m)) }
        violations << "manifest_uses_future_changed_lines" if m["uses_future_changed_lines"] == true
        violations << "manifest_uses_after_commit_or_patch" if m["uses_after_commit_or_patch"] == true
        violations << "manifest_includes_ground_truth" if m["includes_ground_truth_or_commit_subject"] == true
        if m["defect_window_strategy"] != m["control_window_strategy"]
          symmetry_mismatches << {
            "field" => "window_strategy",
            "defect_value" => m["defect_window_strategy"],
            "control_value" => m["control_window_strategy"]
          }
        end
      end

      leakage = !violations.empty?
      symmetric = symmetry_mismatches.empty?
      status =
        if leakage
          "leakage_detected"
        elsif !symmetric
          "asymmetry_detected"
        else
          "verified_no_leakage_in_inspected_evidence"
        end

      {
        "status" => status,
        "leakage_detected" => leakage,
        "symmetric" => symmetric,
        "safe_confirmed" => (!leakage && symmetric),
        "inspected_sources" => inspected_sources,
        "violations" => violations,
        "symmetry_mismatches" => symmetry_mismatches
      }
    end

    def validate_adjudication_entry!(raw, idx)
      Gap47G33Adjudication.validate_record!(raw, idx: idx)
    rescue Gap47G33Adjudication::InvalidAdjudication => error
      raise ArgumentError, error.message
    end

    def validate_legacy_adjudication_entry!(raw, idx)
      entry = raw.transform_keys(&:to_s)
      missing = LEGACY_REQUIRED_ADJUDICATION_KEYS.reject { |k| entry.key?(k) && !entry[k].to_s.strip.empty? }
      unless missing.empty?
        raise ArgumentError, "adjudications[#{idx}]: missing required fields #{missing.join(', ')}"
      end
      unless LEGACY_ADJUDICATION_VERDICTS.include?(entry["verdict"])
        raise ArgumentError, "adjudications[#{idx}]: invalid verdict #{entry['verdict'].inspect}"
      end

      entry
    end

    # Scores a run strictly using externally supplied adjudications bound by
    # (target_id, ai_response_sha256, source_sha256, model, run_id).
    # Zero hardcoded target IDs exist in this scorer.
    def score_run_with_adjudications(run_items:, adjudications:, model:, run_id:, adjudication_schema: :g33)
      unless %i[g33 legacy].include?(adjudication_schema)
        raise ArgumentError, "unknown adjudication_schema #{adjudication_schema.inspect}"
      end

      validated_adjs = Array(adjudications).each_with_index.map do |e, i|
        if adjudication_schema == :legacy
          validate_legacy_adjudication_entry!(e, i)
        else
          validate_adjudication_entry!(e, i)
        end
      end
      adj_by_target = validated_adjs.group_by { |e| e["target_id"] }

      counts = {
        "exact_root_cause_match" => 0,
        "partial_match" => 0,
        "unrelated_warning" => 0,
        "unreviewed" => 0,
        "adjudication_mismatch" => 0,
        "missed" => 0,
        "false_positive" => 0,
        "true_negative" => 0,
        "defect_unknown" => 0,
        "control_unknown" => 0,
        "defect_not_run" => 0,
        "control_not_run" => 0
      }

      adjudication_mismatches = []
      exact_root_causes = []
      partial_root_causes = []
      per_target = []

      Array(run_items).each do |raw_item|
        item = raw_item.transform_keys(&:to_s)
        tid = item.fetch("target_id").to_s
        rc_id = (item["root_cause_id"] || tid).to_s
        gt = item.fetch("ground_truth").to_s
        outcome = item.fetch("outcome").to_s
        src_sha = item["source_sha256"].to_s
        resp_sha = canonical_response_sha256(item["ai"])

        resolved_verdict = nil
        if gt == "defect"
          case outcome
          when "detected"
            candidates = adj_by_target[tid] || []
            if candidates.empty?
              counts["unreviewed"] += 1
              resolved_verdict = "unreviewed"
            else
              exact_binding = candidates.find do |adj|
                ADJUDICATION_VERDICTS.include?(adj["verdict"].to_s) &&
                  adj["ai_response_sha256"] == resp_sha &&
                  adj["source_sha256"] == src_sha &&
                  adj["model"] == model.to_s &&
                  adj["run_id"] == run_id.to_s
              end
              if exact_binding
                v = exact_binding["verdict"]
                counts[v] += 1
                resolved_verdict = v
                exact_root_causes << rc_id if v == "exact_root_cause_match"
                partial_root_causes << rc_id if v == "partial_match"
              else
                counts["adjudication_mismatch"] += 1
                resolved_verdict = "adjudication_mismatch"
                first_cand = candidates.first
                mismatch_fields = []
                mismatch_fields << "ai_response_sha256" if first_cand["ai_response_sha256"] != resp_sha
                mismatch_fields << "source_sha256" if first_cand["source_sha256"] != src_sha
                mismatch_fields << "model" if first_cand["model"] != model.to_s
                mismatch_fields << "run_id" if first_cand["run_id"] != run_id.to_s
                adjudication_mismatches << {
                  "target_id" => tid,
                  "mismatch_fields" => mismatch_fields,
                  "expected_ai_response_sha256" => first_cand["ai_response_sha256"],
                  "actual_ai_response_sha256" => resp_sha
                }
              end
            end
          when "missed"
            counts["missed"] += 1
            resolved_verdict = "missed"
          when "unknown"
            counts["defect_unknown"] += 1
            resolved_verdict = "unknown"
          else
            counts["defect_not_run"] += 1
            resolved_verdict = "not_run"
          end
        elsif gt == "normal"
          case outcome
          when "false_positive"
            counts["false_positive"] += 1
            resolved_verdict = "false_positive"
          when "true_negative"
            counts["true_negative"] += 1
            resolved_verdict = "true_negative"
          when "unknown"
            counts["control_unknown"] += 1
            resolved_verdict = "unknown"
          else
            counts["control_not_run"] += 1
            resolved_verdict = "not_run"
          end
        else
          raise ArgumentError, "unexpected ground_truth #{gt.inspect} for #{tid}"
        end

        per_target << {
          "target_id" => tid,
          "root_cause_id" => rc_id,
          "ground_truth" => gt,
          "raw_outcome" => outcome,
          "ai_response_sha256" => resp_sha,
          "resolved_verdict" => resolved_verdict
        }
      end

      exact_tp = counts["exact_root_cause_match"]
      partial = counts["partial_match"]
      unrelated = counts["unrelated_warning"]
      unreviewed = counts["unreviewed"]
      mismatched = counts["adjudication_mismatch"]
      missed = counts["missed"]
      fp = counts["false_positive"]
      tn = counts["true_negative"]
      d_unk = counts["defect_unknown"]
      c_unk = counts["control_unknown"]
      d_nr = counts["defect_not_run"]
      c_nr = counts["control_not_run"]

      unique_exact_rc = exact_root_causes.uniq.length
      unique_exact_plus_partial_rc = (exact_root_causes + partial_root_causes).uniq.length
      dup_exact_deduped = exact_tp - unique_exact_rc

      total_flagged_defects = exact_tp + partial + unrelated + unreviewed + mismatched
      adjudicated_flagged_defects = exact_tp + partial + unrelated
      adjudication_rate = total_flagged_defects.positive? ? (adjudicated_flagged_defects.to_f / total_flagged_defects).round(6) : nil

      # Adjudicated-only defect denominator (excludes unreviewed & mismatch, with adjudication_rate reported alongside)
      adjudicated_decided_defects = exact_tp + partial + unrelated + missed
      total_defects = total_flagged_defects + missed + d_unk + d_nr
      decided_controls = fp + tn
      total_controls = decided_controls + c_unk + c_nr
      total_all = total_defects + total_controls
      total_unknown = d_unk + c_unk
      all_unknown = total_all.positive? && total_unknown == total_all

      # Strict exact-only root-cause metrics (unrelated_warning is NEVER a TP)
      strict_prec_denom = exact_tp + unrelated + fp
      strict_precision = strict_prec_denom.positive? ? (exact_tp.to_f / strict_prec_denom).round(6) : nil
      strict_recall_decided = adjudicated_decided_defects.positive? ? (exact_tp.to_f / adjudicated_decided_defects).round(6) : nil
      strict_recall_full = total_defects.positive? ? (exact_tp.to_f / total_defects).round(6) : nil

      # Exact + partial metrics (explicitly separate denominator)
      ep_tp = exact_tp + partial
      ep_prec_denom = ep_tp + unrelated + fp
      ep_precision = ep_prec_denom.positive? ? (ep_tp.to_f / ep_prec_denom).round(6) : nil
      ep_recall_decided = adjudicated_decided_defects.positive? ? (ep_tp.to_f / adjudicated_decided_defects).round(6) : nil
      ep_recall_full = total_defects.positive? ? (ep_tp.to_f / total_defects).round(6) : nil

      control_fpr = decided_controls.positive? ? (fp.to_f / decided_controls).round(6) : nil
      control_spec = control_fpr ? (1.0 - control_fpr).round(6) : nil
      balanced_acc = (strict_recall_decided && control_spec) ? ((strict_recall_decided + control_spec) / 2.0).round(6) : nil

      unk_rate_total = total_all.positive? ? (total_unknown.to_f / total_all).round(6) : 0.0
      unk_rate_defect = total_defects.positive? ? (d_unk.to_f / total_defects).round(6) : 0.0
      unk_rate_control = total_controls.positive? ? (c_unk.to_f / total_controls).round(6) : 0.0
      unk_gap = (unk_rate_defect - unk_rate_control).abs.round(6)

      {
        "model" => model,
        "run_id" => run_id,
        "adjudication_schema" => adjudication_schema == :legacy ? "legacy_v1_incomplete_g33_evidence_fields" : "g33_strict_complete",
        "g33_evidence_complete" => adjudication_schema == :g33,
        "counts" => counts,
        "adjudication_rate" => adjudication_rate,
        "adjudication_mismatches" => adjudication_mismatches,
        "denominators" => {
          "total_targets" => total_all,
          "total_defects" => total_defects,
          "total_flagged_defects" => total_flagged_defects,
          "adjudicated_flagged_defects" => adjudicated_flagged_defects,
          "adjudicated_decided_defects" => adjudicated_decided_defects,
          "strict_precision_denominator" => strict_prec_denom,
          "exact_plus_partial_precision_denominator" => ep_prec_denom,
          "total_controls" => total_controls,
          "decided_controls" => decided_controls
        },
        "root_cause_strict" => {
          "unrelated_warning_counted_as_tp" => false,
          "confirmed_root_cause_tp" => exact_tp,
          "unique_root_cause_tp" => unique_exact_rc,
          "duplicate_root_cause_notifications_deduped" => dup_exact_deduped,
          "unrelated_warning_count" => unrelated,
          "precision" => strict_precision,
          "precision_ci95" => wilson_ci95(exact_tp, strict_prec_denom),
          "recall_decided" => strict_recall_decided,
          "recall_decided_ci95" => wilson_ci95(exact_tp, adjudicated_decided_defects),
          "recall_full_denominator" => strict_recall_full,
          "recall_full_denominator_ci95" => wilson_ci95(exact_tp, total_defects),
          "control_fpr_decided" => control_fpr,
          "control_fpr_ci95" => wilson_ci95(fp, decided_controls),
          "balanced_accuracy_decided" => balanced_acc
        },
        "root_cause_with_partial" => {
          "exact_plus_partial_tp" => ep_tp,
          "unique_exact_plus_partial_root_causes" => unique_exact_plus_partial_rc,
          "precision" => ep_precision,
          "recall_decided" => ep_recall_decided,
          "recall_full_denominator" => ep_recall_full
        },
        "unknown_selection_bias" => {
          "all_unknown" => all_unknown,
          "unknown_total" => total_unknown,
          "unknown_rate_total" => unk_rate_total,
          "unknown_rate_defect" => unk_rate_defect,
          "unknown_rate_control" => unk_rate_control,
          "defect_vs_control_unknown_gap" => unk_gap,
          "selection_bias_detected" => (unk_rate_total > 0.05) || (unk_gap > 0.05)
        },
        "per_target" => per_target
      }
    end

    # Reconciles saved PR #233 and PR #234 runs per target_id (before/after
    # outcomes, response SHA-256 changes, and attempt history).
    def reconcile_pr233_and_pr234(pr233_doc:, pr234_doc:)
      r233 = pr233_doc.fetch("results").to_h { |r| [r["target_id"], r] }
      r234 = pr234_doc.fetch("results").to_h { |r| [r["target_id"], r] }
      all_ids = (r233.keys | r234.keys).sort

      transitions = all_ids.map do |tid|
        a = r233[tid]
        b = r234[tid]
        out_a = a ? a["outcome"] : "missing"
        out_b = b ? b["outcome"] : "missing"
        sha_a = a ? canonical_response_sha256(a["ai"]) : nil
        sha_b = b ? canonical_response_sha256(b["ai"]) : nil
        {
          "target_id" => tid,
          "pr233_outcome" => out_a,
          "pr234_outcome" => out_b,
          "outcome_changed" => (out_a != out_b),
          "pr233_response_sha256" => sha_a,
          "pr234_response_sha256" => sha_b,
          "response_changed" => (sha_a != sha_b)
        }
      end

      {
        "pr233_executed_at" => pr233_doc["executed_at"],
        "pr234_executed_at" => pr234_doc["executed_at"],
        "target_count" => all_ids.length,
        "changed_outcome_count" => transitions.count { |t| t["outcome_changed"] },
        "pr233_tally" => r233.values.group_by { |r| r["outcome"] }.transform_values(&:length),
        "pr234_tally" => r234.values.group_by { |r| r["outcome"] }.transform_values(&:length),
        "transitions" => transitions
      }
    end

    # Reclassifies all 100 items from commit metadata + external adjudication
    # evidence (without embedding hardcoded ID lists).
    def reclassify_historical_items(registry, exact_adjudicated_ids: [])
      confirmed_set = Array(exact_adjudicated_ids).map(&:to_s)
      items = []
      Array(registry["apps"]).each do |app|
        Array(app["historical_defects"]).each do |d|
          id = d.fetch("id")
          subj = d["subject"].to_s
          category, rationale =
            if confirmed_set.include?(id)
              ["actual_defect", "externally_adjudicated_exact_root_cause_match"]
            elsif subj.match?(/\b(perf|performance|faster|speed\s*up|optimiz|n\+1|cache)\b/i)
              ["performance_improvement", "commit_subject_indicates_performance_optimization"]
            elsif subj.match?(/\b(refactor|cleanup|clean\s*up|rename|extract|simplify)\b/i)
              ["refactoring", "commit_subject_indicates_refactoring"]
            elsif subj.match?(/\b(add\s+support|introduce|feature|allow\s+users\s+to)\b/i) && !subj.match?(/\b(fix|bug|crash|error|500)\b/i)
              ["feature_addition", "commit_subject_indicates_feature_addition"]
            elsif subj.match?(/\b(change\s+behavior|update\s+spec|deprecate|drop\s+support)\b/i)
              ["spec_change", "commit_subject_indicates_specification_change"]
            else
              ["pending_review", "pending_independent_reproduction_and_adjudication"]
            end

          items << {
            "id" => id,
            "app_id" => app["id"],
            "split" => d["split"],
            "before_commit" => d["before_commit"],
            "after_commit" => d["after_commit"],
            "file_path" => d["file_path"],
            "subject" => subj,
            "category" => category,
            "rationale" => rationale
          }
        end
      end

      tally = ITEM_CATEGORIES.to_h { |cat| [cat, items.count { |i| i["category"] == cat }] }
      { "total_items" => items.length, "category_tally" => tally, "items" => items }
    end

    def audit_saved_pr234(data_dir:, adjudications_path: nil, pr233_path: nil, input_script_path: nil)
      reg_path = File.join(data_dir, "registry.json")
      cmp_path = File.join(data_dir, "compare_input.json")
      ai_path = File.join(data_dir, "ai_review_workers_ai.json")
      rep_path = File.join(data_dir, "report.json")
      adj_path = adjudications_path || File.join(data_dir, "adjudications", "pr234_deepseek_adjudications.json")
      p233_path = pr233_path || File.join(data_dir, "runs", "pr233_ai_review.json")

      registry = JSON.parse(File.read(reg_path, encoding: "utf-8"))
      cmp_doc = JSON.parse(File.read(cmp_path, encoding: "utf-8"))
      ai_doc = JSON.parse(File.read(ai_path, encoding: "utf-8"))
      adj_doc = File.file?(adj_path) ? JSON.parse(File.read(adj_path, encoding: "utf-8")) : { "entries" => [] }
      pr233_doc = File.file?(p233_path) ? JSON.parse(File.read(p233_path, encoding: "utf-8")) : nil

      target_by_id = cmp_doc.fetch("targets").to_h { |t| [t["id"], t] }
      enriched_items = ai_doc.fetch("results").map do |r|
        t = target_by_id.fetch(r["target_id"])
        r.merge("source_sha256" => t["source_sha256"], "root_cause_id" => t["root_cause_id"])
      end

      adj_schema = :g33
      if File.file?(adj_path)
        adj_entries = adj_doc["entries"]
        all_strict = adj_entries.is_a?(Array) &&
                     adj_entries.all? { |entry| Gap47G33Adjudication.valid_record?(entry) }
        unless all_strict
          legacy_document = adj_doc["schema_version"].to_i <= 1 ||
                            adj_doc["kind"].to_s == "rails_formal_gap_47_external_adjudications"
          unless legacy_document
            raise ArgumentError,
                  "adjudication document is missing required G3.3 evidence fields"
          end
          adj_schema = :legacy
        end
      end

      scoring = score_run_with_adjudications(
        run_items: enriched_items,
        adjudications: adj_doc.fetch("entries", []),
        model: ai_doc.fetch("model"),
        run_id: "pr234-e289ba4",
        adjudication_schema: adj_schema
      )

      input_audit = inspect_input_generation(script_path: input_script_path)
      reconciliation = pr233_doc ? reconcile_pr233_and_pr234(pr233_doc: pr233_doc, pr234_doc: ai_doc) : nil
      exact_ids = scoring.fetch("per_target").select { |p| p["resolved_verdict"] == "exact_root_cause_match" }.map { |p| p["target_id"] }
      reclassification = reclassify_historical_items(registry, exact_adjudicated_ids: exact_ids)

      digests = {
        "registry.json" => sha256_file(reg_path),
        "compare_input.json" => sha256_file(cmp_path),
        "ai_review_workers_ai.json" => sha256_file(ai_path),
        "report.json" => sha256_file(rep_path)
      }
      digests["adjudications.json"] = sha256_file(adj_path) if File.file?(adj_path)
      digests["pr233_ai_review.json"] = sha256_file(p233_path) if File.file?(p233_path)

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "issue_id" => ISSUE_ID,
        "work_id" => WORK_ID,
        "audited_at" => Time.now.utc.iso8601,
        "external_ai_reexecuted" => false,
        "independent_reverification_status" => "pending_independent_reverification",
        "saved_artifacts_digests" => digests,
        "adjudication_schema" => adj_schema == :legacy ? "legacy_v1_incomplete_g33_evidence_fields" : "g33_strict_complete",
        "g33_evidence_complete" => adj_schema == :g33,
        "benchmark_validity_audit" => {
          "valid_for_unbiased_benchmark_claim" => (input_audit["safe_confirmed"] == true && !scoring.dig("unknown_selection_bias", "selection_bias_detected")),
          "input_generation_audit" => input_audit,
          "unknown_selection_bias_detected" => scoring.dig("unknown_selection_bias", "selection_bias_detected"),
          "rspec_baseline_executed" => false
        },
        "scoring" => scoring,
        "pr233_vs_pr234_reconciliation" => reconciliation,
        "reclassification_100_items" => reclassification
      }
    end
  end
end
