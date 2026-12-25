# frozen_string_literal: true

require "digest"
require "json"
require "time"
require_relative "spec_answerability_gate"

module RailsFormal
  # Work 7 (#200 W-RF03.2 / W-RF03.3 / #208): PR Change Impact Analyzer,
  # Neutral Duplication Consolidation Verifier, and CI Integrity Gate (report-only).
  module SpecChangeSupport
    SCHEMA_VERSION = 1

    module_function

    # Classifies PR impact when implementation-only, spec-only, or test-only changes occur.
    # Requires independent approval history for spec changes; NEVER auto-rewrites expectations
    # to match implementation changes.
    def analyze_pr_impact(
      impl_changed: false,
      spec_changed: false,
      test_changed: false,
      spec_approval_record: nil,
      auto_rewrite_expectations_requested: false
    )
      return { "allowed" => false, "status" => "rejected_auto_expectation_rewrite", "reason" => "Expectations must never be auto-rewritten to match implementation changes." } if auto_rewrite_expectations_requested

      impacts = []
      required_actions = []
      blocked_reasons = []

      if impl_changed
        impacts << "implementation_changed:existing_correspondence_evidence_invalidated"
        required_actions << "reverify_impl_to_spec_correspondence_and_pbt"
      end

      if spec_changed
        impacts << "specification_changed:normative_contract_modified"
        has_approval = spec_approval_record.is_a?(Hash) &&
                       !spec_approval_record["approver"].to_s.strip.empty? &&
                       !spec_approval_record["approved_at"].to_s.strip.empty? &&
                       !spec_approval_record["rationale"].to_s.strip.empty?
        if has_approval
          required_actions << "reprove_test_subsumption_and_reverify_impl"
        else
          blocked_reasons << "spec_change_missing_independent_approval_history"
        end
      end

      if test_changed
        impacts << "test_changed:expectation_ir_modified"
        required_actions << "reextract_expectations_and_reprove_subsumption"
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "ci_mode" => "report_only_no_unilateral_merge_block",
        "allowed" => blocked_reasons.empty?,
        "impacts" => impacts,
        "required_actions" => required_actions.uniq,
        "blocked_reasons" => blocked_reasons
      }
    end

    # Rejects forged evidence, empty test suites, stale proof reuse, or treating
    # unsupported items as passed.
    def audit_ci_integrity(report)
      r = report.transform_keys(&:to_s)
      violations = []

      violations << "empty_test_suite_rejected" if r.fetch("total_tests", 0).to_i <= 0
      violations << "stale_proof_reuse_rejected" if r["recorded_source_sha256"] != r["current_source_sha256"]
      violations << "unsupported_treated_as_passed_rejected" if r["unsupported_count"].to_i.positive? && r["status"] == "all_passed"
      violations << "forged_evidence_digest_rejected" if r["expected_evidence_sha256"] && r["expected_evidence_sha256"] != r["actual_evidence_sha256"]

      {
        "ci_mode" => "report_only",
        "integrity_ok" => violations.empty?,
        "violations" => violations
      }
    end

    # Verifies consolidating duplicated approval guards (e.g., controller + model)
    # into one pure domain function preserves the upper-level specification without
    # modifying or deleting existing RSpec files.
    def verify_pure_consolidation(before_controller_fn:, before_model_fn:, consolidated_pure_fn:, upper_spec_fn:, sample_inputs:, original_rspec_preserved:)
      mismatches = []
      Array(sample_inputs).each do |x|
        bc = before_controller_fn.call(x)
        bm = before_model_fn.call(x)
        cp = consolidated_pure_fn.call(x)
        us = upper_spec_fn.call(x)
        unless bc == cp && bm == cp && cp == us
          mismatches << { "input" => x, "before_controller" => bc, "before_model" => bm, "consolidated" => cp, "upper_spec" => us }
        end
      end

      {
        "consolidation_verified" => (mismatches.empty? && original_rspec_preserved == true),
        "upper_spec_unchanged" => mismatches.empty?,
        "original_rspec_preserved" => (original_rspec_preserved == true),
        "tested_inputs" => Array(sample_inputs).length,
        "mismatches" => mismatches
      }
    end
  end
end
