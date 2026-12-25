# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  # Issue #84 (E18.84.1):
  # Synchronizes the 18 #226 migration records into an assurance ledger:
  # - Expires legacy-only passes
  # - Reports diffs between GitHub issue state and ledger by target_sha, criterion_version, run_id
  # - Idempotent across repeated syncs (zero duplicates)
  # - Invalidates only dependent verdicts when 1 input hash changes
  # - Flags any issue closed while unverified as requiring reconciliation
  module Evd18LedgerSync
    SCHEMA_VERSION = 1
    ISSUE_ID = 84
    WORK_ID = "E18.84.1"

    module_function

    def sync(ledger:, migration_entries:, github_issues:, target_sha:, criterion_version: "evd18-v1")
      existing = ledger.is_a?(Hash) && ledger["records"].is_a?(Hash) ? JSON.parse(JSON.generate(ledger["records"])) : {}
      gh_map = Array(github_issues).each_with_object({}) { |g, h| h[Integer(g["number"])] = g }

      expired_legacy = []
      reconcile_required = []
      diffs = []
      updated_records = existing.dup

      Array(migration_entries).each do |entry|
        id = entry.fetch("id").to_s
        issue_num = Integer(entry.fetch("issue_id"))
        prev = existing[id]

        # Expire legacy-only passes
        if prev && prev["origin"] != "independent_runner" && prev["status"] == "verified"
          expired_legacy << { "id" => id, "issue_id" => issue_num, "reason" => "legacy_only_pass_expired" }
        end

        # Detect single-input hash change invalidation
        prev_hashes = prev ? prev["input_hashes"] : nil
        curr_hashes = entry["input_hashes"]
        input_changed = prev_hashes.is_a?(Hash) && curr_hashes.is_a?(Hash) && prev_hashes != curr_hashes

        # Compute close eligibility: requires verified consistency, zero unmet external requirements, and approved independent review
        unmet = Array(entry["unmet_external_requirements"])
        review_ok = entry["independent_review_status"].to_s == "approved"
        close_eligible = (entry["consistency_status"] == "verified") && unmet.empty? && review_ok && !input_changed

        new_rec = {
          "id" => id,
          "issue_id" => issue_num,
          "origin" => entry["origin"] || "independent_runner",
          "target_sha" => target_sha,
          "criterion_version" => criterion_version,
          "run_id" => entry["run_id"],
          "runner_status" => entry["runner_status"],
          "consistency_status" => entry["consistency_status"],
          "unit_tests_passed" => entry["unit_tests_passed"] == true,
          "unmet_external_requirements" => unmet,
          "independent_review_status" => entry["independent_review_status"] || "not_run",
          "input_hashes" => curr_hashes || {},
          "close_eligible" => close_eligible,
          "invalidated_by_input_change" => input_changed
        }

        gh = gh_map[issue_num]
        gh_state = gh ? gh["state"].to_s.upcase : "UNKNOWN"
        if gh_state == "CLOSED" && !close_eligible
          reconcile_required << {
            "id" => id, "issue_id" => issue_num, "github_state" => gh_state,
            "reason" => "closed_while_unverified_requires_reconciliation"
          }
        end

        if prev.nil? || prev["target_sha"] != target_sha || prev["criterion_version"] != criterion_version ||
           prev["run_id"] != entry["run_id"] || input_changed
          diffs << {
            "id" => id, "issue_id" => issue_num,
            "previous_sha" => prev&.dig("target_sha"), "new_sha" => target_sha,
            "previous_run_id" => prev&.dig("run_id"), "new_run_id" => entry["run_id"],
            "input_changed" => input_changed, "github_state" => gh_state
          }
        end

        updated_records[id] = new_rec
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_evd18_ledger_sync",
        "issue_id" => ISSUE_ID,
        "work_id" => WORK_ID,
        "target_sha" => target_sha,
        "criterion_version" => criterion_version,
        "record_count" => updated_records.length,
        "records" => updated_records,
        "expired_legacy" => expired_legacy,
        "reconcile_required" => reconcile_required,
        "diffs" => diffs
      }
    end
  end
end
