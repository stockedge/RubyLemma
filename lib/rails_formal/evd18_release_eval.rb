# frozen_string_literal: true

require "json"

module RailsFormal
  # Issue #50 (E18.50.1 / E18.50.2):
  # Release readiness aggregator over the #226 migration table that:
  # - Separately tallies verified / invalid / not_run / blocked items
  # - Blocks Rails release if #5 hosted CI failed, #43 human study not run, or
  #   #47 neutral-only (even when other KPIs pass)
  # - Separates 4-language SDK (#89 Kotlin blocked) from Rails-only release gate
  # - Strictly separates 3 fields: unit_tests_passed, real_measurement_complete, kpi_target_met
  # - Never displays sample/target numbers as actuals when real data is empty
  module Evd18ReleaseEval
    SCHEMA_VERSION = 1
    ISSUE_ID = 50
    WORK_IDS = %w[E18.50.1 E18.50.2].freeze
    RAILS_BLOCKING_ISSUES = [5, 43, 47, 52, 84, 178, 181, 198, 199, 200, 212, 226].freeze
    SDK_SEPARATE_ISSUES = [89].freeze

    module_function

    def evaluate(migration_entries:, real_measurements: {})
      tallies = { "verified" => 0, "invalid" => 0, "not_run" => 0, "blocked" => 0, "unverified" => 0 }
      rails_blockers = []
      sdk_blockers = []

      items = Array(migration_entries).map do |entry|
        issue_id = Integer(entry.fetch("issue_id"))
        c_status = entry["consistency_status"].to_s
        r_status = entry["runner_status"].to_s
        unmet = Array(entry["unmet_external_requirements"])

        bucket = if c_status == "invalid"
                   "invalid"
                 elsif r_status == "blocked" || unmet.any? { |u| u["missing_dependency"].to_s.downcase.include?("kotlinc") || u["id"].to_s.include?("hosted_ci") }
                   "blocked"
                 elsif r_status == "not_run"
                   "not_run"
                 elsif c_status == "verified" && unmet.empty?
                   "verified"
                 else
                   "unverified"
                 end
        tallies[bucket] += 1

        meas = real_measurements[issue_id.to_s] || real_measurements[issue_id]
        has_real_data = meas.is_a?(Hash) && meas["real_data_present"] == true && meas["sample_only"] != true
        actual_value = has_real_data ? meas["actual_value"] : nil
        target_met = has_real_data && meas["target_met"] == true

        row = {
          "id" => entry["id"],
          "issue_id" => issue_id,
          "bucket" => bucket,
          "unit_tests_passed" => entry["unit_tests_passed"] == true,
          "real_measurement_complete" => has_real_data,
          "kpi_target_met" => target_met,
          "actual_value" => actual_value,
          "unmet_external_requirements" => unmet
        }

        if RAILS_BLOCKING_ISSUES.include?(issue_id) && bucket != "verified"
          rails_blockers << { "issue_id" => issue_id, "id" => entry["id"], "bucket" => bucket, "unmet" => unmet.map { |u| u["id"] } }
        elsif SDK_SEPARATE_ISSUES.include?(issue_id) && bucket != "verified"
          sdk_blockers << { "issue_id" => issue_id, "id" => entry["id"], "bucket" => bucket, "unmet" => unmet.map { |u| u["id"] } }
        end

        row
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_evd18_release_evaluation",
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS,
        "tallies" => tallies,
        "rails_release_ready" => rails_blockers.empty? && items.any?,
        "rails_blockers" => rails_blockers,
        "sdk_4lang_ready" => sdk_blockers.empty?,
        "sdk_4lang_blockers" => sdk_blockers,
        "items" => items
      }
    end
  end
end
