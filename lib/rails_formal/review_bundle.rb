# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  module AppRuleRecovery
    module_function

    def export_review_bundle(report)
      raise ArgumentError, "report must be a Hash" unless report.is_a?(Hash)

      summary = report["capability_boundary_summary"]
      summary = {} unless summary.is_a?(Hash)
      review_items = Array(report["review_queue"]).filter_map do |entry|
        next unless entry.is_a?(Hash)

        item = {
          "target_id" => entry["target_id"],
          "status" => entry["status"],
          "reason" => entry["reason"],
          "normative_approved" => false,
          "approval_cli_action" => "requires_explicit_human_ed25519_approval"
        }
        item["witness_input"] = entry["witness_input"] if entry.key?("witness_input")
        item
      end.sort_by { |row| [row["target_id"].to_s, row["reason"].to_s, row["status"].to_s] }
      {
        "schema_version" => 1,
        "kind" => "specyomi_human_review_bundle",
        "normative_approved" => false,
        "requires_human_signature" => true,
        "report_sha256" => Digest::SHA256.hexdigest(JSON.generate(report)),
        "coverage_counts" => summary["coverage_counts"],
        "unproved_boundaries" => Array(summary["unproved_boundaries"]),
        "review_items" => review_items
      }
    end
  end
end
