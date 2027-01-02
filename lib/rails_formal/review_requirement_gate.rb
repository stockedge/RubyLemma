# frozen_string_literal: true

require_relative "assurance_sync"

module RailsFormal
  # Applies the #84 synchronization/close-eligibility mechanism to review
  # issues (#36/#37/#38). This file deliberately contains no second parser:
  # requirement ids, body hashes, contracts, and close blockers all come from
  # AssuranceSync. It adds only the review-specific coverage audit: the current
  # body must contain the original conditions plus every R/G/S condition, and a
  # catalog that still carries only the original four is incomplete.
  module ReviewRequirementGate
    class InvalidReview < ArgumentError; end

    CORE_CONDITIONS = %w[C1 C2 C3 C4 R1 R2 R3 R4 R5 G1 G2 G3 G4 S1].freeze

    module_function

    def parse_issue(issue)
      number = issue.fetch("number")
      body = issue.fetch("body")
      requirements = AssuranceSync.requirement_set(number, body, revision: issue["revision"])
      {
        "number" => number,
        "title" => issue["title"],
        "state" => issue["state"],
        "body_sha256" => requirements.fetch("body_sha256"),
        "issue_revision" => requirements.fetch("issue_revision"),
        "criterion_ids" => requirements.fetch("criteria").map { |criterion| criterion.fetch("id") },
        "criteria" => requirements.fetch("criteria")
      }
    end

    def audit(issues:, catalog: nil, resolution: nil, contracts: nil, audit: nil,
              snapshot: nil, now: Time.now.utc, max_age_hours: nil,
              expected_repository: AssuranceSync::DEFAULT_REPOSITORY)
      raise InvalidReview, "issues must be a nonempty array" unless issues.is_a?(Array) && !issues.empty?

      reports = issues.map do |issue|
        parsed = parse_issue(issue)
        number = parsed.fetch("number")
        expected_ids = parsed.fetch("criterion_ids")
        source_counts = parsed.fetch("criteria").group_by { |criterion| criterion.fetch("source") }
        blockers = []
        catalog_ids = []
        if [36, 37, 38].include?(number)
          required = CORE_CONDITIONS.map { |suffix| "#{number}.#{suffix}" }
          missing_core = required - expected_ids
          blockers << "missing required conditions: #{missing_core.join(', ')}" unless missing_core.empty?
        end
        if snapshot
          records = snapshot.fetch("issues").select { |row| row["number"] == number }
          unless records.one? && records.first.values_at("body", "revision", "body_sha256") ==
                                 [issue.fetch("body"), parsed["issue_revision"], parsed["body_sha256"]]
            blockers << "issue ##{number} does not match a unique snapshot revision and body"
          end
        end
        if catalog
          matches = Array(catalog["issues"]).select { |item| item["number"] == number }
          blockers << "issue ##{number} is duplicated in the catalog" if matches.size > 1
          catalog_issue = matches.first
          if catalog_issue.nil?
            blockers << "issue ##{number} is missing from the catalog"
          else
            requirements = catalog_issue["requirements"]
            unless requirements.is_a?(Hash)
              blockers << "issue ##{number} has no checked-in requirement set"
            else
              if requirements["body_sha256"] != parsed.fetch("body_sha256")
                blockers << "issue ##{number} body hash does not match the catalog"
              end
              if requirements["issue_revision"] != parsed["issue_revision"]
                blockers << "issue ##{number} revision does not match the catalog"
              end
              saved = Array(requirements["criteria"])
              catalog_ids = saved.map { |criterion| criterion.fetch("id") }
              if catalog_ids == expected_ids
                parsed.fetch("criteria").zip(saved).each do |current, stored|
                  fields = current.keys - ["text"]
                  changed = fields.reject { |key| stored.key?(key) && stored[key].eql?(current[key]) }
                  if stored.key?("text") && stored["text"] != current["text"]
                    changed << "text"
                  end
                  next if changed.empty?

                  blockers << "condition #{current.fetch('id')} differs from the catalog in #{changed.join(', ')}"
                end
              elsif catalog_ids.sort.uniq == expected_ids.sort.uniq
                blockers << "issue ##{number} catalog condition order or multiplicity changed"
              end
              missing = expected_ids - catalog_ids
              extra = catalog_ids - expected_ids
              blockers << "issue ##{number} current conditions missing from the catalog: #{missing.join(', ')}" unless missing.empty?
              blockers << "issue ##{number} catalog has stale conditions: #{extra.join(', ')}" unless extra.empty?
            end
          end
        end
        {
          "number" => number,
          "title" => parsed["title"],
          "state" => parsed["state"],
          "body_sha256" => parsed["body_sha256"],
          "issue_revision" => parsed["issue_revision"],
          "criterion_ids" => expected_ids,
          "criterion_count" => expected_ids.length,
          "source_counts" => source_counts.transform_values(&:length),
          "catalog_ids" => catalog_ids,
          "catalog_matches_current" => !catalog.nil? && blockers.empty? && catalog_ids == expected_ids,
          "blockers" => blockers,
          "status" => blockers.empty? ? "complete" : "incomplete"
        }
      end

      eligibility = nil
      if catalog && resolution && contracts && audit && snapshot
        eligibility = AssuranceSync.close_eligibility(
          snapshot: snapshot, catalog: catalog, resolution: resolution,
          contracts: contracts, audit: audit, now: now, max_age_hours: max_age_hours,
          expected_repository: expected_repository
        )
      end

      {
        "schema_version" => 1,
        "kind" => "rails_formal_review_requirement_gate",
        "issues" => reports,
        "all_requirements_present" => reports.all? { |report| report.fetch("status") == "complete" },
        "close_eligibility" => eligibility,
        "status" => if reports.any? { |report| report.fetch("status") != "complete" }
          "incomplete"
        elsif eligibility && eligibility.any? { |item| !item.fetch("eligible") }
          "close_blocked"
        elsif eligibility
          "eligible"
        else
          "requirements_complete"
        end,
        "limitations" => [
          "The current GitHub body is the requirement source; a catalog containing only the original conditions is incomplete.",
          "Close eligibility is delegated to AssuranceSync and remains pending until the caller supplies a fresh snapshot, contracts, resolution, and audit findings.",
          "This helper performs no network or GitHub mutation."
        ]
      }
    end
  end
end
