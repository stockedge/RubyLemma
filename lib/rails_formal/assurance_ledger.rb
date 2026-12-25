# frozen_string_literal: true

require_relative "assurance"
require_relative "assurance_sync"

module RailsFormal
  # Bridges the body-stable criterion IDs used by the synchronization gate to
  # the positional `<issue>.C<n>` IDs that the existing assurance validator and
  # its checked-in run artifacts use. The projection is in-memory only: the
  # ledger keeps stable IDs, while the legacy validator sees the same criteria
  # in the same order. This avoids invalidating unrelated evidence merely
  # because a criterion gained a body-stable name.
  module AssuranceLedger
    module_function

    def check(catalog:, resolution:, root: Dir.pwd, audit: nil, contracts: nil,
              issue_states: nil, trusted_runners: nil, attestations: nil, git: true,
              now: Time.now.utc, max_snapshot_age_hours: nil, live: false, refresh_snapshot: nil)
      contracts ||= Assurance.load_contracts(root)
      issue_states ||= Assurance.load_issue_states(root)

      legacy_catalog, legacy_resolution, legacy_contracts, legacy_states =
        legacy_projection(
          catalog: catalog, resolution: resolution, contracts: contracts,
          issue_states: issue_states
        )

      legacy_report = Assurance.check(
        catalog: legacy_catalog, resolution: legacy_resolution, root: root,
        audit: audit, contracts: legacy_contracts, issue_states: legacy_states,
        trusted_runners: trusted_runners, attestations: attestations, git: git
      )

      repository = catalog["source"].to_s[/github\.com\/([^\/]+\/[^\/]+)\/issues/, 1] ||
                   AssuranceSync::DEFAULT_REPOSITORY
      sync_blockers = AssuranceSync.sync_blockers(
        snapshot: issue_states, catalog: catalog, resolution: resolution,
        contracts: contracts, audit: audit, now: now,
        max_age_hours: max_snapshot_age_hours, expected_repository: repository
      )
      blockers = (Array(legacy_report["blockers"]) + Array(sync_blockers)).uniq

      eligibility = begin
        fresh = refresh_snapshot.call if live && refresh_snapshot
        checked_at = fresh ? [now, Time.now.utc].max : now
        if fresh
          blockers.concat(AssuranceSync.snapshot_drift(
            previous: issue_states, current: fresh, now: checked_at,
            max_age_hours: max_snapshot_age_hours, expected_repository: repository
          ))
        elsif live
          blockers << "missing pre-close snapshot"
        end
        AssuranceSync.close_eligibility(
          snapshot: issue_states, catalog: catalog, resolution: resolution,
          contracts: contracts, audit: audit, now: checked_at, fresh_snapshot: fresh,
          max_age_hours: max_snapshot_age_hours, sync_blockers: blockers,
          expected_repository: repository, live: live
        )
      rescue AssuranceSync::InvalidSnapshot => error
        blockers << "close eligibility unavailable: #{error.message}"
        []
      end
      eligibility_by_number = eligibility.to_h { |item| [item.fetch("number"), item] }
      pending = AssuranceSync.pending_imports(snapshot: issue_states, catalog: catalog)
      records = Array(issue_states["issues"]).to_h { |record| [record.fetch("number"), record] }

      stable_ids = catalog.fetch("issues").to_h do |issue|
        [issue.fetch("number"), AssuranceSync.criterion_ids(issue)]
      end

      legacy_report.fetch("issues").each do |issue|
        number = issue.fetch("number")
        ids = stable_ids.fetch(number)
        issue.fetch("criteria").each_with_index do |criterion, index|
          criterion["id"] = ids.fetch(index)
        end
        record = records[number]
        issue["github_body_sha256"] = record && record["body_sha256"]
        issue["github_revision"] = record && record["revision"]
        issue["close_eligibility"] = eligibility_by_number[number]
      end

      captured_at = begin
        Time.iso8601(issue_states["captured_at"].to_s)
      rescue ArgumentError
        nil
      end
      age_hours = captured_at && ((now.utc - captured_at) / 3600.0).round(2)

      legacy_report.merge(
        "generated_at" => now.utc.iso8601,
        "ok" => blockers.empty?,
        "pending_imports" => pending,
        "blockers" => blockers,
        "github_state_snapshot" => {
          "captured_at" => issue_states["captured_at"],
          "provider" => issue_states["provider"],
          "repository" => issue_states["repository"],
          "repository_id" => issue_states["repository_id"],
          "snapshot_age_hours" => age_hours,
          "pagination_complete" => issue_states.dig("pagination", "complete"),
          "pagination_pages" => issue_states.dig("pagination", "pages"),
          "issue_records" => issue_states.dig("pagination", "issue_records"),
          "excluded_pull_requests" => issue_states.dig("pagination", "excluded_pull_requests"),
          "sync_blockers" => sync_blockers,
          "untracked_closed_review_issues" => Assurance.untracked_closed_review_issues(
            catalog.fetch("issues"), issue_states
          ),
          "pending_closure_issues" => Assurance.pending_closure_issues(
            catalog.fetch("issues"), issue_states
          )
        },
        "close_eligibility" => {
          "mode" => live ? "live" : "offline",
          "eligible_issues" => eligibility.select { |item| item["eligible"] }.map { |item| item["number"] }.sort,
          "close_allowed_issues" => eligibility.select { |item| item["close_allowed"] }.map { |item| item["number"] }.sort,
          "blocked_issues" => ((catalog.fetch("issues").map { |item| item["number"] } -
            eligibility.select { |item| item["eligible"] }.map { |item| item["number"] }) |
            pending.map { |item| item["number"] }).sort
        }
      )
    end

    def validate!(**kwargs)
      report = check(**kwargs)
      blockers = report.fetch("blockers")
      raise Assurance::InvalidAssurance, blockers.join("\n") unless blockers.empty?

      report
    end

    def legacy_projection(catalog:, resolution:, contracts:, issue_states:)
      stable_to_legacy = {}
      catalog.fetch("issues").each do |issue|
        number = issue.fetch("number")
        AssuranceSync.criterion_ids(issue).each_with_index do |stable_id, index|
          stable_to_legacy[stable_id] = "#{number}.C#{index + 1}"
        end
      end

      legacy_contracts = deep_dup(contracts)
      legacy_contracts["criteria"] = contracts.fetch("criteria").to_h do |id, contract|
        [stable_to_legacy[id] || id, deep_dup(contract)]
      end
      Array(legacy_contracts["changes"]).each do |change|
        %w[before after].each do |field|
          next unless change[field].is_a?(Hash)

          change[field] = change[field].to_h do |id, digest|
            [stable_to_legacy[id] || id, digest]
          end
        end
      end

      legacy_resolution = deep_dup(resolution)
      legacy_resolution.fetch("issues").each_value do |entry|
        Array(entry["evidence"]).each do |item|
          item["supported_criteria"] = Array(item["supported_criteria"]).map do |id|
            stable_to_legacy[id] || id
          end
        end
      end

      legacy_states = deep_dup(issue_states)
      legacy_states["schema_version"] = Assurance::STATE_SNAPSHOT_SCHEMA_VERSION

      [catalog, legacy_resolution, legacy_contracts, legacy_states]
    end

    def deep_dup(value)
      case value
      when Hash
        value.to_h { |key, item| [key, deep_dup(item)] }
      when Array
        value.map { |item| deep_dup(item) }
      else
        value
      end
    end
  end
end
