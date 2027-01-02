# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "time"
require_relative "../lib/rails_formal/assurance_ledger"
require_relative "../lib/rails_formal/assurance_sync"

# G5 synchronization and close-eligibility gate for the strengthened issues.
# It is intentionally offline after the live snapshot refresh: no network call
# is made here, and no GitHub write is possible. The test fails when the
# snapshot is stale, when a body/revision/condition ID or contract hash drifts,
# when a review issue is outside the ledger, or when an issue with a not_run
# mandatory condition is reported close-eligible.
class GGateSyncTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  TARGETS = [21, 30, 31, 34, 35, 49, 54, 60, 62, 63].freeze
  MAX_AGE_HOURS = 168

  def load_json(path)
    JSON.parse(File.read(File.join(ROOT, path), encoding: "utf-8"))
  end

  def catalog
    @catalog ||= load_json("rails_formal/assurance/issues.json")
  end

  def contracts
    @contracts ||= load_json("rails_formal/assurance/criterion_contracts.json")
  end

  def resolution
    @resolution ||= load_json("rails_formal/assurance/resolution.json")
  end

  def audit
    @audit ||= load_json("rails_formal/assurance/audit_findings.json")
  end

  def snapshot
    @snapshot ||= begin
      path = ENV["RF_G5_SNAPSHOT"]
      pin = ENV["RF_G5_SNAPSHOT_SHA256"]
      if path || pin
        bytes = File.binread(ENV.fetch("RF_G5_SNAPSHOT"))
        assert_equal pin, Digest::SHA256.hexdigest(bytes), "G5 snapshot digest mismatch"
        JSON.parse(bytes.force_encoding("UTF-8"), allow_duplicate_key: false)
      else
        load_json("rails_formal/assurance/github_issue_state.json")
      end
    end
  end

  def target_issues
    @target_issues ||= catalog.fetch("issues").select { |issue| TARGETS.include?(issue.fetch("number")) }
  end

  def records
    @records ||= snapshot.fetch("issues").to_h { |record| [record.fetch("number"), record] }
  end

  def g4_reviews
    @g4_reviews ||= [
      load_json("rails_formal/assurance/g4_review.json"),
      load_json("rails_formal/assurance/g4_review_34.json")
    ]
  end

  def g4_verified
    @g4_verified ||= g4_reviews.flat_map { |review| Array(review.fetch("issues")) }
                               .select { |issue| issue.fetch("verdict") == "verified" }
                               .map { |issue| issue.fetch("number") }
  end

  def test_snapshot_is_fresh_complete_and_excludes_pull_requests
    RailsFormal::AssuranceSync.validate_snapshot!(
      snapshot, now: Time.now.utc, max_age_hours: MAX_AGE_HOURS,
      expected_repository: RailsFormal::AssuranceSync::DEFAULT_REPOSITORY,
      expected_repository_id: catalog.fetch("github_snapshot").fetch("repository_id")
    )
    assert_equal true, snapshot.dig("pagination", "complete")
    assert_operator snapshot.dig("pagination", "excluded_pull_requests"), :>, 0
    assert_operator snapshot.fetch("issues").length, :>=, 63
    assert_equal "gh_api", snapshot.fetch("provider")
  end

  def test_snapshot_with_the_right_name_but_wrong_identity_is_rejected
    wrong = snapshot.merge("repository_id" => "another-repository")
    error = assert_raises(RailsFormal::AssuranceSync::InvalidSnapshot) do
      RailsFormal::AssuranceSync.validate_snapshot!(
        wrong, now: Time.iso8601(wrong.fetch("captured_at")), max_age_hours: MAX_AGE_HOURS,
        expected_repository_id: catalog.fetch("github_snapshot").fetch("repository_id")
      )
    end
    assert_includes error.message, "repository id"
  end

  def test_target_issue_bodies_revisions_conditions_and_contracts_are_synchronized
    blockers = RailsFormal::AssuranceSync.sync_blockers(
      snapshot: snapshot, catalog: catalog, resolution: resolution,
      contracts: contracts, audit: audit, now: Time.now.utc,
      max_age_hours: MAX_AGE_HOURS, expected_repository: RailsFormal::AssuranceSync::DEFAULT_REPOSITORY
    )
    assert_empty blockers

    target_issues.each do |issue|
      number = issue.fetch("number")
      record = records.fetch(number)
      expected_state = g4_verified.include?(number) ? "CLOSED" : "OPEN"
      assert_equal expected_state, record.fetch("state"), "##{number} state must match its G4 verdict"
      assert_equal issue.fetch("title"), record.fetch("title")
      assert_equal issue.dig("requirements", "body_sha256"), record.fetch("body_sha256")
      assert_equal issue.dig("requirements", "issue_revision"), record.fetch("revision")

      parsed = RailsFormal::AssuranceSync.parse_conditions(
        number, record.fetch("body"), known: issue.dig("requirements", "criteria")
      )
      assert_equal issue.fetch("criterion_ids"), parsed.map { |condition| condition.fetch("id") }
      parsed.each do |condition|
        contract = contracts.fetch("criteria").fetch(condition.fetch("id"))
        assert_equal condition.fetch("body_id"), contract.fetch("body_id")
        assert_equal condition.fetch("normalized_sha256"), contract.fetch("normalized_sha256")
      end
      assert_equal issue.fetch("criterion_ids").length,
                   resolution.fetch("issues").fetch(number.to_s).fetch("criteria").length
      assert audit.fetch("issues").key?(number.to_s)
    end
  end

  def test_review_issues_are_in_the_ledger_not_the_allowlist
    allowlisted = Array(catalog["untracked_issue_allowlist"]).map { |entry| entry.fetch("number") }
    [54, 60, 62, 63].each do |number|
      refute_includes allowlisted, number, "##{number} must not be hidden in the untracked allowlist"
      issue = catalog.fetch("issues").find { |item| item.fetch("number") == number }
      assert_match(/\[review\]/i, issue.fetch("title"))
    end
  end

  def test_close_eligibility_blocks_every_target_on_g4_and_never_claims_resolved
    eligibility = RailsFormal::AssuranceSync.close_eligibility(
      snapshot: snapshot, catalog: catalog, resolution: resolution,
      contracts: contracts, audit: audit, now: Time.now.utc,
      max_age_hours: MAX_AGE_HOURS, expected_repository: RailsFormal::AssuranceSync::DEFAULT_REPOSITORY,
      live: false
    ).to_h { |item| [item.fetch("number"), item] }

    target_issues.each do |issue|
      number = issue.fetch("number")
      entry = resolution.fetch("issues").fetch(number.to_s)
      item = eligibility.fetch(number)
      g4_status = issue.fetch("criterion_ids").then { |ids|
        index = ids.index("#{number}.G4")
        entry.fetch("criteria").fetch(index)
      }
      if g4_verified.include?(number)
        assert_equal "resolved", entry.fetch("status"), "##{number} is G4-verified"
        assert_equal "tested", g4_status
        refute item.fetch("close_allowed"), "offline snapshots may never authorize a close"
      else
        refute_equal "resolved", entry.fetch("status"), "##{number} cannot be resolved before G4"
        refute item.fetch("eligible"), "##{number} must not be close-eligible while G4 is not_run"
        refute item.fetch("close_allowed"), "offline snapshots may never authorize a close"
        assert item.fetch("blockers").any? { |blocker| blocker.include?("#{number}.G4") },
               "##{number} close blockers must name G4: #{item['blockers'].inspect}"
        assert_equal "not_run", g4_status
      end
    end
  end

  def test_every_not_run_condition_has_no_claimed_evidence_and_g4_is_explicit
    target_issues.each do |issue|
      number = issue.fetch("number")
      entry = resolution.fetch("issues").fetch(number.to_s)
      issue.fetch("criterion_ids").each_with_index do |id, index|
        status = entry.fetch("criteria").fetch(index)
        next unless status == "not_run"

        evidence = Array(entry["evidence"]).select do |item|
          Array(item["supported_criteria"]).include?(id)
        end
        assert_empty evidence, "##{number}: #{id} is not_run but cites completed evidence"
      end
      next if g4_verified.include?(number)

      g4_index = issue.fetch("criterion_ids").index("#{number}.G4")
      assert_equal "not_run", entry.fetch("criteria").fetch(g4_index)
      assert_includes Array(audit.dig("issues", number.to_s, "required_to_close")), "#{number}.G4"
    end
  end
end
