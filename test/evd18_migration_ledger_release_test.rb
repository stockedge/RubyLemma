# frozen_string_literal: true

require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/evd18_migration"
require_relative "../lib/rails_formal/evd18_ledger_sync"
require_relative "../lib/rails_formal/evd18_release_eval"
require_relative "../lib/rails_formal/gap_10_bidir_bounds"
require_relative "../lib/rails_formal/gap_29_spec_governance"
require_relative "../lib/rails_formal/gap_43_five_arm_study"
require_relative "../lib/rails_formal/gap_125_ruby_coverage"
require_relative "../lib/rails_formal/axon05_economics"

class Evd18MigrationLedgerReleaseTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  M = RailsFormal::Evd18Migration
  L = RailsFormal::Evd18LedgerSync
  E = RailsFormal::Evd18ReleaseEval

  def test_mig18_c1_inventories_all_18_legacy_records_at_1e1b32a_and_detects_inconsistencies
    inv = M.inventory_legacy(repo_root: ROOT)
    assert_equal true, inv["reconciled"], inv["reconciliation_errors"].inspect
    assert_equal 18, inv["expected_count"]
    assert_equal 18, inv["inventoried_count"]

    by_id = inv["entries"].each_with_object({}) { |e, h| h[e["id"]] = e }
    # Specific known legacy inconsistencies cited in #226 and #37/#191/#47/#199/#200
    assert_equal "invalid", by_id.fetch("gap_47")["consistency_status"]
    assert_equal "invalid", by_id.fetch("gap_199")["consistency_status"]
    assert_equal "invalid", by_id.fetch("gap_200")["consistency_status"]
    assert by_id.fetch("gap_37")["inconsistency_reasons"].any? { |r| r.include?("hash_mismatch") }, by_id["gap_37"].inspect
    assert by_id.fetch("gap_191")["inconsistency_reasons"].any? { |r| r.include?("hash_mismatch") }, by_id["gap_191"].inspect
  end

  def test_mig18_c3_rejects_deleted_record_and_reinjected_legacy_evidence
    good_entries = M::POPULATION.map do |spec|
      { "id" => spec["id"], "issue_id" => spec["issue_id"], "origin" => "independent_runner", "consistency_status" => "verified" }
    end
    assert_equal true, M.validate_migration_bundle(good_entries)["valid"]

    # Negative 1: delete 1 record -> rejected
    deleted = good_entries[0...-1]
    res_del = M.validate_migration_bundle(deleted)
    assert_equal false, res_del["valid"]
    assert res_del["errors"].any? { |e| e.start_with?("missing_records:") }

    # Negative 2: re-inject 1 legacy record -> rejected
    reinjected = good_entries.map(&:dup)
    reinjected[0]["origin"] = "legacy_manual_edit"
    res_leg = M.validate_migration_bundle(reinjected)
    assert_equal false, res_leg["valid"]
    assert res_leg["errors"].any? { |e| e.start_with?("legacy_or_invalid_evidence_reinjected:") }
  end

  def test_e18_84_1_ledger_sync_expires_legacy_is_idempotent_invalidates_1_input_and_flags_unverified_close
    entries = M::POPULATION.map do |spec|
      {
        "id" => spec["id"], "issue_id" => spec["issue_id"], "origin" => "independent_runner",
        "run_id" => "run-1", "runner_status" => "verified", "consistency_status" => "verified",
        "unit_tests_passed" => true, "unmet_external_requirements" => spec["unmet_external_requirements"],
        "independent_review_status" => "not_run", "input_hashes" => { "a.rb" => "1" * 64 }
      }
    end
    legacy_ledger = {
      "records" => {
        "gap_47" => { "id" => "gap_47", "issue_id" => 47, "origin" => "legacy_manual", "status" => "verified", "input_hashes" => { "a.rb" => "1" * 64 } }
      }
    }
    gh_issues = [{ "number" => 47, "state" => "CLOSED" }]

    sync1 = L.sync(ledger: legacy_ledger, migration_entries: entries, github_issues: gh_issues, target_sha: "1e1b32a")
    assert_equal 18, sync1["record_count"]
    assert_equal 1, sync1["expired_legacy"].length
    assert_equal 47, sync1["expired_legacy"].first["issue_id"]
    assert_equal 1, sync1["reconcile_required"].length
    assert_equal 47, sync1["reconcile_required"].first["issue_id"]

    # Second sync with same inputs -> zero duplicates, zero diffs
    sync2 = L.sync(ledger: sync1, migration_entries: entries, github_issues: gh_issues, target_sha: "1e1b32a")
    assert_equal 18, sync2["record_count"]
    assert_empty sync2["diffs"]

    # Change 1 input hash on gap_29 only -> only gap_29 invalidated
    modified = entries.map { |e| e.merge("input_hashes" => e["input_hashes"].dup) }
    modified.find { |e| e["id"] == "gap_29" }["input_hashes"]["a.rb"] = "2" * 64
    sync3 = L.sync(ledger: sync2, migration_entries: modified, github_issues: gh_issues, target_sha: "1e1b32a")
    invalidated_ids = sync3["records"].values.select { |r| r["invalidated_by_input_change"] }.map { |r| r["id"] }
    assert_equal ["gap_29"], invalidated_ids
  end

  def test_e18_50_1_and_2_release_gate_blocks_on_5_43_47_separates_89_and_splits_three_fields
    all_green = M::POPULATION.map do |spec|
      { "id" => spec["id"], "issue_id" => spec["issue_id"], "runner_status" => "verified",
        "consistency_status" => "verified", "unit_tests_passed" => true, "unmet_external_requirements" => [] }
    end
    assert_equal true, E.evaluate(migration_entries: all_green)["rails_release_ready"]

    # Inject #5 hosted failure, #43 human not run, #47 neutral-only one by one -> each blocks Rails release
    [5, 43, 47].each do |blocker_issue|
      mutated = all_green.map(&:dup)
      row = mutated.find { |r| r["issue_id"] == blocker_issue }
      row["unmet_external_requirements"] = [{ "id" => "unmet_#{blocker_issue}", "missing_dependency" => "external" }]
      ev = E.evaluate(migration_entries: mutated)
      assert_equal false, ev["rails_release_ready"], "Issue ##{blocker_issue} must block Rails release"
    end

    # Inject #89 Kotlin blocked ONLY -> SDK 4-lang not ready, but Rails-only release remains separate
    sdk_blocked = all_green.map(&:dup)
    sdk_blocked.find { |r| r["issue_id"] == 89 }["unmet_external_requirements"] = [{ "id" => "kotlin_kotlinc", "missing_dependency" => "kotlinc" }]
    ev_sdk = E.evaluate(migration_entries: sdk_blocked)
    assert_equal true, ev_sdk["rails_release_ready"]
    assert_equal false, ev_sdk["sdk_4lang_ready"]

    # E18.50.2: empty real measurements never show sample/target values as actuals
    ev_empty = E.evaluate(migration_entries: all_green, real_measurements: { "43" => { "real_data_present" => false, "sample_only" => true, "actual_value" => 40.0, "target_met" => true } })
    row43 = ev_empty["items"].find { |r| r["issue_id"] == 43 }
    assert_equal true, row43["unit_tests_passed"]
    assert_equal false, row43["real_measurement_complete"]
    assert_equal false, row43["kpi_target_met"]
    assert_nil row43["actual_value"]
  end

  def test_additional_evd18_empirical_guards_for_issues_10_43_125_209
    # #10: unexecuted proof binding cannot promote guarantee
    b10 = RailsFormal::Gap10BidirBounds.verify_proof_binding(
      { "path" => "lean_to_ruby", "status" => "not_run", "executed" => false },
      expected_path: "lean_to_ruby"
    )
    assert_equal false, b10["accepted"]
    assert_equal "rejected", b10["status"]

    # #43: 0 human participants cannot claim comprehension improvement
    empty_human = {
      "schema_version" => 1, "kind" => RailsFormal::Gap43FiveArmStudy::DATASET_KIND, "issue_id" => 43,
      "protocol_version" => RailsFormal::Gap43FiveArmStudy.default_protocol["protocol_version"],
      "protocol_sha256" => RailsFormal::Gap43FiveArmStudy.digest_json(RailsFormal::Gap43FiveArmStudy.default_protocol),
      "data_origin" => "human_study", "human_measurement" => true, "anonymous" => true,
      "commit" => "1e1b32a", "artifact_sha256" => "a" * 64, "observed_at" => "2026-12-16T00:00:00Z",
      "participants" => [], "trials" => []
    }
    res43 = RailsFormal::Gap43FiveArmStudy.evaluate(empty_human, now: Time.iso8601("2026-12-16T01:00:00Z"))
    refute_equal "verified", res43["status"]

    # #125: unparseable Ruby file must remain in denominator (never excluded)
    corpus = RailsFormal::Gap125RubyCoverage.coverage([
      { "path" => "ok.rb", "source" => "def f(x)\n  x + 1\nend\n" },
      { "path" => "broken.rb", "source" => "def broken(\n" }
    ])
    assert_equal 2, corpus["denominator"]
    assert_equal true, corpus["denominator_includes_rejected"]
    assert_equal 0, corpus["excluded_count"]
    assert_equal 1, corpus.dig("counts", "rejected")

    # #209: sample-only economics data never yields real_measurement_complete or actual ROI
    all_green = M::POPULATION.map do |spec|
      { "id" => spec["id"], "issue_id" => spec["issue_id"], "runner_status" => "verified",
        "consistency_status" => "verified", "unit_tests_passed" => true, "unmet_external_requirements" => [] }
    end
    ev209 = E.evaluate(
      migration_entries: all_green,
      real_measurements: { "209" => { "real_data_present" => false, "sample_only" => true, "actual_value" => 2.5, "target_met" => true } }
    )
    row209 = ev209["items"].find { |r| r["issue_id"] == 209 }
    assert_equal false, row209["real_measurement_complete"]
    assert_equal false, row209["kpi_target_met"]
    assert_nil row209["actual_value"]
  end
end
