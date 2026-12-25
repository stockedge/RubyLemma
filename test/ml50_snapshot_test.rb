# frozen_string_literal: true

require "minitest/autorun"
require_relative "ml50_test_helper"

class ML50SnapshotTest < Minitest::Test
  include ML50TestHelper

  def test_snapshot_is_exactly_fifty_with_stable_ids_ranks_and_issue_ids
    RailsFormal::ML50.validate_snapshot!(snapshot, root: root)
    assert_equal 50, snapshot.fetch("languages").length
    assert_equal (1..50).to_a, snapshot.fetch("languages").map { |row| row.fetch("tiobe_rank") }.sort
    assert_equal (110..159).to_a, snapshot.fetch("languages").map { |row| row.fetch("issue") }.sort
    assert_equal (1..50).map { |index| format("ML50-L%02d", index) }.sort,
                 snapshot.fetch("languages").map { |row| row.fetch("ml50_id") }.sort
    snapshot.fetch("languages").each do |language|
      assert_equal "2026-08", language.fetch("snapshot_month")
      refute_empty language.fetch("dialect")
      refute_empty language.fetch("version")
      refute_empty language.fetch("source_url")
      assert_match(/\A\d{4}-\d{2}-\d{2}T/, language.fetch("captured_at"))
    end
  end

  def test_august_is_provisional_until_december_is_confirmed
    assert_equal "provisional", snapshot.fetch("status")
    assert_equal "2026-08", snapshot.dig("source", "observed_month")
    assert_equal "2026-12", snapshot.fetch("target_month")
    refute snapshot.dig("target_confirmation", "confirmed")
    assert_nil snapshot.dig("target_confirmation", "confirmed_at")
    refute_empty snapshot.fetch("status_reason")
  end

  def test_schema_rejects_missing_required_fields
    document = snapshot_with("missing_dialect")
    assert_invalid("JSON Schema") { RailsFormal::ML50.validate_snapshot!(document, root: root) }
  end

  def test_duplicate_ids_are_rejected
    assert_invalid("unique") { RailsFormal::ML50.validate_snapshot!(snapshot_with("duplicate_id"), root: root) }
  end

  def test_duplicate_issue_ids_are_rejected
    assert_invalid("issue IDs must be unique") do
      RailsFormal::ML50.validate_snapshot!(snapshot_with("duplicate_issue"), root: root)
    end
  end

  def test_duplicate_language_names_are_rejected
    assert_invalid("names must be unique") do
      RailsFormal::ML50.validate_snapshot!(snapshot_with("duplicate_name"), root: root)
    end
  end

  def test_rank_gaps_and_duplicate_ranks_are_rejected
    assert_invalid("ranks must be exactly 1..50") do
      RailsFormal::ML50.validate_snapshot!(snapshot_with("rank_gap"), root: root)
    end
  end

  def test_month_mismatch_between_rows_and_source_is_rejected
    assert_invalid("snapshot month differs") do
      RailsFormal::ML50.validate_snapshot!(snapshot_with("month_mismatch"), root: root)
    end
  end

  def test_an_august_snapshot_cannot_be_confirmed_as_december
    assert_invalid("must be provisional") do
      RailsFormal::ML50.validate_snapshot!(snapshot_with("confirmed_august"), root: root)
    end
  end

  def test_unapproved_substitution_is_rejected
    assert_invalid("unapproved language substitution at rank 50") do
      RailsFormal::ML50.validate_snapshot!(snapshot_with("unapproved_substitution"), root: root)
    end
  end

  def test_inline_approval_is_not_independent_authorization
    assert_invalid("unregistered target") do
      RailsFormal::ML50.validate_snapshot!(snapshot_with("approved_substitution"), root: root)
    end
  end

  def test_substitution_with_explicit_approval_is_accepted
    document = snapshot_with("approved_substitution")
    registered = ML50::Canonical.sha256(document)
    reviewer = RailsFormal::ML50.dup
    reviewer.define_singleton_method(:registered_target_digest) { registered }
    reviewer.validate_snapshot!(document, root: root)
    changed = deep_dup(document)
    changed["languages"].first["version"] = "unreviewed"
    assert_invalid("unregistered target") { reviewer.validate_snapshot!(changed, root: root) }
    assert_equal "Solidity", document.fetch("languages").find { |row| row.fetch("tiobe_rank") == 50 }.fetch("tiobe_name")
    assert_equal 1, document.fetch("substitutions").length
  end

  def test_coordinated_target_replacement_is_not_authorized
    candidate = deep_dup(snapshot)
    candidate["baseline_2026_08"]["languages_by_rank"][0] = "Other"
    candidate["languages"].first["tiobe_name"] = "Other"
    assert_invalid("unregistered target") { RailsFormal::ML50.validate_snapshot!(candidate, root: root) }
  end

  def test_december_rank_or_rating_changes_require_a_new_observation
    candidate = deep_dup(december)
    candidate["languages"][0]["rank"], candidate["languages"][1]["rank"] = 2, 1
    assert_invalid("unregistered observation") do
      RailsFormal::ML50.validate_december_observation!(candidate, snapshot: snapshot)
    end
    candidate = deep_dup(december)
    candidate["languages"].first["rating"] = "21.00%"
    assert_invalid("unregistered observation") do
      RailsFormal::ML50.validate_december_observation!(candidate, snapshot: snapshot)
    end
  end

  def test_orphan_substitution_is_rejected
    assert_invalid("does not match the snapshot row") do
      RailsFormal::ML50.validate_snapshot!(snapshot_with("orphan_substitution"), root: root)
    end
  end

  def test_every_language_has_a_unique_issue_and_an_issue_url
    numbers = snapshot.fetch("languages").map { |row| row.fetch("issue") }
    assert_equal numbers.uniq, numbers
    snapshot.fetch("languages").each do |language|
      assert_equal "https://github.com/stockedge/lean-ruby-transpiler/issues/#{language.fetch('issue')}",
                   language.fetch("issue_url")
    end
  end

  def test_december_observation_is_captured_but_unapproved
    RailsFormal::ML50.validate_december_observation!(december, snapshot: snapshot)
    assert_equal "2026-12", december.fetch("observed_month")
    assert_equal "unapproved", december.fetch("status")
    refute december.fetch("applied")
    assert_nil december.fetch("approval_issue")
    assert_match(RailsFormal::ML50::SHA256_PATTERN, december.fetch("raw_html_sha256"))
    assert_equal 50, december.fetch("languages").length
    assert_equal 7, december.fetch("diff_vs_provisional").fetch("added").length
    assert_equal 7, december.fetch("diff_vs_provisional").fetch("dropped").length
    assert_includes december.fetch("diff_vs_provisional").fetch("added"), "Solidity"
    assert_includes december.fetch("diff_vs_provisional").fetch("dropped"), "PowerShell"
  end

  def test_december_observation_cannot_be_applied_without_approval
    assert_invalid("must not be applied") do
      RailsFormal::ML50.validate_december_observation!(december_with("december_applied_without_approval"), snapshot: snapshot)
    end
  end

  def test_december_observation_month_mismatch_is_rejected
    assert_invalid("month must be 2026-12") do
      RailsFormal::ML50.validate_december_observation!(december_with("december_month_mismatch"), snapshot: snapshot)
    end
  end

  def test_december_diff_is_recomputed_from_the_lists
    document = deep_dup(december)
    document.fetch("diff_vs_provisional")["added"] = ["Fabricated"]
    assert_invalid("added list is stale") do
      RailsFormal::ML50.validate_december_observation!(document, snapshot: snapshot)
    end
  end

  def test_target_diff_preserves_identity_instead_of_reusing_ranks
    report = RailsFormal::ML50.target_diff(root: root)
    path = File.join(root, "rails_formal/ml50/observations/target-diff-2026-12.json")
    assert_equal JSON.parse(File.read(path, encoding: "utf-8")), report
    assert_equal false, report.fetch("applied")
    assert_equal({ "unchanged" => 8, "moved" => 35, "added" => 7, "dropped" => 7 }, report.fetch("counts"))
    rows = report.fetch("languages")
    assert_equal 57, rows.map { |row| row.fetch("name") }.uniq.length
    assert_equal (1..50).to_a, rows.filter_map { |row| row["observed_rank"] }.sort
    assert_equal (110..159).to_a, rows.filter_map { |row| row["previous_issue"] }.sort
    rows.select { |row| row["change"] == "added" }.each do |row|
      assert_nil row.fetch("previous_id")
      assert_nil row.fetch("previous_issue")
    end
    java = rows.find { |row| row["name"] == "Java" }
    assert_equal [4, 3, 113], java.values_at("previous_rank", "observed_rank", "previous_issue")
  end
end
