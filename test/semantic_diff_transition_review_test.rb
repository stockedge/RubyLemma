# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/semantic_diff"

# Focused coverage for #57: operation transitions may differ only in their
# source state or only inside a nested outcome, and an empty guard domain is
# not evidence that the guard is unchanged.
class SemanticDiffTransitionReviewTest < Minitest::Test
  D = RailsFormal::SemanticDiff

  def operation(overrides = {})
    { "id" => "approve", "from" => "pending", "to" => "approved",
      "guard" => "true", "updates" => {} }.merge(overrides)
  end

  def test_source_state_only_change_is_reported
    old_model = { "operations" => [operation] }
    new_model = { "operations" => [operation("from" => "escalated")] }

    report = D.operations(old_model, new_model)

    assert_equal "differences_found", report.fetch("status"), report.inspect
    assert report.fetch("complete")
    change = report.fetch("differences").find { |row| row["change"] == "source_state_changed" }
    refute_nil change, report.fetch("differences").inspect
    assert_equal "pending", change.fetch("old_from")
    assert_equal "escalated", change.fetch("new_from")
  end

  def test_outcome_only_guard_change_is_reported
    old_model = { "operations" => [operation("outcomes" => [
      { "id" => "ok", "guard" => "true", "updates" => {} }
    ])] }
    new_model = { "operations" => [operation("outcomes" => [
      { "id" => "ok", "guard" => "x > 0", "updates" => {} }
    ])] }

    report = D.operations(old_model, new_model, domains: { "x" => [0, 1] })

    assert_equal "differences_found", report.fetch("status"), report.inspect
    changes = report.fetch("differences").map { |row| row.fetch("change") }
    refute_includes changes, "unchanged"
    assert_includes changes, "outcome_changed"
    row = report.fetch("differences").find { |item| item["change"] == "outcome_changed" }
    assert_equal "ok", row.fetch("outcome")
  end

  def test_outcome_only_update_change_is_reported
    old_model = { "operations" => [operation("outcomes" => [
      { "id" => "ok", "guard" => "true", "updates" => { "used" => "used" } }
    ])] }
    new_model = { "operations" => [operation("outcomes" => [
      { "id" => "ok", "guard" => "true", "updates" => { "used" => "used + 1" } }
    ])] }

    report = D.operations(old_model, new_model, domains: { "used" => [0, 1] })

    assert_equal "differences_found", report.fetch("status"), report.inspect
    assert report.fetch("differences").any? { |row| row["change"] == "outcome_changed" }
  end

  def test_outcome_added_and_removed_are_reported
    old_model = { "operations" => [operation("outcomes" => [
      { "id" => "ok", "guard" => "true", "updates" => {} },
      { "id" => "retry", "guard" => "true", "updates" => {} }
    ])] }
    new_model = { "operations" => [operation("outcomes" => [
      { "id" => "ok", "guard" => "true", "updates" => {} },
      { "id" => "reject", "guard" => "true", "updates" => {} }
    ])] }

    report = D.operations(old_model, new_model)

    assert_equal "differences_found", report.fetch("status"), report.inspect
    changes = report.fetch("differences").map { |row| row.fetch("change") }
    assert_includes changes, "outcome_removed"
    assert_includes changes, "outcome_added"
  end

  def test_empty_guard_domain_is_incomplete_not_unchanged
    old_model = { "operations" => [operation("guard" => "x > 0")] }
    new_model = { "operations" => [operation("guard" => "x >= 0")] }

    report = D.operations(old_model, new_model, domains: { "x" => [] })

    assert_equal "incomplete", report.fetch("status"), report.inspect
    assert_equal false, report.fetch("complete")
    refute_equal "no_observed_difference", report.fetch("status")
    row = report.fetch("differences").find { |item| item["change"] == "incomplete" }
    refute_nil row, report.fetch("differences").inspect
    assert_includes row.fetch("reason"), "empty guard"
  end

  def test_empty_guard_domain_keeps_documents_and_pr_blocked
    old_document = { "expressions" => [], "invariants" => [],
                     "operations" => [operation("guard" => "x > 0")] }
    new_document = { "expressions" => [], "invariants" => [],
                     "operations" => [operation("guard" => "x >= 0")] }
    domains = { "x" => [] }

    documents = D.documents(old_document, new_document, domains: domains)

    assert_equal "incomplete", documents.fetch("status"), documents.inspect
    assert_equal "incomplete", documents.dig("layer_status", "operations")
    assert documents.fetch("incomplete_changes").any? { |item| item["section"] == "operations" }

    pr = D.pr_report(old_document, new_document, domains: domains)

    assert_equal "blocked_incomplete", pr.fetch("status"), pr.inspect
    assert_equal "blocked", pr.fetch("merge_recommendation")
    refute pr.fetch("safe_merge_recommended")
  end

  def test_duplicate_transition_keys_do_not_silently_overwrite_differences
    model = { "operations" => [operation] }
    duplicate = { "operations" => [operation("from" => "other"), operation] }
    ambiguous = { "operations" => [operation("outcomes" => [{ "id" => "ok" }, { "id" => "ok" }])] }
    [duplicate, ambiguous].each do |candidate|
      report = D.operations(candidate, model)
      refute report.fetch("complete")
      assert_equal "incomparable", report.fetch("status")
    end
  end

  def test_removing_target_is_observable
    model = { "operations" => [operation] }
    changed = { "operations" => [operation.reject { |key, _| key == "to" }] }
    assert_equal 1, D.operations(model, changed).dig("change_counts", "target_state_changed")
  end

  def test_identical_outcomes_do_not_produce_spurious_transition_rows
    model = { "operations" => [operation("outcomes" => [
      { "id" => "ok", "guard" => "x > 0", "updates" => {} }
    ])] }

    report = D.operations(model, model, domains: { "x" => [0, 1] })

    assert_equal ["unchanged"], report.fetch("differences").map { |row| row.fetch("change") }
    assert_equal "no_observed_difference", report.fetch("status")
    refute report.fetch("change_counts").key?("source_state_changed")
    refute report.fetch("change_counts").key?("outcome_changed")
  end
end
