# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/semantic_diff"
require_relative "../lib/rails_formal/policy_expression_backends"
require_relative "../lib/rails_formal/gap_178_verifier"

# Issue #56: semantic diff must not collapse evaluation errors, empty domains,
# type mismatches, or unexpected value differences into an equivalence result.
# Expected values in this file are authored independently of SemanticDiff.
class Issue56SemanticDiffTest < Minitest::Test
  D = RailsFormal::SemanticDiff
  PEB = RailsFormal::PolicyExpressionBackends
  GAP178 = RailsFormal::Gap178Verifier

  def test_equal_ruby_numbers_and_incompatible_set_elements_do_not_hide_type_mismatches
    [[1, 1.0], [1.0, 1], [Set[1], Set["1"]], [Set[1, "a"], Set[1, "a"]]].each do |x, y|
      report = D.expressions(old_source: "x", new_source: "y", domains: { "x" => [x], "y" => [y] })
      assert_equal "incomparable", report.fetch("status")
      assert_equal "type_mismatch", report.fetch("failure_class")
      refute report.fetch("complete")
    end
  end

  def test_both_sides_error_on_the_same_row_is_incomplete_not_no_difference
    report = D.expressions(old_source: "x > 0", new_source: "x >= 1",
                           domains: { "x" => ["not_int"] })

    assert_equal "incomplete", report.fetch("status")
    assert_equal false, report.fetch("complete")
    assert_equal "evaluation_error", report.fetch("failure_class")
    assert_equal 1, report.fetch("evaluation_error_count")
    assert_equal({
                   "domain_empty" => false, "both_sides_evaluated" => 0,
                   "one_side_error" => 0, "both_sides_error" => 1, "uninspected" => 0
                 }, report.fetch("row_evaluation_counts"))
    assert_equal [{ "environment" => { "x" => "not_int" },
                    "old" => :evaluation_error, "new" => :evaluation_error,
                    "change" => "evaluation_error" }], report.fetch("witnesses")
    refute_equal "no_observed_difference", report.fetch("status")
  end

  def test_one_side_error_is_incomparable_and_distinct_from_both_sides_error
    report = D.expressions(old_source: "x > 0", new_source: "x == 1",
                           domains: { "x" => ["not_int", 1, 2] })

    assert_equal "incomparable", report.fetch("status")
    assert_equal false, report.fetch("complete")
    assert_equal "partial_evaluation_error", report.fetch("failure_class")
    assert_equal 1, report.fetch("evaluation_error_count")
    assert_equal({
                   "domain_empty" => false, "both_sides_evaluated" => 2,
                   "one_side_error" => 1, "both_sides_error" => 0, "uninspected" => 0
                 }, report.fetch("row_evaluation_counts"))
    error = report.fetch("witnesses").find { |row| row["change"] == "evaluation_error" }
    refute_nil error
    assert_equal({ "x" => "not_int" }, error.fetch("environment"))
    assert_equal :evaluation_error, error.fetch("old")
    assert_equal false, error.fetch("new")

    reverse = D.expressions(old_source: "x == 1", new_source: "x > 0",
                            domains: { "x" => ["not_int"] })
    assert_equal "incomplete", reverse.fetch("status")
    assert_equal false, reverse.fetch("complete")
    assert_equal 1, reverse.dig("row_evaluation_counts", "one_side_error")
    assert_equal 0, reverse.dig("row_evaluation_counts", "both_sides_error")
    assert_equal false, reverse.fetch("witnesses").first.fetch("old")
    assert_equal :evaluation_error, reverse.fetch("witnesses").first.fetch("new")
  end

  def test_empty_domain_is_incomplete_with_explicit_reason_and_markdown_boundary
    report = D.expressions(old_source: "x > 0", new_source: "x >= 1",
                           domains: { "x" => [] })

    assert_equal "incomplete", report.fetch("status")
    assert_equal false, report.fetch("complete")
    assert_equal "empty_domain", report.fetch("failure_class")
    assert_equal "empty evaluation domain", report.fetch("error")
    assert_equal 0, report.fetch("domain_size")
    assert_equal 0, report.fetch("evaluation_error_count")
    assert_equal [], report.fetch("witnesses")
    assert_equal({
                   "domain_empty" => true, "both_sides_evaluated" => 0,
                   "one_side_error" => 0, "both_sides_error" => 0, "uninspected" => 1
                 }, report.fetch("row_evaluation_counts"))
    markdown = D.to_markdown(report)
    refute_includes markdown, "No difference was observed"
    assert_includes markdown, "No difference conclusion was reached"

    old_document = { "expressions" => [{ "id" => "e1", "source" => "x > 0" }],
                     "invariants" => [], "operations" => [] }
    new_document = { "expressions" => [{ "id" => "e1", "source" => "x >= 1" }],
                     "invariants" => [], "operations" => [] }
    documents = D.documents(old_document, new_document, domains: { "e1" => { "x" => [] } })
    assert_equal "incomplete", documents.fetch("status")
    assert_equal false, documents.fetch("complete")
    pr = D.pr_report(old_document, new_document, domains: { "e1" => { "x" => [] } })
    assert_equal "blocked_incomplete", pr.fetch("status")
    assert_equal false, pr.fetch("safe_merge_recommended")
    assert_equal false, pr.fetch("no_change_proven")
  end

  def test_type_mismatch_in_domain_or_returned_values_is_not_equivalence
    domain_mismatch = D.expressions(old_source: "x > 0", new_source: "x >= 1",
                                    domains: { "x" => [true] })
    assert_equal "incomplete", domain_mismatch.fetch("status")
    assert_equal false, domain_mismatch.fetch("complete")
    assert_equal "evaluation_error", domain_mismatch.fetch("failure_class")
    assert_equal 1, domain_mismatch.dig("row_evaluation_counts", "both_sides_error")

    value_mismatch = D.expressions(old_source: "x", new_source: "x == 1",
                                   domains: { "x" => [1] })
    assert_equal "incomparable", value_mismatch.fetch("status")
    assert_equal false, value_mismatch.fetch("complete")
    assert_equal "type_mismatch", value_mismatch.fetch("failure_class")
    assert_equal({ "type_mismatch" => 1 }, value_mismatch.fetch("change_counts"))
    assert_equal [{ "environment" => { "x" => 1 }, "old" => 1, "new" => true,
                    "change" => "type_mismatch" }], value_mismatch.fetch("witnesses")
  end

  def test_boolean_numeric_set_and_error_classification_is_type_safe
    assert_equal "allow_to_deny", D.classify(true, false)
    assert_equal "deny_to_allow", D.classify(false, true)
    assert_equal "value_changed", D.classify(1, 2)
    assert_equal "set_changed", D.classify(Set[1], Set[1, 2])
    assert_equal "evaluation_error", D.classify(:evaluation_error, true)
    assert_equal "evaluation_error", D.classify(true, :evaluation_error)
    assert_equal "type_mismatch", D.classify(1, "1")
    assert_equal "type_mismatch", D.classify(true, 1)
    assert_equal "type_mismatch", D.classify(Set[1], 1)
    assert_equal "unchanged", D.classify(1, 1)
    unexpected_old = Object.new
    unexpected_new = Object.new
    assert_equal "other", D.classify(unexpected_old, unexpected_new)

    numeric = D.expressions(old_source: "x", new_source: "1", domains: { "x" => [1, 2] })
    assert_equal "differences_found", numeric.fetch("status")
    assert_equal true, numeric.fetch("complete")
    assert_equal({ "value_changed" => 1 }, numeric.fetch("change_counts"))
    assert_equal({ "x" => 2 }, numeric.fetch("witnesses").first.fetch("environment"))

    set_report = D.expressions(old_source: "s", new_source: "Set(1, 2)",
                               domains: { "s" => [Set[1, 2], Set[1, 2, 3]] })
    assert_equal "differences_found", set_report.fetch("status")
    assert_equal true, set_report.fetch("complete")
    assert_equal({ "set_changed" => 1 }, set_report.fetch("change_counts"))
    assert_equal Set[1, 2, 3], set_report.fetch("witnesses").first.fetch("old")
    assert_equal Set[1, 2], set_report.fetch("witnesses").first.fetch("new")

    unexpected = D.expressions(old_source: "\"a\"", new_source: "\"b\"", domains: {})
    assert_equal "incomparable", unexpected.fetch("status")
    assert_equal false, unexpected.fetch("complete")
    assert_equal "unexpected_value_difference", unexpected.fetch("failure_class")
    assert_equal({ "other" => 1 }, unexpected.fetch("change_counts"))

    old_operation = { "operations" => [{ "id" => "op", "guard" => "x", "updates" => {} }] }
    new_operation = { "operations" => [{ "id" => "op", "guard" => "1", "updates" => {} }] }
    operations = D.operations(old_operation, new_operation, domains: { "x" => [1, 2] })
    assert_equal "differences_found", operations.fetch("status")
    assert_equal true, operations.fetch("complete")
    assert_equal "value_changed", operations.fetch("differences").first.fetch("change")

    equal_number = D.operations(old_operation, new_operation, domains: { "x" => [1.0] })
    assert_equal "incomparable", equal_number.fetch("status")
    assert_equal "type_mismatch", equal_number.fetch("differences").first.fetch("change")

    mismatched_operation = D.operations(
      old_operation,
      { "operations" => [{ "id" => "op", "guard" => "true", "updates" => {} }] },
      domains: { "x" => [1] }
    )
    assert_equal "incomparable", mismatched_operation.fetch("status")
    assert_equal false, mismatched_operation.fetch("complete")
    assert_equal "type_mismatch", mismatched_operation.fetch("differences").first.fetch("change")
  end

  def test_normal_no_difference_and_difference_controls_stay_complete
    none = D.expressions(old_source: "x > 0", new_source: "x >= 1",
                         domains: { "x" => [-1, 0, 1, 2] })
    assert_equal "no_observed_difference", none.fetch("status")
    assert_equal true, none.fetch("complete")
    assert_nil none.fetch("failure_class")
    assert_equal 0, none.fetch("evaluation_error_count")
    assert_equal 4, none.dig("row_evaluation_counts", "both_sides_evaluated")
    assert_equal [], none.fetch("witnesses")

    changed = D.expressions(old_source: "x > 0", new_source: "x >= 0",
                            domains: { "x" => [0, 1] })
    assert_equal "differences_found", changed.fetch("status")
    assert_equal true, changed.fetch("complete")
    assert_nil changed.fetch("failure_class")
    assert_equal 2, changed.dig("row_evaluation_counts", "both_sides_evaluated")
    assert_equal [{ "environment" => { "x" => 0 }, "old" => false, "new" => true,
                    "change" => "deny_to_allow" }], changed.fetch("witnesses")
  end

  def test_observation_contract_keeps_one_sided_errors_separate_from_normal_rows
    diff = D.expressions(old_source: "x > 0", new_source: "true",
                         domains: { "x" => ["not_int", 1] })

    assert_equal "incomparable", diff.fetch("status")
    assert_equal false, diff.fetch("complete")
    assert_equal "partial_evaluation_error", diff.fetch("failure_class")
    assert_equal 2, diff.fetch("domain_size")
    assert_equal 1, diff.fetch("evaluation_error_count")
    assert_equal({ "domain_empty" => false, "both_sides_evaluated" => 1,
                   "one_side_error" => 1, "both_sides_error" => 0,
                   "uninspected" => 0 }, diff.fetch("row_evaluation_counts"))

    error_row = diff.fetch("witnesses").find { |row| row.fetch("change") == "evaluation_error" }
    assert_equal({ "x" => "not_int" }, error_row.fetch("environment"))
    assert_equal :evaluation_error, error_row.fetch("old")
    assert_equal true, error_row.fetch("new")
  end

  def test_independent_ruby_oracle_agrees_on_boolean_numeric_and_set_witnesses
    boolean_domain = [-1, 0, 1, 2]
    boolean_expected = boolean_domain.filter_map do |x|
      old_value = x > 0
      new_value = x >= 1
      next if old_value == new_value

      { "environment" => { "x" => x }, "old" => old_value, "new" => new_value,
        "change" => old_value ? "allow_to_deny" : "deny_to_allow" }
    end
    boolean_report = D.expressions(old_source: "x > 0", new_source: "x >= 1",
                                   domains: { "x" => boolean_domain })
    assert_equal boolean_expected, boolean_report.fetch("witnesses")

    numeric_expected = [1, 2].filter_map do |x|
      old_value = x
      new_value = 1
      next if old_value == new_value

      { "environment" => { "x" => x }, "old" => old_value, "new" => new_value,
        "change" => "value_changed" }
    end
    numeric_report = D.expressions(old_source: "x", new_source: "1", domains: { "x" => [1, 2] })
    assert_equal numeric_expected, numeric_report.fetch("witnesses")

    set_domain = [Set[1, 2], Set[1, 2, 3]]
    set_expected = set_domain.filter_map do |value|
      old_value = value
      new_value = Set[1, 2]
      next if old_value == new_value

      { "environment" => { "s" => value }, "old" => old_value, "new" => new_value,
        "change" => "set_changed" }
    end
    set_report = D.expressions(old_source: "s", new_source: "Set(1, 2)",
                               domains: { "s" => set_domain })
    assert_equal set_expected, set_report.fetch("witnesses")
  end

  def test_gap_178_observation_contract_rejects_error_empty_domain_and_type_mismatch
    cases = {
      "both_error" => ["x > 0", "x >= 1", { "x" => ["not_int"] }],
      "empty_domain" => ["x > 0", "x >= 1", { "x" => [] }],
      "domain_type_mismatch" => ["x > 0", "x >= 1", { "x" => [true] }]
    }
    cases.each do |label, (old_source, new_source, domains)|
      diff = D.expressions(old_source: old_source, new_source: new_source, domains: domains)
      refute_equal "no_observed_difference", diff.fetch("status"), label
      assert_equal false, diff.fetch("complete"), label

      backend = PEB.validate("x > 0", variables: ["x"], domains: domains,
                             required_backends: ["ruby"])
      assert_equal "incomplete", backend.fetch("status"), label
      assert_equal false, backend.fetch("complete"), label

      claim = gap_claim_from_diff(diff, "ISSUE56-#{label}")
      verdict = GAP178.check_guarantee_claim(claim)
      assert_equal "rejected", verdict.fetch("status"), "#{label}: #{verdict.inspect}"
      assert_equal false, verdict.fetch("guarantee"), label
    end

    empty_payload = GAP178.evaluate_payload({ "operation" => "policy_expression_empty_domain" })
    assert_equal "rejected", empty_payload.fetch("verdict")

    positive_diff = D.expressions(old_source: "x > 0", new_source: "x >= 1",
                                  domains: { "x" => [0, 1] })
    positive = GAP178.check_guarantee_claim(gap_claim_from_diff(positive_diff, "ISSUE56-positive"))
    assert_equal "accepted", positive.fetch("status"), positive.inspect
    assert_equal true, positive.fetch("guarantee")
  end

  private

  def gap_claim_from_diff(report, id)
    left = nil
    right = nil
    status = "unknown"
    case report.fetch("status")
    when "no_observed_difference"
      left = true
      right = true
      status = "verified"
    when "differences_found"
      witness = Array(report["witnesses"]).first || {}
      left = witness["old"] if [true, false].include?(witness["old"])
      right = witness["new"] if [true, false].include?(witness["new"])
      status = "verified"
    end
    GAP178.positive_guarantee_claim.merge(
      "claim_id" => id,
      "left_observation" => left,
      "right_observation" => right,
      "domain_size" => report.fetch("domain_size").to_i,
      "evidence_count" => report.fetch("domain_size").to_i,
      "status" => status
    )
  end
end
