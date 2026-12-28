# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/semantic_diff"

# RF40.W2: independent positive/negative verification for concrete semantic
# diff scenarios (tenant guard deletion, boundary change, approval update
# columns, and assumption/dependency changes). Expected witnesses are derived
# by small independent Ruby oracles, not by the diff implementation itself.
require_relative "support/rf40_replay_probe"

class Rf40SemanticDiffW2Test < Minitest::Test
  include RailsFormal::ReplayProbe
  D = RailsFormal::SemanticDiff
  ROOT = File.expand_path("..", __dir__)
  FIXTURE_ROOT = File.join(ROOT, "test/fixtures/spec_views/rf40_w2")

  def fixture_json(path)
    JSON.parse(File.read(path, encoding: "utf-8"))
  end

  def write_json(path, document)
    FileUtils.mkdir_p(File.dirname(path))
    File.write(path, JSON.pretty_generate(document) + "\n")
  end

  def fixture_documents
    [
      fixture_json(File.join(FIXTURE_ROOT, "base/contract.json")),
      fixture_json(File.join(FIXTURE_ROOT, "head/contract.json"))
    ]
  end

  def fixture_domains
    fixture_json(File.join(FIXTURE_ROOT, "domains.json"))
  end

  def replay_document(diffs)
    {
      "performed" => true,
      "status" => "reproduced",
      "provenance" => "live_execution",
      "implementation_commit" => "a" * 40,
      "model_commit" => "b" * 40,
      "trace_sha256" => "c" * 64,
      "diffs" => diffs
    }
  end

  def test_tenant_guard_deletion_is_deny_to_allow_validated_by_independent_oracle
    old_document, new_document = fixture_documents
    old_operation = old_document.fetch("operations").first
    new_operation = new_document.fetch("operations").first
    domains = { "role" => %w[admin member], "tenant_id" => [1, 2], "used" => [0], "actor_id" => [1] }

    # Independent oracle: the old guard requires an admin in tenant 1; the new
    # guard only requires an admin. Deletion therefore turns deny into allow
    # exactly for tenant 2 admins.
    expected = domains.fetch("role").product(domains.fetch("tenant_id")).filter_map do |role, tenant_id|
      old_value = role == "admin" && tenant_id == 1
      new_value = role == "admin"
      next if old_value == new_value

      { "environment" => { "role" => role, "tenant_id" => tenant_id },
        "old" => old_value, "new" => new_value,
        "change" => old_value ? "allow_to_deny" : "deny_to_allow" }
    end
    assert_equal 1, expected.length
    assert_equal({ "role" => "admin", "tenant_id" => 2 }, expected.first.fetch("environment"))
    assert_equal "deny_to_allow", expected.first.fetch("change")

    report = D.operations({ "operations" => [old_operation] }, { "operations" => [new_operation] },
                          domains: domains)
    assert_equal "differences_found", report.fetch("status"), report.inspect
    assert_equal true, report.fetch("complete")
    guard_changes = report.fetch("differences").select do |row|
      %w[deny_to_allow allow_to_deny].include?(row.fetch("change"))
    end
    assert_equal expected.map { |row| row.fetch("environment") },
                 guard_changes.map { |row| row.fetch("environment") }
    witness = guard_changes.first
    assert_equal false, witness.fetch("old")
    assert_equal true, witness.fetch("new")
    assert_equal "deny_to_allow", witness.fetch("change")
    refute(report.fetch("differences").any? do |row|
      row.dig("environment", "tenant_id") == 1 && row["change"] != "unchanged"
    end)
  end

  def test_boundary_change_is_allow_to_deny_at_the_boundary_value
    amounts = [99, 100, 101]
    expected = amounts.filter_map do |amount|
      old_value = amount <= 100
      new_value = amount < 100
      next if old_value == new_value

      { "environment" => { "amount" => amount }, "old" => old_value, "new" => new_value,
        "change" => old_value ? "allow_to_deny" : "deny_to_allow" }
    end
    assert_equal [{ "environment" => { "amount" => 100 }, "old" => true, "new" => false,
                    "change" => "allow_to_deny" }], expected

    expression = D.expressions(old_source: "amount <= 100", new_source: "amount < 100",
                               domains: { "amount" => amounts })
    assert_equal "differences_found", expression.fetch("status")
    assert_equal true, expression.fetch("complete")
    assert_equal expected, expression.fetch("witnesses")

    old_document = { "expressions" => [{ "id" => "within_limit", "source" => "amount <= 100" }],
                     "invariants" => [], "operations" => [] }
    new_document = { "expressions" => [{ "id" => "within_limit", "source" => "amount < 100" }],
                     "invariants" => [], "operations" => [] }
    pr = D.pr_report(old_document, new_document, domains: { "within_limit" => { "amount" => amounts } })
    assert_equal "review_required_model_only", pr.fetch("status")
    assert_equal "inspect_and_replay_before_merge", pr.fetch("merge_recommendation")
    refute pr.fetch("safe_merge_recommended")
  end

  def test_approval_update_columns_change_includes_fields_and_replay_input
    old_operation = { "id" => "approve", "from" => "pending", "to" => "approved", "guard" => "true",
                      "updates" => { "status" => "\"approved\"", "used" => "used + 1" } }
    new_operation = { "id" => "approve", "from" => "pending", "to" => "approved", "guard" => "true",
                      "updates" => { "status" => "\"approved\"", "used" => "used + 1",
                                     "approved_by" => "actor_id" } }
    domains = { "used" => [0, 1], "actor_id" => [4] }

    report = D.operations({ "operations" => [old_operation] }, { "operations" => [new_operation] },
                          domains: domains)
    assert_equal "differences_found", report.fetch("status"), report.inspect
    assert_equal true, report.fetch("complete")
    update_row = report.fetch("differences").find { |row| row["change"] == "state_update_changed" }
    refute_nil update_row, report.fetch("differences").inspect
    assert_equal old_operation.fetch("updates"), update_row.fetch("old_updates")
    assert_equal new_operation.fetch("updates"), update_row.fetch("new_updates")
    fields = update_row.fetch("witness").to_h { |item| [item.fetch("field"), item] }
    assert_equal %w[approved_by status used], fields.keys.sort
    assert_nil fields.fetch("approved_by").fetch("old")
    assert_equal "actor_id", fields.fetch("approved_by").fetch("new")
    assert_equal({ "actor_id" => 4, "used" => 0 }, update_row.fetch("environment"))

    old_document = { "expressions" => [], "invariants" => [], "operations" => [old_operation] }
    new_document = { "expressions" => [], "invariants" => [], "operations" => [new_operation] }

    update = ->(env) { { "status" => "approved", "used" => env.fetch("used") + 1 } }
    confirmed_replay = observe_approval({ "actor_id" => 4, "used" => 0 }, before: update,
                                        after: ->(env) { update.call(env).merge("approved_by" => env.fetch("actor_id")) })
    confirmed = D.pr_report(old_document, new_document, domains: { "approve" => domains },
                            replay: confirmed_replay)
    assert_equal "review_required_replayed_differences", confirmed.fetch("status"), confirmed.inspect
    assert(confirmed.fetch("implementation_confirmed_differences").any? do |item|
      item["operation"] == "approve" && item["change"] == "state_update_changed" && item["replay_verified"]
    end)
    assert_empty confirmed.fetch("model_only_differences")

    fake_replay = replay_document([{
      "action" => "approve", "change" => "state_update_changed",
      "environment" => { "actor_id" => 4, "used" => 1 },
      "expected" => old_operation.fetch("updates"), "actual" => new_operation.fetch("updates")
    }])
    rejected = D.pr_report(old_document, new_document, domains: { "approve" => domains },
                           replay: fake_replay)
    assert_equal "review_required_model_only", rejected.fetch("status"), rejected.inspect
    assert_empty rejected.fetch("implementation_confirmed_differences")
    assert rejected.fetch("model_only_differences").any?
    assert_equal "inspect_and_replay_before_merge", rejected.fetch("merge_recommendation")
  end

  def test_tenant_guard_replay_separates_confirmed_and_same_operation_fake_input
    old_document, new_document = fixture_documents
    old_document = { "expressions" => [], "invariants" => [], "operations" => old_document.fetch("operations") }
    new_document = { "expressions" => [], "invariants" => [], "operations" => new_document.fetch("operations") }
    domains = { "approve" => { "role" => %w[admin member], "tenant_id" => [1, 2],
                               "used" => [0], "actor_id" => [1] } }

    valid = replay_document([{
      "action" => "approve", "change" => "deny_to_allow",
      "environment" => { "role" => "admin", "tenant_id" => 2 },
      "expected" => false, "actual" => true
    }])
    claim = JSON.parse(JSON.generate(valid))
    claim["verified"] = true
    claim["diffs"].first["verified"] = true
    untrusted = D.pr_report(old_document, new_document, domains: domains, replay: claim)
    assert_empty untrusted.fetch("implementation_confirmed_differences")
    refute untrusted.dig("implementation_replay", "verified")
    refute untrusted.dig("implementation_replay", "diffs", 0, "verified")
    assert_includes untrusted.dig("implementation_replay", "problems"), "missing live execution evidence"

    live = observe_approval({ "role" => "admin", "tenant_id" => 2 },
                            before: ->(env) { env.fetch("role") == "admin" && env.fetch("tenant_id") == 1 },
                            after: ->(env) { env.fetch("role") == "admin" })
    confirmed = D.pr_report(old_document, new_document, domains: domains, replay: live)
    assert_equal "review_required_replayed_differences", confirmed.fetch("status"), confirmed.inspect
    assert_equal "human_review_required", confirmed.fetch("merge_recommendation")
    assert(confirmed.fetch("implementation_confirmed_differences").any? do |item|
      item["operation"] == "approve" && item["change"] == "deny_to_allow" &&
        item.dig("witness", "environment") == { "role" => "admin", "tenant_id" => 2 }
    end)

    fake = replay_document([{
      "action" => "approve", "change" => "deny_to_allow",
      "environment" => { "role" => "admin", "tenant_id" => 1 },
      "expected" => false, "actual" => true
    }])
    rejected = D.pr_report(old_document, new_document, domains: domains, replay: fake)
    assert_equal "review_required_model_only", rejected.fetch("status"), rejected.inspect
    assert_empty rejected.fetch("implementation_confirmed_differences")
    refute_empty rejected.fetch("model_only_differences")
  end

  def test_assumption_and_dependency_changes_block_a_safe_merge_recommendation
    old_document = { "expressions" => [{ "id" => "e1", "source" => "x > 0" }],
                     "invariants" => [], "operations" => [] }
    new_document = { "expressions" => [{ "id" => "e1", "source" => "x >= 1" }],
                     "invariants" => [], "operations" => [] }
    domains = { "e1" => { "x" => [-1, 0, 1, 2] } }
    verified = [{ "id" => "neutral_dependency", "path" => "neutral/dependency.json", "verified" => true }]

    baseline = D.pr_report(old_document, new_document, domains: domains, dependencies: verified,
                           assumptions: { "old" => ["x is an integer"], "new" => ["x is an integer"] })
    assert_equal "no_semantic_change_observed", baseline.fetch("status")
    assert_equal "no_semantic_blocker_observed", baseline.fetch("merge_recommendation")
    assert_equal true, baseline.fetch("safe_merge_recommended")
    assert_equal true, baseline.fetch("no_change_proven")
    assert_equal false, baseline.dig("checks", "assumption_changes")

    assumption_changed = D.pr_report(
      old_document, new_document, domains: domains, dependencies: verified,
      assumptions: { "old" => ["x is an integer"], "new" => ["x may be negative"] }
    )
    assert_equal "review_required_assumption_changes", assumption_changed.fetch("status"),
                 assumption_changed.inspect
    assert_equal "human_review_required", assumption_changed.fetch("merge_recommendation")
    assert_equal false, assumption_changed.fetch("safe_merge_recommended")
    assert_equal false, assumption_changed.fetch("no_change_proven")
    assert_equal true, assumption_changed.dig("checks", "assumption_changes")
    assert_equal true, assumption_changed.dig("assumption_impact", "review_required")
    assert_equal ["x may be negative"], assumption_changed.dig("assumption_changes", "added")
    assert_equal ["x is an integer"], assumption_changed.dig("assumption_changes", "removed")

    unverified_dependency = D.pr_report(
      old_document, new_document, domains: domains,
      dependencies: [{ "id" => "neutral_dependency", "path" => "neutral/dependency.json",
                       "verified" => false }],
      assumptions: { "old" => ["x is an integer"], "new" => ["x is an integer"] }
    )
    assert_equal "review_required_unverified_dependencies", unverified_dependency.fetch("status")
    assert_equal "human_review_required", unverified_dependency.fetch("merge_recommendation")
    assert_equal false, unverified_dependency.fetch("safe_merge_recommended")
    assert_equal false, unverified_dependency.fetch("no_change_proven")

    Dir.mktmpdir("rf40-w2-cli-") do |directory|
      old_path = File.join(directory, "old.json")
      new_path = File.join(directory, "new.json")
      old_assumptions_path = File.join(directory, "old_assumptions.json")
      new_assumptions_path = File.join(directory, "new_assumptions.json")
      markdown_path = File.join(directory, "report.md")
      write_json(old_path, old_document)
      write_json(new_path, new_document)
      write_json(old_assumptions_path, ["x is an integer"])
      write_json(new_assumptions_path, ["x may be negative"])

      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "tools/semantic_diff.rb",
        "--old-document", old_path, "--new-document", new_path,
        "--domains", JSON.generate(domains),
        "--old-assumptions", old_assumptions_path,
        "--new-assumptions", new_assumptions_path,
        "--pr-report", "--markdown", markdown_path,
        chdir: ROOT
      )
      assert_equal 3, status.exitstatus, stderr
      cli_report = JSON.parse(stdout)
      assert_equal "review_required_assumption_changes", cli_report.fetch("status")
      assert_equal false, cli_report.fetch("safe_merge_recommended")
      markdown = File.read(markdown_path, encoding: "utf-8")
      assert_includes markdown, "Assumption changes"
      assert_includes markdown, "x may be negative"
    end
  end

  def test_difference_absence_incomparability_and_incompleteness_are_distinct
    old_document, new_document = fixture_documents

    changed = D.checkouts(
      base_checkout: File.join(FIXTURE_ROOT, "base"),
      head_checkout: File.join(FIXTURE_ROOT, "head"),
      contract_path: "contract.json", domains: fixture_domains
    )
    assert_equal "differences_found", changed.fetch("status"), changed.inspect
    assert_equal true, changed.fetch("complete")
    assert_equal "differences_found", changed.dig("layer_status", "expressions")
    assert_equal "no_observed_difference", changed.dig("layer_status", "invariants")
    assert_equal "differences_found", changed.dig("layer_status", "operations")
    assert_equal "compared", changed.dig("checkout_comparison", "status")
    assert_equal true, changed.dig("checkout_comparison", "separate_checkouts")
    refute_equal changed.dig("checkout_comparison", "base", "contract_sha256"),
                 changed.dig("checkout_comparison", "head", "contract_sha256")
    boundary = changed.fetch("expressions").first.fetch("witnesses").first
    assert_equal({ "amount" => 100 }, boundary.fetch("environment"))
    assert_equal "allow_to_deny", boundary.fetch("change")
    operation_rows = changed.dig("operations", "differences")
    guard_row = operation_rows.find { |row| row["change"] == "deny_to_allow" }
    refute_nil guard_row
    assert_equal({ "role" => "admin", "tenant_id" => 2 }, guard_row.fetch("environment"))
    update_row = operation_rows.find { |row| row["change"] == "state_update_changed" }
    refute_nil update_row
    assert_equal %w[approved_by status used],
                 update_row.fetch("witness").map { |item| item.fetch("field") }.sort

    missing = D.operations(
      { "operations" => old_document.fetch("operations") },
      { "operations" => new_document.fetch("operations") },
      domains: { "role" => %w[admin member], "used" => [0], "actor_id" => [1] }
    )
    assert_equal "incomparable", missing.fetch("status"), missing.inspect
    assert_equal false, missing.fetch("complete")
    assert missing.fetch("differences").any? { |row| row["change"] == "incomparable" }

    missing_documents = D.documents(old_document, new_document,
                                    domains: { "within_limit" => { "amount" => [99, 100] } })
    assert_equal "incomparable", missing_documents.fetch("status"), missing_documents.inspect
    assert_equal false, missing_documents.fetch("complete")
    blocked_pr = D.pr_report(old_document, new_document,
                             domains: { "within_limit" => { "amount" => [99, 100] } })
    assert_equal "blocked_incomparable", blocked_pr.fetch("status")
    assert_equal "blocked", blocked_pr.fetch("merge_recommendation")
    refute blocked_pr.fetch("safe_merge_recommended")
    refute blocked_pr.fetch("no_change_proven")

    empty_guard = D.operations(
      { "operations" => old_document.fetch("operations") },
      { "operations" => new_document.fetch("operations") },
      domains: { "role" => %w[admin member], "tenant_id" => [], "used" => [0], "actor_id" => [1] }
    )
    assert_equal "incomplete", empty_guard.fetch("status"), empty_guard.inspect
    assert_equal false, empty_guard.fetch("complete")
    refute_equal "no_observed_difference", empty_guard.fetch("status")
    empty_pr = D.pr_report(old_document, new_document,
                           domains: { "within_limit" => { "amount" => [99, 100] },
                                      "not_self_approved" => { "actor_id" => [1], "owner_id" => [2] },
                                      "approve" => { "role" => %w[admin], "tenant_id" => [],
                                                     "used" => [0], "actor_id" => [1] } })
    assert_equal "blocked_incomplete", empty_pr.fetch("status")
    assert_equal "blocked", empty_pr.fetch("merge_recommendation")
    refute empty_pr.fetch("safe_merge_recommended")
  end
end
