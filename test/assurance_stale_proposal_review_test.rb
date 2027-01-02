# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/assurance_proposal_review"

class AssuranceStaleProposalReviewTest < Minitest::Test
  P = RailsFormal::AssuranceProposalReview

  def test_three_partition_sets_are_exact_and_disjoint
    parts = P.stale_plan_numbers
    assert_equal [3, 5, 7, 10, 13, 17, 22, 26, 27, 28, 29, 30, 32], parts.fetch("stale_foundation")
    assert_equal [37, 39, 40, 41, 43, 44, 46], parts.fetch("stale_application")
    assert_equal [48, 52, 53, 59, 61, 65, 84], parts.fetch("stale_review")
    flattened = parts.values.flatten
    assert_equal flattened.size, flattened.uniq.size
    assert_equal 27, flattened.size
    assert_equal 58, P::R::PARTIAL_58.size
    assert_equal (P::R::PARTIAL_58 | [95]).sort, P::PARTIAL_58_WITH_95.sort
  end

  def test_compact_plan_checks_freshness_dependencies_and_real_test_paths
    issue = 48
    request = { "body_id" => "U1", "normalized_sha256" => "a" * 64, "depends_on" => [3], "mandatory" => true }
    row = { number: issue, revision: "r1", body_sha256: "b" * 64, contract_requests: { "48.U1" => request } }
    criterion = { "body_id" => "U1", "normalized_sha256" => "a" * 64, "checks" => ["check"],
                  "expected_proposition" => "Pending obligation", "negative_control" => "Reject mismatch",
                  "remaining_work" => "Run the independent check" }
    plan = { "kind" => "contract_proposals", "repository_id" => "repo", "close_allowed" => false,
             "commands" => { "check" => "ruby test/assurance_sync_test.rb --seed 84" },
             "issues" => { "48" => { "revision" => "r1", "body_sha256" => "b" * 64,
                                     "criteria" => { "48.U1" => criterion } } } }
    history = { issue => { revision: "r1", body_sha256: "b" * 64, contract_requests: { "48.U1" => request } } }

    count, drift = P.validate_compact_plan!("stale_review", plan, [issue], { issue => row }, history, "repo")
    assert_equal 1, count
    assert_empty drift

    bad_path = Marshal.load(Marshal.dump(plan))
    bad_path["commands"]["check"] = "ruby test/missing_test.rb --seed 84"
    assert_includes P.validate_compact_plan!("stale_review", bad_path, [issue], { issue => row }, history, "repo").last.fetch(issue), "48.U1:checks"

    extra_issue = Marshal.load(Marshal.dump(plan))
    extra_issue["issues"]["49"] = extra_issue["issues"].delete("48")
    assert_includes P.validate_compact_plan!("stale_review", extra_issue, [issue], { issue => row }, history, "repo").last.fetch(49), "issue_membership"

    bad_dependency = Marshal.load(Marshal.dump(history))
    bad_dependency.fetch(issue).fetch(:contract_requests).fetch("48.U1")["depends_on"] = [999]
    assert_includes P.validate_compact_plan!("stale_review", plan, [issue], { issue => row }, bad_dependency, "repo").last.fetch(issue), "48.U1"

    empty = Marshal.load(Marshal.dump(plan))
    empty["issues"]["48"]["criteria"]["48.U1"]["expected_proposition"] = "  "
    assert_includes P.validate_compact_plan!("stale_review", empty, [issue], { issue => row }, history, "repo").last.fetch(issue), "48.U1:expected_proposition"
  end

  def test_check_commands_require_seed_and_reject_unused_or_unknown_entries
    request = { "body_id" => "U1", "normalized_sha256" => "a" * 64 }
    row = { number: 48, revision: "r1", body_sha256: "b" * 64, contract_requests: { "48.U1" => request } }
    history = { 48 => { revision: "r1", body_sha256: "b" * 64, contract_requests: { "48.U1" => request } } }
    criterion = { "body_id" => "U1", "normalized_sha256" => "a" * 64,
                  "checks" => ["check"], "expected_proposition" => "p", "negative_control" => "n",
                  "remaining_work" => "w" }
    plan = { "kind" => "contract_proposals", "repository_id" => "repo", "close_allowed" => false,
             "commands" => { "check" => "ruby test/assurance_sync_test.rb --seed 84" },
             "issues" => { "48" => { "revision" => "r1", "body_sha256" => "b" * 64,
                                     "criteria" => { "48.U1" => criterion } } } }
    assert_empty P.validate_compact_plan!("stale_review", plan, [48], { 48 => row }, history, "repo").last

    ["ruby test/assurance_sync_test.rb", "ruby test/assurance_sync_test.rb --seed 0",
     "ruby test/assurance_sync_test.rb --seed nope", "ruby test/assurance_sync_test.rb --seed 84 --verbose"].each do |command|
      bad = Marshal.load(Marshal.dump(plan))
      bad["commands"]["check"] = command
      assert_raises(ArgumentError) do
        P.validate_compact_plan!("stale_review", bad, [48], { 48 => row }, history, "repo")
      end
    end
    unused = Marshal.load(Marshal.dump(plan))
    unused["commands"]["other"] = "ruby test/assurance_sync_test.rb --seed 85"
    assert_includes P.validate_compact_plan!("stale_review", unused, [48], { 48 => row }, history, "repo").last.fetch(:commands), "unused_command"
    unknown = Marshal.load(Marshal.dump(plan))
    unknown["approved"] = true
    assert_raises(ArgumentError) do
      P.validate_compact_plan!("stale_review", unknown, [48], { 48 => row }, history, "repo")
    end
  end

  def test_approval_and_claim_fields_are_rejected
    request = { "body_id" => "U1", "normalized_sha256" => "a" * 64 }
    row = { number: 48, revision: "r1", body_sha256: "b" * 64, contract_requests: { "48.U1" => request } }
    history = { 48 => { revision: "r1", body_sha256: "b" * 64, contract_requests: { "48.U1" => request } } }
    criterion = { "body_id" => "U1", "normalized_sha256" => "a" * 64,
                  "checks" => ["check"], "expected_proposition" => "p", "negative_control" => "n",
                  "remaining_work" => "w", "approval" => { "status" => "approved" } }
    plan = { "kind" => "contract_proposals", "repository_id" => "repo", "close_allowed" => false,
             "commands" => { "check" => "ruby test/assurance_sync_test.rb --seed 84" },
             "issues" => { "48" => { "revision" => "r1", "body_sha256" => "b" * 64,
                                     "criteria" => { "48.U1" => criterion } } } }

    drift = P.validate_compact_plan!("stale_review", plan, [48], { 48 => row }, history, "repo").last
    assert_includes drift.fetch(48), "48.U1:approval"
  end

  def test_partial_review_restores_migration_bindings_and_reports_all_plan_totals
    snapshot = P::R::S.catalog_file(File.join(P::R::ROOT, "github_issue_state.json"))
    review = P.bindings(snapshot, now: Time.iso8601(snapshot.fetch("captured_at")),
                        numbers: P::PARTIAL_58_WITH_95)
    assert_equal P::PARTIAL_58_WITH_95.sort, review.fetch(:issues).map { |row| row.fetch(:number) }.sort
    original = P.baseline(numbers: P::PARTIAL_58_WITH_95)
    plans = P.plans
    result = P.compare_partial_58(review, plans, original)
    assert_equal 340, result.fetch(:conditions_58)
    assert_equal 20, result.fetch(:conditions_extra_95)
    assert_equal 360, result.fetch(:conditions)
    assert_equal 116, result.fetch(:compact_plan_conditions)
    assert_empty result.fetch(:drift)
  end

  def test_plans_are_a_hash_and_check_commands_are_exact_anchored_test_commands
    assert_kind_of Hash, P.plans
    issue = 48
    request = { "body_id" => "U1", "normalized_sha256" => "a" * 64 }
    row = { number: issue, revision: "r1", body_sha256: "b" * 64, contract_requests: { "48.U1" => request } }
    history = { issue => { revision: "r1", body_sha256: "b" * 64, contract_requests: { "48.U1" => request } } }
    criterion = { "body_id" => "U1", "normalized_sha256" => "a" * 64,
                  "checks" => ["check"], "expected_proposition" => "p", "negative_control" => "n",
                  "remaining_work" => "w" }
    plan = { "kind" => "contract_proposals", "repository_id" => "repo", "close_allowed" => false,
             "commands" => { "check" => "ruby test/assurance_sync_test.rb --seed 84" },
             "issues" => { "48" => { "revision" => "r1", "body_sha256" => "b" * 64,
                                     "criteria" => { "48.U1" => criterion } } } }
    assert_empty P.validate_compact_plan!("stale_review", plan, [issue], { issue => row }, history, "repo").last

    ["ruby test/assurance_sync_test.rb", "ruby test/assurance_sync_test.rb --seed 0",
     "ruby test/assurance_sync_test.rb --seed 84; whoami", "ruby test/../test/assurance_sync_test.rb --seed 84",
     "ruby test/assurance_sync_test.rb --seed 84 extra", "ruby test/assurance_sync_test.rb --seed 84\n"].each do |command|
      bad = Marshal.load(Marshal.dump(plan))
      bad["commands"]["check"] = command
      assert_raises(ArgumentError) do
        P.validate_compact_plan!("stale_review", bad, [issue], { issue => row }, history, "repo")
      end
    end
  end
end
