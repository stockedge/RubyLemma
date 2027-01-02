# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "time"
require "tmpdir"
require_relative "../lib/rails_formal/assurance_migration_candidate_validation"

class AssuranceMigrationCandidateValidationTest < Minitest::Test
  V = RailsFormal::AssuranceMigrationCandidateValidation
  D = V::D
  R = V::R
  S = V::S
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "tools/assurance_migration_candidate_validate.rb")

  def setup
    @snapshot = S.catalog_file(File.join(R::ROOT, "github_issue_state.json"))
    @now = Time.now.utc
    @snapshot["captured_at"] = @now.iso8601
    review = JSON.parse(JSON.generate(R.build(@snapshot, :migration, now: @now)))
    @draft = D.build(@snapshot, review, now: @now)
  end

  def test_recomputes_unapproved_candidate_and_reports_authoritative_sync_blockers
    before = R.ledger_digests
    report = V.validate!(@draft, @snapshot, now: @now)

    assert_equal "offline_migration_candidate_validation", report.fetch("kind")
    assert_includes %w[blockers_remain revalidated_unapproved], report.fetch("status")
    assert_equal true, report.fetch("draft_recomputed")
    assert_equal true, report.fetch("history_verified")
    assert_equal "ancestor_of_current_head_with_equal_active_ledger_and_fresh_recomputation",
                 report.fetch("source_checkout_binding")
    assert_equal false, report.fetch("close_allowed")
    assert_equal false, report.fetch("approval")
    assert_equal false, report.fetch("ledger_write")
    assert_kind_of Integer, report.dig("before", "blocker_count")
    assert_kind_of Integer, report.dig("after", "blocker_count")
    assert_equal report.dig("before", "blockers").length, report.dig("before", "blocker_count")
    assert_equal report.dig("after", "blockers").length, report.dig("after", "blocker_count")
    assert_equal before, R.ledger_digests
  end

  def test_rejects_snapshot_and_candidate_drift
    changed_snapshot = JSON.parse(JSON.generate(@snapshot))
    changed_snapshot.fetch("issues").first["title"] += " changed"
    assert_raises(ArgumentError) { V.validate!(@draft, changed_snapshot, now: @now) }

    changed_draft = JSON.parse(JSON.generate(@draft))
    changed_draft.fetch("candidate").fetch("issues").fetch("issues").first["title"] += " changed"
    error = assert_raises(ArgumentError) { V.validate!(changed_draft, @snapshot, now: @now) }
    assert_match(/fresh recomputation/, error.message)
  end

  def test_rejects_bad_checkout_tampered_history_and_changed_diagnostics
    changed_draft = JSON.parse(JSON.generate(@draft))
    changed_draft["checkout_head"] = "0" * 40
    assert_raises(ArgumentError) { V.validate!(changed_draft, @snapshot, now: @now) }

    changed_draft = JSON.parse(JSON.generate(@draft))
    changed_draft.fetch("previous").fetch("issues.json").fetch("issues").first["title"] += " changed"
    assert_raises(ArgumentError) { V.validate!(changed_draft, @snapshot, now: @now) }

    changed_draft = JSON.parse(JSON.generate(@draft))
    changed_draft.fetch("preserved_history").fetch("document_sha256")["issues.json"] = "0" * 64
    assert_raises(ArgumentError) { V.validate!(changed_draft, @snapshot, now: @now) }

    changed_draft = JSON.parse(JSON.generate(@draft))
    changed_draft.fetch("closed_issue_reconciliation_diagnostics").clear
    error = assert_raises(ArgumentError) { V.validate!(changed_draft, @snapshot, now: @now) }
    assert_match(/diagnostics differ/, error.message)
  end

  def test_cli_reports_blocked_candidate_without_writing_or_approving
    Dir.mktmpdir("migration-candidate") do |dir|
      draft_path = File.join(dir, "draft.json")
      snapshot_path = File.join(dir, "snapshot.json")
      File.binwrite(draft_path, JSON.generate(@draft))
      File.binwrite(snapshot_path, JSON.generate(@snapshot))
      out, err, status = Open3.capture3(RbConfig.ruby, CLI, draft_path, snapshot_path, chdir: ROOT)
      report = JSON.parse(out)
      expected_exit = report.dig("after", "blocker_count").zero? ? 0 : 1
      assert_equal expected_exit, status.exitstatus, err
      assert_equal false, report.fetch("close_allowed")
      assert_equal false, report.fetch("approval")
      assert_equal false, report.fetch("ledger_write")
      assert_equal "offline_migration_candidate_validation", report.fetch("kind")
    end
  end
end
