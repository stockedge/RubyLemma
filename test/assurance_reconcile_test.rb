# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require "time"
require_relative "../lib/rails_formal/assurance_reconcile"
require_relative "support/assurance_snapshot"

# Offline regressions for direct-close reconciliation. Every fixture is derived
# from the checked-in snapshot or an in-memory copy; no test performs network I/O
# and no test changes GitHub state. The writer is always a local fake.
class AssuranceReconcileTest < Minitest::Test
  include AssuranceSnapshot

  ROOT = File.expand_path("..", __dir__)
  R = RailsFormal::AssuranceReconcile
  MAX_AGE = 168

  def snapshot
    @snapshot ||= RailsFormal::AssuranceSync.catalog_file(
      File.join(ROOT, "rails_formal/assurance/github_issue_state.json")
    )
  end

  def catalog
    @catalog ||= RailsFormal::AssuranceSync.catalog_file(
      File.join(ROOT, "rails_formal/assurance/issues.json")
    )
  end

  def resolution
    @resolution ||= RailsFormal::AssuranceSync.catalog_file(
      File.join(ROOT, "rails_formal/assurance/resolution.json")
    )
  end

  def contracts
    @contracts ||= RailsFormal::AssuranceSync.catalog_file(
      File.join(ROOT, "rails_formal/assurance/criterion_contracts.json")
    )
  end

  def audit
    @audit ||= RailsFormal::AssuranceSync.catalog_file(
      File.join(ROOT, "rails_formal/assurance/audit_findings.json")
    )
  end

  def now
    Time.iso8601(snapshot.fetch("captured_at")) + 3600
  end

  def plan(snapshot: self.snapshot, catalog: self.catalog, resolution: self.resolution,
           contracts: self.contracts, audit: self.audit, events: [], approvals: {}, at: now)
    R.plan(
      snapshot: snapshot, catalog: catalog, resolution: resolution,
      contracts: contracts, audit: audit, events: events, approvals: approvals,
      now: at, max_age_hours: MAX_AGE
    )
  end

  def test_uncatalogued_closure_is_reported_without_a_write_action
    reduced = R.deep_dup(catalog)
    number = snapshot.fetch("issues").find { |item| item["state"] == "CLOSED" }.fetch("number")
    reduced.fetch("issues").reject! { |issue| issue["number"] == number }
    result = plan(catalog: reduced)
    assert_includes result.fetch("untracked_closed"), number
    assert result.fetch("warnings").any? { |message| message.include?("closed issue ##{number} is absent") }
    refute result.fetch("actions").any? { |action| action["number"] == number }
  end

  def record(snapshot, number)
    snapshot.fetch("issues").find { |item| item.fetch("number") == number }
  end

  def close_issue!(snapshot, number)
    item = record(snapshot, number)
    item["state"] = "CLOSED"
    item["closed_at"] = "2026-12-11T09:00:00Z"
    item
  end

  def approval(number, revision: nil, expires_at: nil)
    {
      "approved_by" => "fixture reviewer",
      "approval" => "reopen approved for fixture",
      "reason" => "fixture direct-close reconciliation",
      "issue_revision" => revision || record(snapshot, number).fetch("revision"),
      "expires_at" => expires_at
    }
  end

  def journal_entries(path)
    File.readlines(path, encoding: "utf-8").map { |line| JSON.parse(line) }
  end

  def live_issue(source, number)
    record(source, number).merge("repository_id" => source.fetch("repository_id"))
  end

  def test_historical_snapshot_flags_unmet_dependencies_without_authorizing_writes
    capture = historical_snapshot(File.join(__dir__, "fixtures/assurance/github-issues-81785e5e.json"), catalog)
    assert_equal %w[CLOSED OPEN], [17, 47].map { |n| record(capture, n).fetch("state") }
    result = plan(snapshot: capture, at: Time.iso8601(capture.fetch("captured_at")) + 3600)
    assert_equal [6, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 31, 34, 35, 49],
                 result.fetch("actions").map { |item| item["number"] }.sort
    dependent = result.fetch("actions").find { |item| item["number"] == 21 }
    assert_includes dependent.fetch("reasons"), "blocking dependency #7 is not closed with current verified evidence"
    assert_empty result.fetch("conflicts")
    assert_equal 0, result.dig("summary", "close_actions")
    assert_equal 0, result.dig("summary", "executable_reopens")
  end

  def test_updated_capture_reconciles_47_instead_of_17_without_authorizing_writes
    assert_equal %w[OPEN CLOSED], [17, 47].map { |n| record(snapshot, n).fetch("state") }
    result = plan
    actions = result.fetch("actions")
    assert_equal [6, 8, 9, 11, 12, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 31, 34, 35, 47, 49],
                 actions.map { |item| item.fetch("number") }.sort
    review = actions.find { |item| item.fetch("number") == 47 }
    assert_equal "reopen", review.fetch("action")
    assert_includes review.fetch("reasons"), "incomplete criteria: 47.C1, 47.C2, 47.C3, 47.C4"
    assert actions.none? { |item| item.fetch("executable") }
    assert_empty result.fetch("conflicts")
    assert_equal 0, result.dig("summary", "close_actions")
    assert_equal 0, result.dig("summary", "executable_reopens")
  end

  def test_direct_close_of_a_partial_issue_requires_explicit_approval
    bad = Marshal.load(Marshal.dump(snapshot))
    close_issue!(bad, 7)
    result = plan(snapshot: bad)
    action = result.fetch("actions").find { |item| item["number"] == 7 }
    refute_nil action
    assert_equal "reopen", action["action"]
    refute action["approved"]
    refute action["executable"]
    assert action.fetch("reasons").any? { |reason| reason.include?("ledger status") },
           action.fetch("reasons").inspect
    assert_equal 21, result.dig("summary", "unapproved_reopens")
    assert_equal 0, result.dig("summary", "close_actions")
  end

  def test_approved_reopen_is_applied_once_and_journaled
    bad = Marshal.load(Marshal.dump(snapshot))
    close_issue!(bad, 7)
    result = plan(snapshot: bad, approvals: { 7 => approval(7) })
    action = result.fetch("actions").find { |item| item["number"] == 7 }
    assert action["executable"]

    calls = []
    reader = ->(number) { live_issue(bad, number) }
    writer = lambda do |item|
      calls << item.fetch("number")
      { "ok" => true, "issue" => reader.call(item.fetch("number")).merge("state" => "open") }
    end
    Dir.mktmpdir("assurance-reconcile") do |dir|
      journal = File.join(dir, "journal.jsonl")
      applied = R.apply(result, reader: reader, writer: writer, journal_path: journal, approved_numbers: [7], now: now)
      assert_equal 1, applied.fetch("applied")
      assert_equal [7], calls
      entries = journal_entries(journal)
      assert_equal 1, entries.length
      assert_equal "applied", entries.first.fetch("result")
      assert_equal "rails_formal_reconciliation_journal_entry", entries.first.fetch("kind")

      replayed = R.apply(result, reader: reader, writer: writer, journal_path: journal, approved_numbers: [7], now: now)
      assert_equal 0, replayed.fetch("applied")
      assert_equal result.fetch("actions").length, replayed.fetch("skipped")
      assert_equal [7], calls
    end
  end

  def test_apply_rechecks_live_identity_state_revision_body_and_approval
    bad = Marshal.load(Marshal.dump(snapshot))
    close_issue!(bad, 7)
    result = plan(snapshot: bad, approvals: { 7 => approval(7, expires_at: (now + 60).iso8601) })
    live = live_issue(bad, 7)
    calls = []
    writer = ->(action) { calls << action }
    changes = [
      { "repository_id" => "other" }, { "number" => 8 }, { "node_id" => "other" },
      { "state" => "open" }, { "body" => "edited" }, { "pull_request" => {} },
      { "updated_at" => (now + 1).iso8601 }
    ]
    Dir.mktmpdir do |dir|
      changes.each_with_index do |change, index|
        output = R.apply(result, reader: ->(_) { live.merge(change) }, writer: writer,
                         journal_path: File.join(dir, "#{index}.jsonl"), approved_numbers: [7], now: now)
        assert_equal 1, output.fetch("failed"), change.inspect
      end
      expired = R.apply(result, reader: ->(_) { live }, writer: writer, journal_path: File.join(dir, "expired"),
                        approved_numbers: [7], now: now + 60)
      assert_equal 1, expired.fetch("failed")
      result["actions"].find { |a| a["number"] == 7 }["reasons"] << "added after approval"
      changed = R.apply(result, reader: ->(_) { live }, writer: writer, journal_path: File.join(dir, "changed"),
                        approved_numbers: [7], now: now)
      assert_equal 1, changed.fetch("failed")
      assert_raises(R::InvalidReconciliation) do
        R.apply(result.merge("conflicts" => ["event conflict"]), reader: ->(_) { live }, writer: writer,
                journal_path: File.join(dir, "conflict"), approved_numbers: [7], now: now)
      end
    end
    assert_empty calls
  end

  def test_empty_wrong_or_failed_api_responses_never_record_success_or_leak_payloads
    bad = Marshal.load(Marshal.dump(snapshot))
    close_issue!(bad, 7)
    result = plan(snapshot: bad, approvals: { 7 => approval(7) })
    live = live_issue(bad, 7)
    opened = live.merge("state" => "open")
    responses = [{}, true, { "ok" => true }, { "ok" => true, "issue" => live },
                 { "ok" => false, "issue" => opened }, { "ok" => true, "issue" => opened.merge("number" => 8) },
                 { "ok" => nil, "stderr" => "private fixture" }, RuntimeError.new("private fixture")]
    Dir.mktmpdir do |dir|
      responses.each_with_index do |response, index|
        path = File.join(dir, "#{index}.jsonl")
        writer = ->(_) { raise response if response.is_a?(Exception); response }
        output = R.apply(result, reader: ->(_) { live }, writer: writer, journal_path: path,
                         approved_numbers: [7], now: now)
        assert_equal 0, output.fetch("applied")
        assert_equal 1, output.fetch("failed")
        assert_equal "failed", journal_entries(path).first.fetch("result")
        refute_includes File.read(path), "private fixture"
      end
    end
  end

  def test_concurrent_apply_uses_one_journal_decision
    bad = Marshal.load(Marshal.dump(snapshot))
    close_issue!(bad, 7)
    result = plan(snapshot: bad, approvals: { 7 => approval(7) })
    live = live_issue(bad, 7)
    calls = Queue.new
    writer = lambda do |action|
      calls << action.fetch("number")
      sleep 0.05
      { "ok" => true, "issue" => live.merge("state" => "OPEN") }
    end
    Dir.mktmpdir do |dir|
      path = File.join(dir, "journal.jsonl")
      results = 2.times.map do
        Thread.new { R.apply(result, reader: ->(_) { live }, writer: writer, journal_path: path,
                             approved_numbers: [7], now: now) }
      end.map(&:value)
      assert_equal 1, results.sum { |item| item["applied"] }
      assert_equal 1, calls.size
      assert_equal 1, journal_entries(path).size
    end
  end

  def test_apply_without_approval_never_calls_the_writer
    bad = Marshal.load(Marshal.dump(snapshot))
    close_issue!(bad, 7)
    result = plan(snapshot: bad)
    calls = 0
    writer = lambda do |_item|
      calls += 1
      { "ok" => true }
    end
    Dir.mktmpdir("assurance-reconcile") do |dir|
      applied = R.apply(
        result, writer: writer, journal_path: File.join(dir, "journal.jsonl"),
        approved_numbers: [], now: now
      )
      assert_equal 0, applied.fetch("applied")
      assert_equal 0, calls
      assert_equal result.fetch("actions").length, applied.fetch("skipped")
    end
  end

  def test_approval_bound_to_an_old_revision_is_rejected
    bad = Marshal.load(Marshal.dump(snapshot))
    close_issue!(bad, 7)
    stale = approval(7, revision: "old-revision@2026-12-11T00:00:00Z")
    error = assert_raises(R::InvalidReconciliation) do
      plan(snapshot: bad, approvals: { 7 => stale })
    end
    assert_match(/different issue revision/, error.message)
  end

  def test_expired_approval_is_rejected
    bad = Marshal.load(Marshal.dump(snapshot))
    close_issue!(bad, 7)
    expired = approval(7, expires_at: (now - 3600).iso8601)
    error = assert_raises(R::InvalidReconciliation) do
      plan(snapshot: bad, approvals: { 7 => expired })
    end
    assert_match(/expired/, error.message)
  end

  def test_supported_closes_and_human_reopens_are_not_rewritten
    supported = plan
    refute supported.fetch("actions").any? { |item| item["number"] == 2 }

    human_reopen = Marshal.load(Marshal.dump(snapshot))
    record(human_reopen, 2)["state"] = "OPEN"
    result = plan(snapshot: human_reopen)
    refute result.fetch("actions").any? { |item| item["number"] == 2 }
    assert result.fetch("warnings").any? { |warning| warning.include?("human reopen is preserved") },
           result.fetch("warnings").inspect
  end

  def test_duplicate_and_stale_events_are_detected
    events = [
      { "id" => "evt-1", "event" => "closed", "issue" => 7, "issue_revision" => "r1",
        "at" => "2026-12-11T08:00:00Z" },
      { "id" => "evt-2", "event" => "closed", "issue" => 7, "issue_revision" => "r1",
        "at" => "2026-12-11T08:01:00Z" }
    ]
    result = plan(events: events)
    assert result.fetch("conflicts").any? { |item| item.include?("two closed events") },
           result.fetch("conflicts").inspect
    assert result.fetch("conflicts").any? { |item| item.include?("stale or out of order") },
           result.fetch("conflicts").inspect
  end

  def test_reused_event_id_with_a_different_payload_is_a_conflict
    events = [
      { "id" => "evt-1", "event" => "closed", "issue" => 2, "issue_revision" => "r1",
        "at" => "2026-12-11T08:00:00Z" },
      { "id" => "evt-1", "event" => "reopened", "issue" => 2, "issue_revision" => "r2",
        "at" => "2026-12-11T08:01:00Z" }
    ]
    result = plan(events: events)
    assert result.fetch("conflicts").any? { |item| item.include?("reused with a different payload") },
           result.fetch("conflicts").inspect
  end

  def test_loop_guard_stops_repeated_reopen_attempts
    bad = Marshal.load(Marshal.dump(snapshot))
    close_issue!(bad, 7)
    result = plan(snapshot: bad, approvals: { 7 => approval(7) })
    calls = 0
    writer = lambda do |_item|
      calls += 1
      { "ok" => true }
    end
    Dir.mktmpdir("assurance-reconcile") do |dir|
      journal = File.join(dir, "journal.jsonl")
      3.times do |index|
        File.open(journal, "a") do |file|
          file.write(JSON.generate(
                       "action" => "reopen", "number" => 7, "result" => "failed",
                       "idempotency_key" => "prior-#{index}"
                     ) + "\n")
        end
      end
      applied = R.apply(result, writer: writer, journal_path: journal, approved_numbers: [7], now: now)
      assert_equal 0, applied.fetch("applied")
      assert_equal 0, calls
      assert_equal result.fetch("actions").length, applied.fetch("skipped")
    end
  end

  def test_dependency_reopen_propagates_and_unrelated_issues_are_unaffected
    bad_catalog = Marshal.load(Marshal.dump(catalog))
    dependent = bad_catalog.fetch("issues").find { |item| item.fetch("number") == 2 }
    dependent["blocking_dependencies"] = [7]
    bad = Marshal.load(Marshal.dump(snapshot))
    close_issue!(bad, 2)
    result = plan(snapshot: bad, catalog: bad_catalog)
    action = result.fetch("actions").find { |item| item["number"] == 2 }
    refute_nil action
    assert action.fetch("reasons").any? { |reason| reason.include?("blocking dependency #7") },
           action.fetch("reasons").inspect
    refute result.fetch("actions").any? { |item| item["number"] == 4 }
  end

  def test_issue_84_self_application_is_tracked_and_cannot_be_closed_unsupported
    catalog_issue = catalog.fetch("issues").find { |item| item.fetch("number") == 84 }
    assert_equal (1..9).map { |number| "84.SYNC.C#{number}" }, catalog_issue.fetch("criterion_ids")
    assert snapshot.fetch("issues").any? { |item| item["number"] == 84 }

    open_plan = plan
    refute open_plan.fetch("actions").any? { |item| item["number"] == 84 }
    assert_equal 0, open_plan.dig("summary", "close_actions")

    bad = Marshal.load(Marshal.dump(snapshot))
    close_issue!(bad, 84)
    closed_plan = plan(snapshot: bad)
    action = closed_plan.fetch("actions").find { |item| item["number"] == 84 }
    refute_nil action
    assert action.fetch("reasons").any? { |reason| reason.include?("84.SYNC.C9") || reason.include?("incomplete criteria") },
           action.fetch("reasons").inspect
    assert_equal 0, closed_plan.dig("summary", "close_actions")
  end

  def test_cli_defaults_to_dry_run_and_apply_requires_a_journal
    ruby = RbConfig.ruby
    stdout, stderr, status = Open3.capture3(
      ruby, "tools/assurance_reconcile.rb", "plan", "--max-snapshot-age-hours", "100000",
      chdir: ROOT
    )
    assert status.success?, "#{stdout}\n#{stderr}"
    assert_match(/dry-run: no GitHub state was changed/, stdout)

    _stdout, apply_stderr, apply_status = Open3.capture3(
      ruby, "tools/assurance_reconcile.rb", "apply", "--approve", "84",
      "--approved-by", "fixture", "--approval", "fixture", "--reason", "fixture",
      "--max-snapshot-age-hours", "100000", chdir: ROOT
    )
    assert_equal 2, apply_status.exitstatus
    assert_match(/requires --journal/, apply_stderr)
  end
end
