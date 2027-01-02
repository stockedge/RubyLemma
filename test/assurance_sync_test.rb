# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "time"
require "tmpdir"
require_relative "support/assurance_snapshot"
require_relative "../lib/rails_formal/assurance_sync"
require_relative "../lib/rails_formal/assurance_ledger"

# Offline regressions for the GitHub synchronization gate. Every fixture is
# derived from the checked-in snapshot or an in-memory fake `gh api` response;
# no test performs network I/O.
class AssuranceSyncTest < Minitest::Test
  include AssuranceSnapshot

  ROOT = File.expand_path("..", __dir__)
  S = RailsFormal::AssuranceSync
  MAX_AGE = 168

  def test_incomplete_untracked_issue_keeps_a_blocked_import_record
    broken = snapshot.merge("issues" => [{ "number" => 999, "state" => "OPEN", "title" => "[review] missing" }])
    draft = S.pending_imports(snapshot: broken, catalog: catalog).fetch(0)
    assert_equal false, draft.fetch("close_allowed")
    assert_match(/#999 missing body/, draft.fetch("parse_error"))
    refute draft.key?("contract_requests")
  end

  def snapshot
    @snapshot ||= historical_snapshot(File.join(__dir__, "fixtures/assurance/github-issues-81785e5e.json"), catalog)
  end

  def catalog
    @catalog ||= S.catalog_file(File.join(ROOT, "rails_formal/assurance/issues.json"))
  end

  def resolution
    @resolution ||= S.catalog_file(File.join(ROOT, "rails_formal/assurance/resolution.json"))
  end

  def contracts
    @contracts ||= S.catalog_file(File.join(ROOT, "rails_formal/assurance/criterion_contracts.json"))
  end

  def audit
    @audit ||= S.catalog_file(File.join(ROOT, "rails_formal/assurance/audit_findings.json"))
  end

  def deep_dup(value)
    Marshal.load(Marshal.dump(value))
  end

  def now
    Time.iso8601(snapshot.fetch("captured_at")) + 3600
  end

  def blockers(snapshot: self.snapshot, catalog: self.catalog, resolution: self.resolution,
               contracts: self.contracts, audit: self.audit, now: self.now, max_age_hours: MAX_AGE)
    S.sync_blockers(
      snapshot: snapshot, catalog: catalog, resolution: resolution,
      contracts: contracts, audit: audit, now: now, max_age_hours: max_age_hours
    )
  end

  def record(snapshot, number)
    snapshot.fetch("issues").find { |item| item.fetch("number") == number }
  end

  def recompute_body_hash!(snapshot, number)
    item = record(snapshot, number)
    item["body_sha256"] = S.body_sha256(item.fetch("body"))
  end

  def append_issue!(snapshot, number, state: "OPEN", title: "fixture")
    body = "fixture"
    snapshot.fetch("issues") << {
      "number" => number,
      "state" => state,
      "state_reason" => nil,
      "title" => title,
      "body" => body,
      "body_sha256" => S.body_sha256(body),
      "created_at" => "2026-12-11T00:00:00Z",
      "updated_at" => "2026-12-11T00:00:00Z",
      "closed_at" => nil,
      "url" => "https://example.invalid/issues/#{number}",
      "api_url" => "https://api.example.invalid/issues/#{number}",
      "labels" => [],
      "revision" => "fixture-node-#{number}@2026-12-11T00:00:00Z",
      "node_id" => "fixture-node-#{number}",
      "author" => "fixture",
      "comments" => 0
    }
    snapshot.fetch("pagination")["issue_records"] += 1
    snapshot.fetch("pagination")["fetched_records"] += 1
  end

  def remove_issue!(snapshot, number)
    snapshot.fetch("issues").reject! { |item| item.fetch("number") == number }
    snapshot.fetch("pagination")["issue_records"] -= 1
    snapshot.fetch("pagination")["fetched_records"] -= 1
  end

  def fake_record(number, state: "open")
    {
      "number" => number,
      "state" => state,
      "title" => "fixture ##{number}",
      "body" => "fixture body",
      "created_at" => "2026-12-11T00:00:00Z",
      "updated_at" => "2026-12-11T00:00:00Z",
      "closed_at" => nil,
      "html_url" => "https://example.invalid/issues/#{number}",
      "url" => "https://api.example.invalid/issues/#{number}",
      "labels" => [{ "name" => "fixture" }],
      "node_id" => "node-#{number}",
      "state_reason" => nil,
      "user" => { "login" => "fixture" },
      "comments" => 0
    }
  end

  def test_historical_snapshot_reports_exactly_the_unmet_dependencies
    expected = { 6 => [1], 8 => [3], 9 => [3], 11 => [3], 12 => [7], 14 => [13], 15 => [13],
                 19 => [7], 23 => [7, 22], 24 => [7], 25 => [22], 31 => [27, 30], 34 => [22],
                 35 => [27], 49 => [7, 44] }
    messages = expected.flat_map do |n, deps|
      deps.map { |d| %Q(issue ##{n} blocking dependency ##{d} is "partially_resolved", not resolved) }
    end
    assert_equal messages.sort, blockers.sort
    assert_equal true, snapshot.dig("pagination", "complete")
    assert_equal snapshot.fetch("issues").length, snapshot.dig("pagination", "issue_records")
    assert_equal 63, catalog.fetch("issues").length
    assert_equal 645, catalog.fetch("acceptance_criteria_count")
    issue = catalog.fetch("issues").find { |item| item.fetch("number") == 84 }
    assert_equal (1..9).map { |n| "84.SYNC.C#{n}" }, issue.fetch("criterion_ids")
    statuses = resolution.dig("issues", "84", "criteria")
    assert_equal 9, statuses.length
    assert_equal "not_run", statuses.last
    assert statuses.first(8).all? { |status| %w[not_run tested].include?(status) }, statuses.inspect
    reopened = catalog.fetch("issues").find { |item| item.fetch("number") == 7 }
    assert_equal %w[7.C1 7.C2 7.C3 7.C4 7.R1 7.R2 7.R3 7.R4 7.R5
                    7.G1 7.G2 7.G3 7.G4 7.S1], reopened.fetch("criterion_ids")
    statuses = resolution.dig("issues", "7", "criteria")[4..]
    assert_equal 10, statuses.length
    assert statuses.first(5).all? { |status| %w[not_run tested].include?(status) }, statuses.inspect
    assert_equal %w[not_run not_run not_run], statuses.values_at(5, 7, 8)
    assert_includes %w[not_run tested], statuses[6]
    assert_includes %w[not_run tested], statuses[9]
    spec = catalog.fetch("issues").find { |item| item.fetch("number") == 29 }
    assert_equal %w[29.C1 29.C2 29.C3 29.C4 29.R1 29.R2 29.R3 29.G1 29.G2],
                 spec.fetch("criterion_ids")
  end

  def test_stale_snapshot_is_rejected
    old = deep_dup(snapshot)
    old["captured_at"] = (Time.iso8601(snapshot.fetch("captured_at")) - (MAX_AGE + 1) * 3600).iso8601
    error = assert_raises(S::InvalidSnapshot) do
      S.validate_snapshot!(old, now: now, max_age_hours: MAX_AGE)
    end
    assert_match(/stale/, error.message)
  end

  def test_missing_issue_is_rejected
    bad = deep_dup(snapshot)
    remove_issue!(bad, 84)
    errors = blockers(snapshot: bad)
    assert errors.any? { |message| message.include?("GitHub issue #84 is missing from the snapshot") },
           errors.inspect
  end

  def test_changed_body_without_a_new_hash_is_rejected
    bad = deep_dup(snapshot)
    record(bad, 7)["body"] = record(bad, 7)["body"] + "\nchanged\n"
    error = assert_raises(S::InvalidSnapshot) { S.validate_snapshot!(bad, now: now) }
    assert_match(/body SHA-256 does not match/, error.message)
  end

  def test_changed_body_hash_is_rejected_against_the_catalog
    bad = deep_dup(snapshot)
    record(bad, 7)["body"] = record(bad, 7)["body"] + "\nchanged wording\n"
    recompute_body_hash!(bad, 7)
    errors = blockers(snapshot: bad)
    assert errors.any? { |message| message.include?("issue #7 body changed since the catalog sync") },
           errors.inspect
  end

  def test_new_unparsed_condition_is_rejected
    bad = deep_dup(snapshot)
    item = record(bad, 7)
    item["body"] = item["body"] + "\n- [ ] 7.R9 新しい未登録条件\n"
    recompute_body_hash!(bad, 7)
    mutated_catalog = deep_dup(catalog)
    issue = mutated_catalog.fetch("issues").find { |entry| entry.fetch("number") == 7 }
    issue.fetch("requirements")["body_sha256"] = S.body_sha256(item.fetch("body"))
    errors = blockers(snapshot: bad, catalog: mutated_catalog)
    assert errors.any? { |message| message.include?("new or unparsed conditions not in the catalog: 7.R9") },
           errors.inspect
  end

  # #7.S1 / #10.S1 / #40.G2: the latest requirement set includes the reopened
  # R/G/S conditions. A catalog that still has only the old four criteria is
  # not eligible and must not be accepted by the #84 mechanism.
  def test_latest_requirement_set_rejects_a_catalog_with_only_the_old_four_conditions
    [7, 10, 40].each do |number|
      bad = deep_dup(catalog)
      issue = bad.fetch("issues").find { |entry| entry.fetch("number") == number }
      issue.fetch("requirements")["criteria"] = issue.fetch("requirements").fetch("criteria").first(4)
      issue["criterion_ids"] = issue["criterion_ids"].first(4)
      error = assert_raises(S::InvalidSnapshot) { blockers(catalog: bad) }
      assert_match(/#{number}: 4 criterion_ids for \d+ acceptance criteria/, error.message)
    end
  end

  def test_latest_requirement_sets_contain_the_reopened_ids
    expected = {
      7 => %w[7.C1 7.C2 7.C3 7.C4 7.R1 7.R2 7.R3 7.R4 7.R5 7.G1 7.G2 7.G3 7.G4 7.S1],
      10 => %w[10.C1 10.C2 10.C3 10.C4 10.R1 10.R2 10.R3 10.R4 10.R5 10.G1 10.G2 10.G3 10.G4 10.S1],
      40 => %w[40.C1 40.C2 40.C3 40.C4 40.R1 40.R2 40.R3 40.G1 40.G2]
    }
    expected.each do |number, ids|
      issue = catalog.fetch("issues").find { |entry| entry.fetch("number") == number }
      assert_equal ids, issue.fetch("criterion_ids")
      assert_equal S.body_sha256(record(snapshot, number).fetch("body")), issue.fetch("requirements").fetch("body_sha256")
    end
  end

  def test_ambiguous_checkbox_in_a_requirement_section_is_rejected
    error = assert_raises(S::InvalidSnapshot) do
      S.parse_conditions(7, "## 受入条件\n- [ ] known\n\n## Notes\n- [ ] an unnumbered new requirement\n")
    end
    assert_match(/unparsed checkbox condition/, error.message)
  end

  def test_usap_issue_scoped_additional_conditions_have_stable_ids
    parsed = S.parse_conditions(84, <<~BODY)
      ## USAPへの接続・追加受入条件
      - [ ] USAP.84.U1 #161の参照を安定IDとして解決し、欠落を拒否する。
      - [ ] 84.A2 外部証拠を独立検証する。
    BODY

    assert_equal %w[84.U1 84.A2], parsed.map { |condition| condition.fetch("id") }
    assert_equal %w[additional additional], parsed.map { |condition| condition.fetch("source") }
    assert_equal [161], parsed.first.fetch("depends_on")
    assert_equal "#161の参照を安定IDとして解決し、欠落を拒否する。",
                 S.statement_text(parsed.first.fetch("text"), 84)
  end

  def test_usap_issue_scoped_additional_condition_rejects_another_issue_number
    error = assert_raises(S::InvalidSnapshot) do
      S.parse_conditions(84, "## USAP追加\n- [ ] USAP.85.U1 wrong issue owner\n")
    end

    assert_match(/prefixed with issue #85/, error.message)
  end

  def test_reopen_and_evidence_namespaced_conditions_have_stable_ids
    parsed = S.parse_conditions(5, <<~BODY)
      ## 追加検査
      - [ ] GAP.5.1 同一SHAの必須jobを照合する。
      - [ ] E18.5.2 欠落ログを未確定とする。
      - [ ] AXON.5.A1 入出力を独立検査する。
      - [ ] DF.5.WG1 結果を証拠台帳へ接続する。
      - [ ] RF.5.C1 実行条件を記録する。
    BODY

    assert_equal %w[5.GAP.5.1 5.E18.5.2 5.AXON.5.A1 5.DF.5.WG1 5.RF.5.C1],
                 parsed.map { |condition| condition.fetch("id") }
    assert parsed.all? { |condition| condition.fetch("source") == "additional" }
  end

  def test_namespaced_condition_rejects_a_different_issue_owner
    error = assert_raises(S::InvalidSnapshot) do
      S.parse_conditions(5, "## 追加検査\n- [ ] GAP.6.1 wrong owner\n")
    end

    assert_match(/prefixed with issue #6/, error.message)
  end

  def test_language_and_usap_local_conditions_have_stable_ids
    parsed = S.parse_conditions(126, <<~BODY)
      ## 言語条件
      - [ ] LANG126.U1 #162のregistryを参照する。
      - [ ] USAP.E2 独立評価を必須にする。
    BODY

    assert_equal %w[126.LANG126.U1 126.USAP.E2],
                 parsed.map { |condition| condition.fetch("id") }
    assert_equal [162], parsed.first.fetch("depends_on")
  end

  def test_language_condition_rejects_a_different_issue_owner
    error = assert_raises(S::InvalidSnapshot) do
      S.parse_conditions(126, "## 言語条件\n- [ ] LANG127.U1 wrong owner\n")
    end

    assert_match(/prefixed with issue #127/, error.message)
  end

  def test_duplicate_condition_id_is_rejected
    error = assert_raises(S::InvalidSnapshot) do
      S.parse_conditions(7, "## 受入条件\n- [ ] 7.R1 first\n- [ ] 7.R1 duplicate\n")
    end
    assert_match(/duplicate criterion id 7.R1/, error.message)
  end

  def test_api_failure_is_not_an_empty_snapshot
    failing = ->(_url) { { status: 500, records: [], last_page: nil } }
    error = assert_raises(S::InvalidSnapshot) do
      S.fetch_snapshot(repository: "fixture/repo", repository_id: "R_fixture", fetcher: failing)
    end
    assert_match(/HTTP 500/, error.message)
  end

  def test_an_empty_fetch_is_not_a_successful_snapshot
    empty = ->(_url) { { status: 200, records: [], last_page: nil } }
    error = assert_raises(S::InvalidSnapshot) do
      S.fetch_snapshot(repository: "fixture/repo", repository_id: "R_fixture", fetcher: empty)
    end
    assert_match(/no non-pull-request issue records/, error.message)
  end

  def test_incomplete_pagination_is_rejected
    bad = deep_dup(snapshot)
    bad.fetch("pagination")["complete"] = false
    error = assert_raises(S::InvalidSnapshot) { S.validate_snapshot!(bad, now: now) }
    assert_match(/pagination is incomplete/, error.message)
  end

  def test_a_failed_later_page_does_not_produce_a_partial_snapshot
    fetcher = lambda do |url|
      page = url[/[?&]page=(\d+)/, 1].to_i
      if page == 1
        { status: 200, records: [fake_record(1)], last_page: 2 }
      else
        { status: 502, records: [], last_page: 2 }
      end
    end
    error = assert_raises(S::InvalidSnapshot) do
      S.fetch_snapshot(repository: "fixture/repo", repository_id: "R_fixture", fetcher: fetcher)
    end
    assert_match(/page 2 returned HTTP 502/, error.message)
  end

  def test_pagination_fetches_every_reported_page
    fetcher = lambda do |url|
      page = url[/[?&]page=(\d+)/, 1].to_i
      records = case page
                when 1 then [fake_record(1), fake_record(2)]
                when 2 then [fake_record(3)]
                else []
                end
      { status: 200, records: records, last_page: 2 }
    end
    fetched = S.fetch_snapshot(
      repository: "fixture/repo", repository_id: "R_fixture", fetcher: fetcher, per_page: 2
    )
    assert_equal [1, 2], fetched.dig("pagination", "requested_pages")
    assert_equal 2, fetched.dig("pagination", "pages")
    assert_equal 3, fetched.fetch("issues").length
    assert_equal true, fetched.dig("pagination", "complete")
    assert_equal "R_fixture", fetched.fetch("repository_id")
    fetched.fetch("issues").each do |issue|
      assert_equal S.body_sha256(issue.fetch("body")), issue.fetch("body_sha256")
      assert_match(/\Anode-\d+@2026-12-11T00:00:00Z\z/, issue.fetch("revision"))
    end
    S.validate_snapshot!(
      fetched, now: Time.iso8601(fetched.fetch("captured_at")) + 60,
      expected_repository: "fixture/repo"
    )
  end

  def test_closed_issue_with_non_resolved_ledger_is_rejected
    bad = deep_dup(snapshot)
    record(bad, 7)["state"] = "CLOSED"
    errors = blockers(snapshot: bad)
    assert errors.any? { |message| message.include?("issue #7 is CLOSED on GitHub but the ledger says") },
           errors.inspect
  end

  def test_open_issue_with_resolved_ledger_is_rejected
    bad = deep_dup(snapshot)
    record(bad, 2)["state"] = "OPEN"
    errors = blockers(snapshot: bad)
    assert errors.any? { |message| message.include?("issue #2 is OPEN on GitHub but the ledger says resolved") },
           errors.inspect
  end

  def test_open_review_issue_outside_the_ledger_is_rejected
    bad = deep_dup(snapshot)
    append_issue!(bad, 999, state: "OPEN", title: "[review] untracked fixture")
    errors = blockers(snapshot: bad)
    assert errors.any? { |message| message.include?("open review issue #999 is outside the ledger") },
           errors.inspect
  end

  def test_issue_84_concrete_counterexample_is_rejected
    # Reproduce the pre-fix state: #7 has only its original four criteria in the
    # catalog and is marked resolved, while the GitHub body has ten more
    # mandatory R/G/S conditions and the issue is open.
    old_catalog = deep_dup(catalog)
    issue = old_catalog.fetch("issues").find { |entry| entry.fetch("number") == 7 }
    issue["acceptance_criteria"] = issue.fetch("acceptance_criteria").first(4)
    issue["criterion_ids"] = issue.fetch("criterion_ids").first(4)
    issue.fetch("requirements")["criteria"] = issue.fetch("requirements").fetch("criteria").first(4)

    old_resolution = deep_dup(resolution)
    entry = old_resolution.fetch("issues").fetch("7")
    entry["status"] = "resolved"
    entry["criteria"] = entry.fetch("criteria").first(4)
    entry["criterion_evidence"] = entry.fetch("criterion_evidence").first(4)

    errors = blockers(catalog: old_catalog, resolution: old_resolution)
    assert errors.any? { |message| message.include?("new or unparsed conditions not in the catalog") &&
                                   message.include?("7.R1") },
           errors.inspect
    assert errors.any? { |message| message.include?("issue #7 is OPEN on GitHub but the ledger says resolved") },
           errors.inspect
  end

  def test_revision_drift_is_rejected
    bad = deep_dup(snapshot)
    record(bad, 8)["revision"] = "different-revision@2026-12-11T00:00:00Z"
    errors = blockers(snapshot: bad)
    assert errors.any? { |message| message.include?("issue #8 revision changed since the catalog sync") },
           errors.inspect
  end

  def test_close_eligibility_requires_completed_criteria_and_a_clean_sync
    pending = deep_dup(snapshot)
    record(pending, 2)["state"] = "OPEN"
    record(pending, 2)["closure_pending"] = {
      "reason" => "fixture", "approved_by" => "fixture", "approval" => "fixture"
    }
    eligible = S.close_eligibility(
      snapshot: pending, catalog: catalog, resolution: resolution,
      contracts: contracts, audit: audit, now: now, max_age_hours: MAX_AGE
    )
    assert eligible.find { |item| item["number"] == 2 }["eligible"]
    refute eligible.find { |item| item["number"] == 7 }["eligible"]
    refute eligible.find { |item| item["number"] == 84 }["eligible"]
  end

  def test_repository_mismatch_is_rejected
    bad = deep_dup(snapshot)
    bad["repository"] = "other/repository"
    error = assert_raises(S::InvalidSnapshot) { S.validate_snapshot!(bad, now: now) }
    assert_match(/expected stockedge\/RubyLemma-private/, error.message)
  end

  def test_repository_id_mismatch_is_rejected
    bad = deep_dup(snapshot)
    bad["repository_id"] = "R_other"
    errors = blockers(snapshot: bad)
    assert errors.any? { |message| message.include?("repository id") && message.include?("catalog") },
           errors.inspect
  end

  def test_original_criterion_ids_are_stable_across_reordering
    known = [
      { "id" => "7.C1", "body_id" => "C1", "source" => "original",
        "normalized_sha256" => S.condition_sha256("first condition") },
      { "id" => "7.C2", "body_id" => "C2", "source" => "original",
        "normalized_sha256" => S.condition_sha256("second condition") }
    ]
    body = "## 受入条件\n- [ ] second condition\n- [ ] first condition\n"
    parsed = S.parse_conditions(7, body, known: known)
    assert_equal %w[7.C2 7.C1], parsed.map { |condition| condition.fetch("id") }
    assert_equal %w[second\ condition first\ condition], parsed.map { |condition| condition.fetch("text") }
  end

  def test_duplicate_automatic_condition_text_is_rejected
    error = assert_raises(S::InvalidSnapshot) do
      S.parse_conditions(7, "## 受入条件\n- [ ] identical\n- [ ] identical\n")
    end
    assert_match(/duplicate automatic criterion text/, error.message)
  end

  def test_deleting_a_condition_from_the_body_is_rejected
    bad = deep_dup(snapshot)
    item = record(bad, 7)
    item["body"] = item.fetch("body").sub(/^- \[ \] 7\.S1.*\n?/, "")
    recompute_body_hash!(bad, 7)
    mutated_catalog = deep_dup(catalog)
    issue = mutated_catalog.fetch("issues").find { |entry| entry.fetch("number") == 7 }
    issue.fetch("requirements")["body_sha256"] = S.body_sha256(item.fetch("body"))
    errors = blockers(snapshot: bad, catalog: mutated_catalog)
    assert errors.any? { |message| message.include?("conditions missing from the catalog") &&
                                   message.include?("7.S1") },
           errors.inspect
  end

  def test_rewording_an_original_condition_invalidates_the_old_hash
    bad = deep_dup(snapshot)
    item = record(bad, 7)
    item["body"] = item.fetch("body").sub(/(^- \[ \] )/, "\\1changed ")
    recompute_body_hash!(bad, 7)
    mutated_catalog = deep_dup(catalog)
    issue = mutated_catalog.fetch("issues").find { |entry| entry.fetch("number") == 7 }
    issue.fetch("requirements")["body_sha256"] = S.body_sha256(item.fetch("body"))
    errors = blockers(snapshot: bad, catalog: mutated_catalog)
    assert errors.any? { |message| message.include?("text changed") &&
                                   message.include?("7.C1") },
           errors.inspect
  end

  def test_condition_dependency_outside_the_catalog_is_rejected
    bad = deep_dup(snapshot)
    item = record(bad, 84)
    item["body"] = item.fetch("body").sub(/^- \[ \] SYNC\.C1.*$/) do |line|
      "#{line} references #999"
    end
    recompute_body_hash!(bad, 84)
    mutated_catalog = deep_dup(catalog)
    issue = mutated_catalog.fetch("issues").find { |entry| entry.fetch("number") == 84 }
    issue.fetch("requirements")["body_sha256"] = S.body_sha256(item.fetch("body"))
    errors = blockers(snapshot: bad, catalog: mutated_catalog)
    assert errors.any? { |message| message.include?("reference issues outside the catalog: #999") },
           errors.inspect
  end

  def test_offline_close_eligibility_has_criterion_reasons_and_no_close_permission
    eligible = S.close_eligibility(
      snapshot: snapshot, catalog: catalog, resolution: resolution,
      contracts: contracts, audit: audit, now: now, max_age_hours: MAX_AGE,
      live: false
    )
    item = eligible.find { |entry| entry["number"] == 84 }
    refute_nil item
    refute item["eligible"]
    refute item["close_allowed"]
    assert_equal "offline", item["mode"]
    assert_equal 9, item.fetch("criteria").length
    refute item.fetch("criteria").last["ok"]
    assert item.fetch("criteria").last["reason"].include?("not_run")
    assert_equal snapshot.fetch("captured_at"), item.dig("freshness", "captured_at")
    assert_match(/\A[0-9a-f]{64}\z/, item.fetch("snapshot_sha256"))
  end

  def test_blocking_dependency_propagates_to_close_eligibility
    mutated_catalog = deep_dup(catalog)
    issue = mutated_catalog.fetch("issues").find { |entry| entry.fetch("number") == 2 }
    issue["blocking_dependencies"] = [7]
    pending = deep_dup(snapshot)
    [2, 4].each do |number|
      record(pending, number)["state"] = "OPEN"
      record(pending, number)["closure_pending"] = {
        "reason" => "fixture", "approved_by" => "fixture", "approval" => "fixture"
      }
    end
    eligible = S.close_eligibility(
      snapshot: pending, catalog: mutated_catalog, resolution: resolution,
      contracts: contracts, audit: audit, now: now, max_age_hours: MAX_AGE
    )
    item = eligible.find { |entry| entry["number"] == 2 }
    refute item["eligible"]
    assert item.fetch("blockers").any? { |message| message.include?("blocking dependency #7") },
           item.fetch("blockers").inspect
    assert eligible.find { |entry| entry["number"] == 4 }["eligible"],
           "an unrelated issue should not inherit the dependency blocker"
  end

  def test_close_prewrite_drift_is_detected
    fresh = deep_dup(snapshot)
    item = record(fresh, 7)
    item["body"] = item.fetch("body") + "\nchanged immediately before close\n"
    recompute_body_hash!(fresh, 7)
    drift = S.snapshot_drift(previous: snapshot, current: fresh, now: now, max_age_hours: MAX_AGE)
    assert drift.any? { |message| message.include?("issue #7 body changed") }, drift.inspect

    pending = deep_dup(snapshot)
    record(pending, 2)["state"] = "OPEN"
    record(pending, 2)["closure_pending"] = {
      "reason" => "fixture", "approved_by" => "fixture", "approval" => "fixture"
    }
    fresh_pending = deep_dup(pending)
    record(fresh_pending, 7).merge!(record(fresh, 7))
    eligible = S.close_eligibility(
      snapshot: pending, catalog: catalog, resolution: resolution,
      contracts: contracts, audit: audit, now: now, max_age_hours: MAX_AGE,
      fresh_snapshot: fresh_pending
    )
    assert(
      eligible.find { |entry| entry["number"] == 7 }["blockers"].any? do |message|
        message.include?("body changed between close evaluation")
      end
    )
    assert eligible.find { |entry| entry["number"] == 2 }["eligible"]
  end

  def test_blockers_are_scoped_to_exact_issue_numbers_and_current_dependencies
    assert_equal 230, S.blocker_issue("GitHub issue #230 is missing")
    assert_equal 23, S.blocker_issue("issue 23: changed input")
    assert_nil S.blocker_issue("global snapshot error mentioning issue #23")
    pending = deep_dup(snapshot)
    [23, 24].each do |number|
      record(pending, number)["state"] = "OPEN"
      record(pending, number)["closure_pending"] = {
        "reason" => "fixture", "approved_by" => "fixture", "approval" => "fixture"
      }
    end
    modified = deep_dup(catalog)
    issues = modified.fetch("issues").to_h { |i| [i.fetch("number"), i] }
    # Isolate the synthetic 23 -> 21 -> 20 chain from the historical body's
    # unresolved prerequisites. Keep the snapshot and catalog hashes paired.
    [20, 21, 23, 24].each do |number|
      record(pending, number)["body"].sub!(/^## 依存\s*\n[^\n]+/, "## 依存\nなし")
      recompute_body_hash!(pending, number)
      issues.fetch(number)["requirements"]["body_sha256"] = record(pending, number)["body_sha256"]
    end
    issues.fetch(23)["blocking_dependencies"] = [21]
    issues.fetch(21)["blocking_dependencies"] = [20]
    options = { snapshot: pending, catalog: modified, resolution: resolution,
                contracts: contracts, audit: audit, now: now, max_age_hours: MAX_AGE, live: true }
    fresh = deep_dup(pending)
    result = S.close_eligibility(**options, fresh_snapshot: fresh, sync_blockers: ["issue #230: stale"])
    assert result.find { |item| item["number"] == 23 }["close_allowed"]
    record(fresh, 20)["state"] = "OPEN"
    result = S.close_eligibility(**options, fresh_snapshot: fresh)
    affected = result.find { |item| item["number"] == 23 }
    refute affected["close_allowed"]
    assert affected["blockers"].any? { |reason| reason.include?("blocking dependency #20") }
    assert result.find { |item| item["number"] == 24 }["close_allowed"]
    result = S.close_eligibility(**options, fresh_snapshot: pending, sync_blockers: ["issue 21: bad digest"])
    refute result.find { |item| item["number"] == 23 }["close_allowed"]
  end

  def test_shared_prerequisite_is_not_a_cycle_but_a_nested_back_edge_is
    issues = [1, 2, 3, 4].to_h do |n|
      [n, { "number" => n, "acceptance_criteria" => ["test"], "criterion_ids" => ["#{n}.C1"] }]
    end
    issues[1]["blocking_dependencies"] = [2, 3]
    issues[2]["blocking_dependencies"] = issues[3]["blocking_dependencies"] = [4]
    records = issues.transform_values { { "state" => "CLOSED" } }
    entries = issues.transform_keys(&:to_s).transform_values { { "status" => "resolved", "criteria" => ["tested"] } }
    findings = entries.transform_values { { "verdict" => "verified" } }
    check = -> { S.dependency_evidence_blockers(issues[1], issues, records, entries, { "issues" => findings }, {}) }
    assert_empty check.call
    findings["4"]["review_pending"] = true
    assert_equal ["blocking dependency #4 is not closed with current verified evidence"], check.call
    findings["4"].delete("review_pending")
    issues[4]["blocking_dependencies"] = [3]
    assert_equal ["cyclic blocking dependency for issue #3"], check.call
    issues[4]["blocking_dependencies"] = [5]
    assert_equal ["blocking dependency #5 is outside the catalog"], check.call
  end

  def test_live_authorization_reads_symbolic_and_transitive_dependencies_from_the_body
    pending = deep_dup(snapshot)
    record(pending, 25)["state"] = "OPEN"
    record(pending, 25)["closure_pending"] = {
      "reason" => "fixture", "approved_by" => "fixture", "approval" => "fixture"
    }
    modified = deep_dup(catalog)
    modified.fetch("issues").each { |issue| issue["blocking_dependencies"] = [] }
    result = S.close_eligibility(snapshot: pending, catalog: modified, resolution: resolution,
                                 contracts: contracts, audit: audit, now: now, max_age_hours: MAX_AGE,
                                 live: true, fresh_snapshot: deep_dup(pending))
    item = result.find { |row| row["number"] == 25 }
    refute item["eligible"]
    refute item["close_allowed"]
    [22, 24, 7].each do |n|
      assert_includes item["blockers"], "blocking dependency ##{n} is not closed with current verified evidence"
    end
  end

  def test_state_conflicts_are_all_reported_without_granting_approval
    pending = deep_dup(snapshot)
    pending["schema_version"] = RailsFormal::Assurance::STATE_SNAPSHOT_SCHEMA_VERSION
    [23, 24].each { |n| record(pending, n)["state"] = "OPEN" }
    args = [catalog.fetch("issues"), resolution.fetch("issues"), pending]
    messages = RailsFormal::Assurance.issue_state_blockers(*args)
    assert_equal [23, 24], messages.map { |message| S.blocker_issue(message) }
    assert_raises(RailsFormal::Assurance::InvalidAssurance) do
      RailsFormal::Assurance.validate_issue_state_tracking!(*args)
    end
  end

  def test_prior_snapshot_and_changed_labels_are_not_fresh
    previous = deep_dup(snapshot)
    previous["captured_at"] = (Time.iso8601(snapshot["captured_at"]) - 1).iso8601
    record(previous, 23)["labels"] << "review-required"
    messages = S.snapshot_drift(previous: snapshot, current: previous, now: now)
    assert messages.any? { |message| message.include?("predates") }
    assert messages.any? { |message| message.include?("issue #23 metadata changed") }
  end

  def test_live_close_permission_requires_a_live_refresh
    pending = deep_dup(snapshot)
    record(pending, 2)["state"] = "OPEN"
    record(pending, 2)["closure_pending"] = {
      "reason" => "fixture", "approved_by" => "fixture", "approval" => "fixture"
    }
    offline = S.close_eligibility(
      snapshot: pending, catalog: catalog, resolution: resolution,
      contracts: contracts, audit: audit, now: now, max_age_hours: MAX_AGE
    )
    no_refresh = S.close_eligibility(
      snapshot: pending, catalog: catalog, resolution: resolution,
      contracts: contracts, audit: audit, now: now, max_age_hours: MAX_AGE,
      live: true
    )
    refute no_refresh.find { |entry| entry["number"] == 2 }["close_allowed"]
    live = S.close_eligibility(
      snapshot: pending, catalog: catalog, resolution: resolution,
      contracts: contracts, audit: audit, now: now, max_age_hours: MAX_AGE,
      live: true, fresh_snapshot: deep_dup(pending)
    )
    assert offline.find { |entry| entry["number"] == 2 }["eligible"]
    refute offline.find { |entry| entry["number"] == 2 }["close_allowed"]
    assert live.find { |entry| entry["number"] == 2 }["close_allowed"]
  end

  def test_reopened_exclusions_and_new_conditions_are_staged_without_claims
    current = deep_dup(snapshot)
    record(current, 55)["state"] = "OPEN"
    item = record(current, 55)
    item["body"] = "## 個別受入条件\n- [x] already checked\n## 共通Closeゲート\n- [ ] check #7"
    item["body_sha256"] = S.body_sha256(item["body"])
    pending = S.pending_imports(snapshot: current, catalog: catalog)
    assert_equal [55], pending.map { |row| row["number"] }
    draft = pending.first
    ids = %w[55.C1 55.C2]
    assert_equal ids, draft.dig("catalog", "criterion_ids")
    assert_equal ids, draft.fetch("contract_requests").keys
    assert_equal [7], draft.dig("contract_requests", "55.C2", "depends_on")
    assert_equal %w[not_run not_run], draft.dig("resolution", "criteria")
    assert_empty draft.dig("resolution", "evidence")
    assert_equal ids, draft.dig("audit_request", "required_to_close")
    assert_nil draft.dig("audit_request", "verdict")
    refute draft["close_allowed"]
    compare = lambda do
      S.diff_report(snapshot: current, catalog: catalog, resolution: resolution,
                    contracts: contracts, audit: audit, now: now, max_age_hours: MAX_AGE)
    end
    summary = compare.call.fetch("snapshot_counts")
    assert_equal 1, summary.fetch("pending_issue_count")
    assert_equal 647, summary.fetch("parsed_criterion_count")
    refute_includes summary.fetch("uncounted_issue_numbers"), 55
    item["body"] = "- [ ] unclassified requirement"
    item["body_sha256"] = S.body_sha256(item["body"])
    incomplete = compare.call.fetch("snapshot_counts")
    assert_includes incomplete.fetch("uncounted_issue_numbers"), 55
    assert_nil incomplete.fetch("total_criterion_count")
    rejected = S.pending_imports(snapshot: current, catalog: catalog).first
    assert_match(/unparsed/, rejected.fetch("parse_error"))
    refute rejected.key?("resolution")
  end

  def test_mandatory_flags_must_match_the_body_even_when_both_ledgers_agree
    original = blockers
    refute original.any? { |message| message.include?("mandatory flag") }
    changed = deep_dup(catalog)
    definitions = deep_dup(contracts)
    [33, 36].each do |number|
      conditions = record(changed, number).fetch("requirements").fetch("criteria")
      conditions.find { |item| item["id"] == "#{number}.C1" }["mandatory"] = false
      definitions.fetch("criteria").fetch("#{number}.C1")["mandatory"] = false
    end
    record(changed, 33).fetch("requirements").fetch("criteria").find { |c| c["id"] == "33.C2" }.delete("mandatory")
    definitions.fetch("criteria").fetch("36.C2")["mandatory"] = "true"

    errors = blockers(catalog: changed, contracts: definitions) - original
    [33, 36].each do |number|
      %w[catalog contract].each do |source|
        assert_includes errors, "issue ##{number} condition #{number}.C1 #{source} mandatory flag differs from GitHub"
      end
    end
    assert_includes errors, "issue #33 condition 33.C2 catalog mandatory flag differs from GitHub"
    assert_includes errors, "issue #36 condition 36.C2 contract mandatory flag differs from GitHub"
  end

  def test_sync_rejects_placeholder_contracts_even_with_matching_body_hashes
    copy = JSON.parse(JSON.generate(contracts))
    definitions = copy.fetch("criteria")
    definitions["1.C1"] = definitions.fetch("1.C1").slice("body_id", "normalized_sha256", "depends_on", "mandatory")
    definitions["1.C2"] = nil
    definitions.fetch("1.C3").delete("required_evidence")
    copy["pending_contracts"] = { "1.C4" => {} }
    report = S.diff_report(snapshot: snapshot, catalog: catalog, resolution: resolution,
                           contracts: copy, audit: audit, now: now, max_age_hours: MAX_AGE)
    %w[1.C1 1.C2 1.C3 1.C4].each do |id|
      assert report.fetch("blockers").any? { |message| message.include?("issue #1 invalid contract #{id}:") }, id
    end
    refute report.fetch("issues").find { |row| row["number"] == 1 }.fetch("contracts_complete")
  end

  def test_diff_report_tracks_every_additional_condition_and_issue_84
    report = S.diff_report(
      snapshot: snapshot, catalog: catalog, resolution: resolution,
      contracts: contracts, audit: audit, now: now, max_age_hours: MAX_AGE
    )
    assert_equal 63, report.fetch("issue_count")
    assert_equal 645, report.fetch("criterion_count")
    assert_equal blockers, report.fetch("blockers")
    assert_equal true, report.dig("pagination", "complete")
    [7, 10, 26, 28, 36, 37, 38].each do |number|
      issue = report.fetch("issues").find { |entry| entry["number"] == number }
      assert_equal 14, issue.fetch("criterion_count")
      assert_equal 10, issue.fetch("additional_criterion_ids").length
      assert_equal true, issue.fetch("body_hash_matches")
      assert_equal true, issue.fetch("revision_matches")
      assert_empty issue.fetch("missing_from_github")
      assert_empty issue.fetch("extra_on_github")
    end
    issue_84 = report.fetch("issues").find { |entry| entry["number"] == 84 }
    assert_equal (1..9).map { |number| "84.SYNC.C#{number}" },
                 issue_84.fetch("additional_criterion_ids")
    assert_equal true, issue_84.fetch("contracts_complete")
    assert_equal true, issue_84.fetch("resolution_complete")
  end

  def test_offline_cli_reports_snapshot_scope_and_refuses_close_permission
    stdout, stderr, status = Dir.mktmpdir do |dir|
      path = File.join(dir, "snapshot.json")
      File.binwrite(path, JSON.generate(snapshot))
      Open3.capture3(RbConfig.ruby, "tools/assurance_sync.rb", "check", "--snapshot", path,
                     "--max-snapshot-age-hours", "100000", chdir: ROOT)
    end
    assert_equal 1, status.exitstatus
    assert_includes stderr, "issue #25 blocking dependency #22"
    assert_match(/offline snapshot scope=stockedge\/RubyLemma-private/, stdout)
    assert_match(/records=67/, stdout)
    assert_match(/criteria=645/, stdout)
    assert_match(/close_allowed=false/, stdout)
  end

  def test_default_cli_rejects_current_snapshot_drift_from_historical_catalog
    stdout, stderr, status = Open3.capture3(
      RbConfig.ruby, "tools/assurance_sync.rb", "check", "--max-snapshot-age-hours", "100000", chdir: ROOT
    )
    assert_equal 1, status.exitstatus
    assert_includes stdout, "records=191"
    assert_includes stdout, "close_allowed=false"
    assert_includes stderr, "issue #36 body changed since the catalog sync"
    assert_includes stderr, "issue #36 revision changed since the catalog sync"
    assert_includes stderr, "36.U1, 36.U2, 36.RF.36.C1"
  end
end
