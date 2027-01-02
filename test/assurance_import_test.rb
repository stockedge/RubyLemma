# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/assurance_import"

require_relative "support/assurance_snapshot"

class AssuranceImportTest < Minitest::Test
  include AssuranceSnapshot
  I = RailsFormal::AssuranceImport
  S = RailsFormal::AssuranceSync

  def setup
    read = ->(name) { S.catalog_file(File.expand_path("../rails_formal/assurance/#{name}.json", __dir__)) }
    catalog = read.call("issues")
    snapshot = historical_snapshot(File.expand_path("../audit/github-issues-2026-12-13.json", __dir__), catalog)
    @inputs = { snapshot: snapshot, catalog: catalog, resolution: read.call("resolution"),
                contracts: read.call("criterion_contracts"), audit: read.call("audit_findings"),
                now: Time.iso8601(snapshot.fetch("captured_at")) }
  end

  def test_sync_counts_match_every_issue_in_the_december_inventory
    inventory = S.catalog_file(File.expand_path("../audit/issue-inventory-2026-12-13.json", __dir__))
    report = S.diff_report(**@inputs)
    counts = report.fetch("snapshot_counts")
    assert_empty counts.fetch("uncounted_issue_numbers")
    assert_equal [143, 80, 1159, 175], counts.values_at(
      "issue_count", "pending_issue_count", "total_criterion_count", "parsed_closed_criterion_count"
    )
    actual = report.fetch("issues").to_h { |row| [row.fetch("number"), row.fetch("github_condition_ids")] }
    report.fetch("pending_imports").each do |draft|
      number = draft.fetch("number")
      refute actual.key?(number)
      actual[number] = draft.fetch("catalog").fetch("criterion_ids")
    end
    expected = inventory.fetch("issues").to_h do |row|
      [row.fetch("number"), row.fetch("criteria").map { |criterion| criterion.fetch("id") }]
    end
    assert_equal expected.keys.sort, actual.keys.sort
    expected.each { |number, ids| assert_equal ids, actual.fetch(number), "issue ##{number}" }
  end

  def test_import_rejects_a_pending_request_moved_to_approved_definitions
    staged = I.build(**@inputs)
    contracts = staged.fetch("criterion_contracts")
    id, request = contracts.fetch("pending_contracts").first
    contracts.fetch("pending_contracts").delete(id)
    contracts.fetch("criteria")[id] = request
    error = assert_raises(I::Error) do
      I.build(**@inputs.merge(catalog: staged.fetch("issues"), contracts: contracts,
                             audit: staged.fetch("audit_findings"), resolution: staged.fetch("resolution")))
    end
    assert_includes error.message, "invalid contract #{id}"
  end

  def test_pending_requests_remain_bound_to_the_snapshot_on_reimport
    staged = I.build(**@inputs)
    args = @inputs.merge(catalog: staged.fetch("issues"), contracts: staged.fetch("criterion_contracts"),
                         audit: staged.fetch("audit_findings"), resolution: staged.fetch("resolution"))
    pending = args.fetch(:contracts).fetch("pending_contracts")
    id, original = pending.first
    issue = args.fetch(:catalog).fetch("issues").find { |item| item.fetch("criterion_ids").include?(id) }
    criterion = issue.fetch("requirements").fetch("criteria").find { |row| row.fetch("id") == id }
    assert_equal pending, I.build(**args).dig("criterion_contracts", "pending_contracts")
    [nil, original.merge("status" => "approved"), original.merge("approved_by" => "self"),
     original.merge("body_id" => "other"), original.merge("mandatory" => !original.fetch("mandatory")),
     original.merge("normalized_sha256" => "0" * 64), original.merge("depends_on" => [999_999])].each do |bad|
      pending[id] = bad
      error = assert_raises(I::Error) { I.build(**args) }
      assert_includes error.message, id
    end
    # Matching each other is insufficient when both copies contradict the issue body.
    pending[id] = original.merge("mandatory" => !original.fetch("mandatory"))
    criterion["mandatory"] = pending[id].fetch("mandatory")
    error = assert_raises(I::Error) { I.build(**args) }
    assert_includes error.message, id
  end

  def test_pending_contracts_cannot_carry_completion_or_borrow_evidence
    staged = I.build(**@inputs)
    args = @inputs.merge(catalog: staged.fetch("issues"), contracts: staged.fetch("criterion_contracts"),
                         audit: staged.fetch("audit_findings"), resolution: staged.fetch("resolution"))
    id = args.fetch(:contracts).fetch("pending_contracts").keys.first
    issue = args.fetch(:catalog).fetch("issues").find { |item| item.fetch("criterion_ids").include?(id) }
    key = issue.fetch("number").to_s
    index = issue.fetch("criterion_ids").index(id)
    entry = args.fetch(:resolution).fetch("issues").fetch(key)
    finding = args.fetch(:audit).fetch("issues").fetch(key)
    [[entry, "status", "resolved"], [entry.fetch("criteria"), index, "tested"],
     [entry.fetch("criterion_evidence"), index, [0]], [finding, "verdict", "verified"]].each do |row, field, value|
      original = row.fetch(field)
      row[field] = value
      error = assert_raises(I::Error) { I.build(**args) }
      assert_includes error.message, id
      row[field] = original
    end
  end

  def test_snapshot_and_pending_ledgers_are_bijective_without_invented_approvals
    before = JSON.generate(@inputs)
    docs = I.build(**@inputs)
    assert_equal before, JSON.generate(@inputs)
    review = docs.fetch("import_review")
    assert_equal [143, 1159, 514, false], review.values_at("issue_count", "criterion_count", "pending_contract_count", "close_allowed")
    assert_equal [12, 17], review.fetch("revision_resets").map { |row| row["number"] }.sort
    assert_equal [55, 56, 57, 64] + (85..160).to_a, review.fetch("added")
    assert_empty docs["issues"]["untracked_issue_allowlist"]
    assert_equal @inputs[:contracts], docs["criterion_contracts"].except("pending_contracts")
    issues = docs["issues"]["issues"].to_h { |row| [row["number"], row] }
    (review.fetch("added") + [12, 17]).each do |n|
      ids = S.criterion_ids(issues.fetch(n))
      entry = docs["resolution"]["issues"].fetch(n.to_s)
      assert_equal ["not_run"] * ids.length, entry.fetch("criteria")
      assert_equal ids.map { [] }, entry.fetch("criterion_evidence")
      assert_equal [], entry.fetch("evidence")
      assert_equal ids, docs["audit_findings"]["issues"].fetch(n.to_s).fetch("required_to_close")
    end
    blockers = S.sync_blockers(**@inputs.merge(catalog: docs["issues"], contracts: docs["criterion_contracts"],
                                               resolution: docs["resolution"], audit: docs["audit_findings"]))
    assert_equal 80, blockers.grep(/lack independent contracts/).length
    assert_empty blockers.grep(/outside the catalog|no resolution entry|no audit finding|revision changed/)
  end

  def test_changed_evidence_archives_the_whole_decision_without_repinning
    old = @inputs[:resolution]["issues"].fetch("1")
    old["evidence"].first["sha256"] = "0" * 64
    docs = I.build(**@inputs)
    history = docs.fetch("superseded_decisions")
    refute history.fetch("close_allowed")
    assert_includes docs.fetch("import_review").fetch("evidence_resets"), 1
    saved = history.fetch("history").fetch("1")
    assert_equal old, saved.fetch("resolution")
    assert_equal @inputs[:audit]["issues"]["1"], saved.fetch("audit")
    assert_includes saved.fetch("stale_files").map { |f| f.fetch("expected") }, "0" * 64
    current = docs.fetch("resolution").fetch("issues").fetch("1")
    assert_equal "open", current.fetch("status")
    assert_equal ["not_run"], current.fetch("criteria").uniq
    assert_empty current.fetch("evidence")
    assert docs.fetch("audit_findings")["issues"]["1"]["review_pending"]
    assert_equal @inputs[:resolution]["issues"]["12"], history.fetch("history").fetch("12").fetch("resolution")
  end

  def test_execution_artifact_and_input_are_checked_separately
    Dir.mktmpdir do |root|
      root = File.realpath(root)
      sha = Digest::SHA256.hexdigest("ok")
      run = { "path" => "run.json", "sha256" => sha, "input" => "input.rb", "input_sha256" => sha,
              "dependencies" => { "dependency.rb" => sha } }
      entry = { "evidence" => [{ "path" => "proof.lean", "sha256" => sha, "execution" => run }] }
      %w[proof.lean input.rb run.json dependency.rb].each { |p| File.binwrite(File.join(root, p), "ok") }
      assert_empty I.stale_files(entry, root, {})
      File.binwrite(File.join(root, "dependency.rb"), "changed")
      assert_equal ["dependency.rb"], I.stale_files(entry, root, {}).map { |row| row["path"] }
      File.binwrite(File.join(root, "dependency.rb"), "ok")
      incomplete = entry["evidence"].first.merge("execution" => run.except("dependencies"))
      assert_raises(I::Error) { I.stale_files({ "evidence" => [incomplete] }, root, {}) }
      File.binwrite(File.join(root, "run.json"), "changed")
      assert_equal ["run.json"], I.stale_files(entry, root, {}).map { |row| row["path"] }
      File.delete(File.join(root, "input.rb"))
      assert_equal ["input.rb", "run.json"], I.stale_files(entry, root, {}).map { |row| row["path"] }
      run["path"] = "../outside.json"
      assert_raises(RailsFormal::Assurance::InvalidAssurance) { I.stale_files(entry, root, {}) }
    end
  end

  def test_shared_dependency_reports_each_binding_with_stable_ids
    Dir.mktmpdir do |root|
      root = File.realpath(root)
      sha = Digest::SHA256.hexdigest("ok")
      File.binwrite(File.join(root, "input.rb"), "ok")
      run = { "path" => "input.rb", "sha256" => sha, "input" => "input.rb", "input_sha256" => sha,
              "dependencies" => { "missing.rb" => sha } }
      item = { "path" => "input.rb", "sha256" => sha, "execution" => run }
      entry = { "evidence" => [item, item], "criterion_evidence" => [[1], [0, 1], []] }
      rows = I.stale_files(entry, root, {}, criterion_ids: %w[2.C3 2.C1 2.C2])
      assert_equal [0, 1], rows.map { |r| r.fetch("evidence_index") }
      assert_equal [%w[2.C1], %w[2.C3 2.C1]], rows.map { |r| r.fetch("criterion_ids") }
      assert rows.all? { |r| r.fetch("actual").nil? }
    end
  end

  def test_existing_criterion_references_cannot_point_outside_snapshot_or_to_self
    issue = @inputs.fetch(:catalog).fetch("issues").first
    criterion = issue.fetch("requirements").fetch("criteria").first
    [issue.fetch("number"), 999_999].each do |number|
      criterion["depends_on"] = [number]
      error = assert_raises(S::InvalidSnapshot) { I.build(**@inputs) }
      assert_includes error.message, "invalid dependencies"
    end
  end

  def test_epic_ranges_and_direction_of_language_dependencies
    rows = I.build(**@inputs).fetch("issues").fetch("issues").to_h { |r| [r["number"], r] }
    assert_equal [22, 24], rows[25]["blocking_dependencies"]
    assert_equal [6, 14, 16], rows[22]["blocking_dependencies"]
    assert_equal [20], rows[21]["blocking_dependencies"]
    assert_equal (86..159).to_a, rows[85]["blocking_dependencies"]
    assert_equal (1..49).to_a, S.blocking_dependencies(rows[50]).sort
    assert_includes S.blocking_dependency_blockers(50, rows[50], @inputs[:resolution]["issues"], rows.keys),
                    'blocking dependency #7 is "partially_resolved", not resolved'
    assert_equal (8..11).to_a + (87..93).to_a, rows[94]["blocking_dependencies"]
    assert_equal (87..94).to_a + [110, 123, 125, 153], rows[95]["blocking_dependencies"]
    assert_equal (86..93).to_a + [94, 104], rows[125]["blocking_dependencies"]
    assert_equal (86..93).to_a + [95, 104], rows[159]["blocking_dependencies"]
    assert_equal (96..103).to_a, rows[159]["conditional_dependencies"]
  end

  def test_dependency_invalidation_reaches_ancestors_without_resetting_conditional_edges
    issues = [1, 2, 3, 4].map do |n|
      { "number" => n, "acceptance_criteria" => ["test"], "criterion_ids" => ["#{n}.C1"],
        "blocking_dependencies" => n < 3 ? [n + 1] : [], "conditional_dependencies" => [3] }
    end
    resolution = { "issues" => issues.to_h { |i| [i["number"].to_s, { "status" => "resolved" }] } }
    resolution["issues"]["3"]["status"] = "open"
    audit = { "issues" => issues.to_h { |i| [i["number"].to_s, {}] } }
    history = {}
    assert_equal [1, 2], I.invalidate_dependents(issues, resolution, audit, history)
    assert_equal "resolved", history["1"]["resolution"]["status"]
    assert_equal ["Unmet dependencies: #2"], history["1"]["reasons"]
    assert_equal "open", resolution["issues"]["1"]["status"]
    assert_equal "resolved", resolution["issues"]["4"]["status"]
    assert_empty I.invalidate_dependents(issues, resolution, audit, history)
  end

  def test_invalid_or_ambiguous_dependencies_abort_the_import
    assert_raises(I::Error) { S.declared_dependencies({ "title" => "example", "body" => "## 依存\nSYN-99" }, [], {}) }
    assert_raises(I::Error) { S.issue_references("#8–#2") }
    assert_raises(I::Error) { S.issue_references("#8–#200000000") }
    record = { "number" => 86, "title" => "[ML50-01]", "body" => "## 依存\nML50: LANG-Unknown" }
    assert_raises(I::Error) { S.declared_dependencies(record, [], {}) }
    assert_raises(I::Error) { S.dependency_aliases([record, record.merge("number" => 900)]) }
    @inputs[:snapshot]["pagination"]["complete"] = false
    assert_raises(I::Error) { I.build(**@inputs) }
  end

  def test_retargeting_an_epic_child_cannot_reuse_the_old_dependency
    body = "- [ ] #1 identical text\n  See #3–#5."
    old = S.parse_conditions(50, body)
    changed = S.parse_conditions(50, body.sub("#1", "#2"), known: old)
    assert_equal old.first["normalized_sha256"], changed.first["normalized_sha256"]
    assert_equal [1, 3, 4, 5], old.first["depends_on"]
    assert_equal [2, 3, 4, 5], changed.first["depends_on"]
  end
end
