# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require_relative "../tools/issue_evidence_inventory"

class IssueEvidenceInventoryTest < Minitest::Test
  def test_closed_test_needs_an_execution_and_all_transitive_inputs
    Dir.mktmpdir do |root|
      files = { "a.rb" => "require_relative('b')", "b.rb" => "require_relative 'c'", "c.rb" => "true" }
      files.each { |path, text| File.binwrite(File.join(root, path), text) }
      hashes = files.transform_values { |text| Digest::SHA256.hexdigest(text) }
      item = { "kind" => "test", "id" => "E1", "path" => "a.rb", "sha256" => hashes["a.rb"] }
      ledger = { "issues" => { "1" => { "status" => "resolved", "evidence" => [item] } } }
      snapshot = { "issues" => [{ "number" => 1, "state" => "CLOSED" }] }
      check = -> { IssueEvidenceInventory.inventory(snapshot, ledger, root).first[:problems] }
      assert_equal ["missing_execution:E1"], check.call
      item["execution"] = item.slice("path", "sha256").merge(
        "input" => "a.rb", "input_sha256" => hashes["a.rb"], "dependencies" => hashes.slice("b.rb")
      )
      assert_equal ["undeclared_dependency:E1:c.rb"], check.call
      item["execution"]["dependencies"]["c.rb"] = hashes["c.rb"]
      assert_empty check.call
      legacy = item.except("id", "execution")
      ledger["issues"]["1"]["evidence"] = [legacy, legacy.merge("path" => "b.rb", "sha256" => hashes["b.rb"])]
      assert_equal %w[missing_execution:evidence[0]:a.rb missing_execution:evidence[1]:b.rb], check.call
    end
  end

  def test_common_close_gate_is_mandatory_and_new_text_cannot_inherit_results
    body = "## 個別受入条件\n- [ ] First\n## 共通Closeゲート\n- [ ] Second\n"
    requirements = RailsFormal::AssuranceSync.requirement_set(86, body, revision: "old")
    assert_equal %w[86.C1 86.C2], requirements["criteria"].map { |c| c.fetch("id") }
    catalog_issue = { "requirements" => requirements, "number" => 86,
                      "acceptance_criteria" => %w[First Second], "criterion_ids" => %w[86.C1 86.C2] }
    entry = { "criteria" => %w[tested proved], "evidence" => [
      { "id" => "example", "supported_criteria" => %w[86.C1 86.C2] }
    ] }
    problems = []
    current = { "number" => 86, "body" => body.sub("Second", "Revised"), "revision" => "new" }
    rows = IssueEvidenceInventory.requirements(current, catalog_issue, entry, problems)
    assert_equal %w[stale_revision new_or_changed:86.C2], problems
    assert_equal "tested", rows.first[:recorded_status]
    assert_equal ["example"], rows.first[:evidence_ids]
    assert_nil rows.last[:recorded_status]
    assert_empty rows.last[:evidence_ids]
    assert_raises(RailsFormal::AssuranceSync::InvalidSnapshot) do
      RailsFormal::AssuranceSync.parse_conditions(86, body.sub("共通Closeゲート", "unclassified"))
    end
  end

  def test_closed_evidence_tracks_dependencies_without_promoting_hashes_to_proof
    Dir.mktmpdir do |root|
      File.binwrite(File.join(root, "a.rb"), "true\r\n")
      File.binwrite(File.join(root, "b.rb"), "true\n")
      sha = Digest::SHA256.hexdigest("true\n")
      execution = { "path" => "a.rb", "sha256" => sha, "input" => "a.rb", "input_sha256" => sha,
                    "dependencies" => { "b.rb" => sha } }
      item = { "path" => "a.rb", "sha256" => sha, "execution" => execution }
      ledger = { "issues" => { "1" => { "status" => "resolved", "evidence" => [item] } } }
      snapshot = { "issues" => [{ "number" => 1, "state" => "CLOSED" }] }
      check = -> { IssueEvidenceInventory.inventory(snapshot, ledger, root).first }
      assert_empty check.call[:problems]
      refute check.call[:closure_verified]
      File.binwrite(File.join(root, "b.rb"), "false\n")
      assert_equal ["missing_or_changed:b.rb"], check.call[:problems]
      File.delete(File.join(root, "b.rb"))
      assert_equal ["missing_or_changed:b.rb"], check.call[:problems]
      snapshot["issues"].first["state"] = "OPEN"
      assert_includes check.call[:problems], "state_mismatch"
    end
  end

  def test_untracked_issues_are_visible_in_both_states
    snapshot = { "issues" => %w[OPEN CLOSED].map.with_index { |state, i| { "number" => i, "state" => state } } }
    rows = IssueEvidenceInventory.inventory(snapshot, { "issues" => {} }, __dir__)
    assert_equal 2, rows.size
    rows.each { |row| assert_includes row[:problems], "missing_ledger_entry" }
    assert_includes rows.last[:problems], "state_mismatch"
  end
end
