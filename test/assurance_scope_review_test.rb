# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../tools/assurance_scope_review"

class AssuranceScopeReviewTest < Minitest::Test
  R = RailsFormal::AssuranceScopeReview
  S = RailsFormal::AssuranceSync

  def setup
    @snapshot = S.catalog_file(File.join(R::ROOT, "github_issue_state.json"))
    @time = Time.iso8601(@snapshot.fetch("captured_at"))
  end

  def review(*ids)
    R.build(@snapshot, ids, now: @time)
  end

  def test_recheck_filters_by_dependency_even_with_cycles_and_shared_paths
    rows = { 33 => [[], [36]], 36 => [[33], [], [95]], 95 => [[33]], 41 => [[]] }.map do |n, deps|
      { number: n, criteria: deps.each_with_index.map do |parents, i|
        { id: "#{n}.#{i}", after: { "depends_on" => parents } }
      end }
    end
    rows.last[:criteria] << { id: "removed", after: nil }
    review = { issues: rows, snapshot_sha256: "pin", checkout_head: "head" }
    plan = R.recheck_plan(review, [33, 33])
    assert_equal %w[33.1 36.0 36.2 95.0], plan.fetch(:targets).keys
    assert_equal [95], plan[:targets]["36.2"]
    assert_equal "not_run", plan[:execution]
    refute plan[:close_allowed]
    assert_equal plan, R.recheck_plan(review.merge(issues: rows.reverse), [33])
    assert_empty R.recheck_plan(review, [41])[:targets]
    assert_raises(ArgumentError) { R.recheck_plan(review, [999]) }
    assert_raises(ArgumentError) { R.recheck_plan(review, []) }
  end

  def test_migration_review_separates_historical_evidence_and_current_obligations
    report = R.build(@snapshot, :migration, now: @time)
    refute report.fetch(:close_allowed)
    rows = report.fetch(:issues).to_h { |row| [row[:number], row] }
    assert_equal @snapshot["issues"].map { |r| r["number"] }.sort, rows.keys.sort
    assert_includes report.dig(:summary, :scope_changes), 33
    assert_includes report.dig(:summary, :unregistered_issues), 95
    assert_nil rows.fetch(95)[:history]
    assert_equal "criterion_changed", rows.dig(33, :contract_requests, "33.G5", "reason")
    assert_equal "contract_dependencies_differ", rows.dig(21, :contract_requests, "21.G4", "reason")
    assert_equal ["missing_contract"], rows.fetch(95)[:contract_requests].values.map { |r| r["reason"] }.uniq
    assert_equal rows.dig(33, :catalog_revision), rows.dig(33, :history, :catalog_revision)
    assert_equal report.dig(:summary, :contract_requests), report.dig(:summary, :contract_review_reasons).values.sum
    assert_match(/\A[0-9a-f]{40,64}\z/, report.fetch(:checkout_head))
    history = rows.fetch(33).fetch(:history)
    assert_equal "tested", history.fetch(:criteria).fetch("33.C1").fetch(:result)
    assert_equal 14, history[:criteria].size
    assert_equal 17, rows.fetch(33).fetch(:criteria).size
    refute_empty history.fetch(:evidence)
    assert_nil rows.fetch(5).dig(:history, :criteria, "5.C1", :evidence_indices)
    assert rows.values.all? { |row| row[:criteria].all? { |c| c[:execution] == "not_run" } }
    assert_match(/\A[0-9a-f]{64}\z/, report.fetch(:ledger_sha256).fetch("resolution.json"))
  end

  def test_migration_retains_removed_ids_only_in_history_and_diff
    record = @snapshot.fetch("issues").find { |i| i["number"] == 36 }
    record["body"] = "### RF36.W1 Description only"
    record["body_sha256"] = S.body_sha256(record["body"])
    row = R.build(@snapshot, :migration, now: @time)[:issues].find { |i| i[:number] == 36 }
    refute_empty row.fetch(:history).fetch(:criteria)
    assert_empty row.fetch(:contract_requests)
    assert_includes row.fetch(:review_reasons), "no_current_criteria"
  end

  def test_catalog_drift_is_visible_without_promoting_work_headings
    original = JSON.generate(@snapshot)
    report = review(33, 36)
    assert_equal original, JSON.generate(@snapshot)
    refute report.fetch(:close_allowed)
    assert_equal [33, 36], report.fetch(:issues).map { |i| i[:number] }
    report[:issues].each do |issue|
      n = issue.fetch(:number)
      assert_equal (1..3).map { |i| "RF#{n}.W#{i}" }, issue[:work].map { |w| w[:id] }
      assert_equal 17, issue[:criteria].size
      assert_equal 3, issue[:criteria].count { |c| c[:change] == "added" }
      assert_equal ["#{n}.#{n == 33 ? 'G5' : 'S1'}"], issue[:criteria].select { |c| c[:change] == "changed" }.map { |c| c[:id] }
      changed = issue[:criteria].find { |c| c[:change] == "changed" }
      refute_equal changed[:catalog_text], changed[:snapshot_text]
      assert_equal changed[:before]["normalized_sha256"], changed[:contract]["normalized_sha256"]
      assert issue[:criteria].all? { |c| c[:execution] == "not_run" }
      refute issue[:criteria].any? { |c| c[:id].include?(".W") }
    end
  end

  def test_unregistered_issue_has_no_execution_or_contract_credit
    item = review(95).fetch(:issues).first
    assert_nil item[:catalog_revision]
    assert_equal 8, item[:criteria].count { |c| c[:id].start_with?("95.DF.") }
    assert_includes item[:work].map { |w| w[:id] }, "W95.5"
    assert item[:criteria].all? { |c| c[:change] == "added" && c[:contract].nil? }
  end

  def test_local_evidence_distinguishes_missing_changed_and_unregistered
    assert_nil review(95)[:issues].first.fetch(:local_evidence)
    Dir.mktmpdir do |dir|
      names = %w[report input run dependency]
      names.each { |name| File.binwrite(File.join(dir, name), name) }
      hashes = names.to_h { |name| [name, Digest::SHA256.hexdigest(name)] }
      execution = { "path" => "run", "sha256" => hashes["run"], "input" => "input",
                    "input_sha256" => hashes["input"], "dependencies" => hashes.slice("dependency") }
      item = { "path" => "report", "sha256" => hashes["report"], "execution" => execution }
      entry = { "evidence" => [item, { "source" => "external" }], "criterion_evidence" => [[0], [0, 1]] }
      inspect_files = -> { R.local_evidence(entry, %w[33.A 33.B], {}, File.realpath(dir)) }
      assert_equal({ local_records: 1, external_records: 1, stale_files: [] }, inspect_files.call)
      File.binwrite(File.join(dir, "dependency"), "changed")
      File.delete(File.join(dir, "input"))
      stale = inspect_files.call.fetch(:stale_files).to_h { |row| [row.fetch("path"), row] }
      assert_equal %w[dependency input], stale.keys.sort
      assert_nil stale.fetch("input").fetch("actual")
      assert_equal hashes["dependency"], stale.dig("dependency", "expected")
      assert_equal Digest::SHA256.hexdigest("changed"), stale.dig("dependency", "actual")
      assert_equal %w[33.A 33.B], stale.dig("dependency", "criterion_ids")
    end
  end

  def test_removed_condition_preserves_old_hash_and_contract
    record = @snapshot.fetch("issues").find { |i| i["number"] == 36 }
    record["body"] = "### RF36.W1 Description only\nNo checkboxes"
    record["body_sha256"] = S.body_sha256(record["body"])
    rows = review(36)[:issues].first[:criteria]
    refute_empty rows
    assert rows.all? { |c| c[:change] == "removed" && c[:before] && !c[:after] && c[:contract] }
  end

  def test_review_groups_only_identical_execution_references_and_retains_unlinked_rows
    execution = { "path" => "runs/a.json", "sha256" => "a" * 64 }
    item = { "execution" => execution, "path" => "shared.rb" }
    ledger = { "33" => { "evidence" => [item, item.merge("execution" => execution.merge("sha256" => "b" * 64))] },
               "36" => { "evidence" => [item, { "path" => "shared.rb" }] } }
    stale = { "path" => "shared.rb", "criterion_ids" => ["33.C1"], "evidence_index" => 0 }
    issues = [
      { number: 33, local_evidence: { stale_files: [
        stale, stale.merge("path" => "helper.rb"), stale.merge("evidence_index" => 1)
      ] } },
      { number: 36, local_evidence: { stale_files: [
        stale.merge("criterion_ids" => ["36.C2"]), stale.merge("criterion_ids" => [], "evidence_index" => 1)
      ] } },
      { number: 95, local_evidence: nil }
    ]
    result = R.evidence_review(issues, ledger)
    first, changed = result.fetch(:executions)
    assert_equal 2, result.fetch(:executions).size
    assert_equal execution, first.fetch(:record)
    assert_equal "b" * 64, changed.dig(:record, "sha256")
    assert_equal [[33, 0], [36, 0]], first[:references].map { |r| r.values_at(:issue, :evidence_index) }
    assert_equal %w[helper.rb shared.rb], first[:references].first[:stale_paths]
    assert_equal ["36.C2"], first[:references].last[:criterion_ids]
    assert_equal [33, 1], changed[:references].first.values_at(:issue, :evidence_index)
    assert_equal [{ issue: 36, evidence_index: 1, criterion_ids: [], stale_paths: ["shared.rb"] }],
                 result.fetch(:without_execution)
  end

  def test_fences_and_nested_headings
    body = "### W-RF01.1 A\n~~~rb\n### W99.1 sample\n~~~\n#### Detail\nbody\n### GEN-09.W1 B\n### W123.B1 C"
    work = R.work_items(body)
    assert_equal %w[W-RF01.1 GEN-09.W1 W123.B1], work.map { |w| w[:id] }
    assert_equal [1, 7, 8], work.map { |w| w[:line] }
    refute_equal work.first[:sha256], R.work_items(body.sub("body", "edit")).first[:sha256]
    assert_equal work.last, R.work_items(body.sub("body", "edit")).last
  end

  def test_work_links_are_scoped_by_source_lines
    body = "### W95.1 A\nfirst\n#### W95.2 B\nsecond\n### Other\nthird\n### W95.1 Repeat"
    rows = [2, 4, 6, nil].map.with_index { |line, i| { id: i, snapshot_line: line } }
    work = R.work_items(body, rows)
    assert_equal [[0, 1], [1], []], work.map { |w| w.fetch(:criterion_ids) }
    assert_equal [1, 3, 7], work.map { |w| w[:line] }
  end

  def test_partial_review_keeps_unlinked_evidence_and_counts_shared_paths_once
    assert_equal 58, R::PARTIAL_58.uniq.size
    report = review(*R::PARTIAL_58)
    summary = report.fetch(:summary)
    assert_includes summary[:unregistered_issues], 55
    refute_includes summary[:unregistered_issues], 84
    expected = report[:issues].flat_map do |issue|
      (issue.dig(:local_evidence, :stale_files) || []).filter_map do |file|
        [issue[:number], file["evidence_index"]] if file["criterion_ids"].empty?
      end
    end
    assert_equal expected.uniq, summary[:unlinked_stale_records]
    issues = report[:issues]
    files = issues.flat_map { |i| i.dig(:local_evidence, :stale_files) || [] }
    assert_equal files.size, summary[:stale_file_occurrences]
    groups = report.fetch(:evidence_review)
    runs = groups.fetch(:executions)
    assert_equal runs.size, runs.map { |run| run.fetch(:record) }.uniq.size
    references = runs.flat_map { |run| run.fetch(:references) } + groups.fetch(:without_execution)
    observed = references.flat_map do |ref|
      ref[:stale_paths].map { |path| [ref[:issue], ref[:evidence_index], path] }
    end
    expected_paths = issues.flat_map do |issue|
      (issue.dig(:local_evidence, :stale_files) || []).map do |file|
        [issue[:number], file.fetch("evidence_index"), file.fetch("path")]
      end
    end
    assert_equal expected_paths.uniq.sort, observed.sort
    assert_equal files.map { |f| f["path"] }.uniq.size, summary[:distinct_stale_paths]
    assert_equal issues.sum { |i| i[:criteria].size }, summary[:criterion_changes].values.sum
    issues.each do |issue|
      linked = issue[:work].flat_map { |w| w[:criterion_ids] }.uniq
      current = issue[:criteria].select { |c| c[:after] }.map { |c| c[:id] }
      assert_equal (current - linked).sort, issue.fetch(:outside_work).sort
    end
  end

  def test_cli_reports_a_scope_change_without_creating_an_import
    Dir.mktmpdir do |dir|
      path = File.join(dir, "snapshot.json")
      @snapshot["captured_at"] = Time.now.utc.iso8601
      File.binwrite(path, JSON.generate(@snapshot))
      cli = File.expand_path("../tools/assurance_scope_review.rb", __dir__)
      out, err, code = Open3.capture3(RbConfig.ruby, cli, path, "33", "36", chdir: dir)
      assert code.success?, err
      result = JSON.parse(out)
      assert_equal S.snapshot_digest(@snapshot), result.fetch("snapshot_sha256")
      assert result.fetch("issues").all? { |issue| issue.fetch("local_evidence").key?("stale_files") }
      assert_equal [33, 36], result.fetch("issues").map { |i| i.fetch("number") }
      partial, err, code = Open3.capture3(RbConfig.ruby, cli, path, "--partial-58", chdir: dir)
      assert code.success?, err
      cohort = JSON.parse(partial)
      assert_equal R::PARTIAL_58, cohort.fetch("issues").map { |i| i.fetch("number") }
      head, status = Open3.capture2("git", "rev-parse", "HEAD", chdir: R::ROOT)
      assert status.success?
      [result, cohort].each do |report|
        assert_equal head.strip, report.fetch("checkout_head")
        assert_equal false, report.fetch("close_allowed")
        %w[issues.json resolution.json criterion_contracts.json audit_findings.json].each do |name|
          assert_equal Digest::SHA256.file(File.join(R::ROOT, name)).hexdigest, report.fetch("ledger_sha256").fetch(name)
        end
      end
      assert_equal ["snapshot.json"], Dir.children(dir)
      assert_equal @snapshot, JSON.parse(File.binread(path))
      out, _, code = Open3.capture3(RbConfig.ruby, cli, path, "33", "33", chdir: dir)
      assert_equal 2, code.exitstatus
      assert_empty out
    end
  end

  def test_selected_review_refuses_changed_checkout_or_ledger
    { checkout_head: "checkout", ledger_digests: "ledger" }.each do |method, label|
      reviewer = Object.new.extend(R)
      calls = 0
      reviewer.define_singleton_method(method) { calls += 1 }
      error = assert_raises(ArgumentError) { reviewer.send(:build, @snapshot, [33], now: @time) }
      assert_equal "#{label} changed during review", error.message
    end
  end

  def test_rejects_wrong_repository_stale_snapshot_and_missing_issue
    assert_raises(ArgumentError) { review(999_999) }
    assert_raises(ArgumentError) { R.build(@snapshot, [33], now: @time + 169 * 3600) }
    @snapshot["freshness"]["max_age_hours"] = 1
    assert_raises(ArgumentError) { R.build(@snapshot, [33], now: @time + 7200) }
    @snapshot["repository_id"] = "other"
    assert_raises(ArgumentError) { review(33) }
  end
end
