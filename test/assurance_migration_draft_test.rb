# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "support/assurance_snapshot"
require_relative "../tools/assurance_migration_draft"

class AssuranceMigrationDraftTest < Minitest::Test
  include AssuranceSnapshot
  D = RailsFormal::AssuranceMigrationDraft
  R = RailsFormal::AssuranceScopeReview
  A = RailsFormal::Assurance

  def setup
    @snapshot = R::S.catalog_file(File.join(R::ROOT, "github_issue_state.json"))
    @now = Time.iso8601(@snapshot.fetch("captured_at"))
    @review = JSON.parse(JSON.generate(R.build(@snapshot, :migration, now: @now)))
  end

  def draft
    D.build(@snapshot, @review, now: @now)
  end

  def test_issue_1_scope_reconciliation_preserves_history_without_preserving_claims
    result = draft
    previous = result.fetch("previous")
    candidate = result.fetch("candidate")
    old_issue = previous.fetch("issues.json").fetch("issues").find { |issue| issue.fetch("number") == 1 }
    source = @snapshot.fetch("issues").find { |issue| issue.fetch("number") == 1 }
    current_issue = candidate.fetch("issues").fetch("issues").find { |issue| issue.fetch("number") == 1 }
    old_resolution = previous.fetch("resolution.json").fetch("issues").fetch("1")
    current_resolution = candidate.fetch("resolution").fetch("issues").fetch("1")
    current_audit = candidate.fetch("audit_findings").fetch("issues").fetch("1")
    old_contracts = previous.fetch("criterion_contracts.json").fetch("criteria")
    current_contracts = candidate.fetch("criterion_contracts").fetch("criteria")
    pending = candidate.fetch("criterion_contracts").fetch("pending_contracts")

    assert_equal "I_kwDOWFSSGM8AAAABmZggEg@2026-12-14T09:38:34Z", source.fetch("revision")
    assert_equal "b4a19b6cc86a20f36c7e985b5564e64827d29aeb1f8388ed62ce1501915d78b3", source.fetch("body_sha256")
    assert_equal %w[1.C1 1.C2 1.C3 1.C4], old_issue.fetch("criterion_ids")
    assert_equal %w[1.C1 1.C2 1.C3 1.C4 1.U1 1.U2], current_issue.fetch("criterion_ids")
    assert_equal old_issue.fetch("acceptance_criteria"), current_issue.fetch("acceptance_criteria").first(4)
    assert_equal "partially_resolved", old_resolution.fetch("status")
    assert_equal %w[tested tested tested not_run], old_resolution.fetch("criteria")
    assert_equal 2, old_resolution.fetch("evidence").length
    old_issue.fetch("criterion_ids").each do |id|
      assert_equal old_contracts.fetch(id), current_contracts.fetch(id)
      refute pending.key?(id)
    end
    %w[1.U1 1.U2].each do |id|
      refute current_contracts.key?(id)
      assert_equal "requires_independent_contract", pending.fetch(id).fetch("status")
    end
    assert_equal "open", current_resolution.fetch("status")
    assert_equal ["not_run"], current_resolution.fetch("criteria").uniq
    assert_equal [[]] * 6, current_resolution.fetch("criterion_evidence")
    assert_empty current_resolution.fetch("evidence")
    assert_equal "partial", current_audit.fetch("verdict")
    assert_equal true, current_audit.fetch("review_pending")
    assert_equal current_issue.fetch("criterion_ids"), current_audit.fetch("required_to_close")
    assert_equal true, D.verify_scope_reconciliation!(@snapshot, previous, candidate)
    refute result.fetch("close_allowed")
  end

  def test_issue_1_scope_reconciliation_rejects_lost_unparsed_and_preserved_claims
    result = draft
    previous = result.fetch("previous")
    candidate = result.fetch("candidate")
    old_issue = previous.fetch("issues.json").fetch("issues").find { |issue| issue.fetch("number") == 1 }
    old_first_text = old_issue.fetch("acceptance_criteria").first

    lost = JSON.parse(JSON.generate(@snapshot))
    lost_record = lost.fetch("issues").find { |issue| issue.fetch("number") == 1 }
    lost_record["body"] = lost_record.fetch("body").lines.reject { |line| line.include?(old_first_text) }.join
    lost_record["body_sha256"] = R::S.body_sha256(lost_record.fetch("body"))
    error = assert_raises(R::S::InvalidSnapshot) do
      D.verify_scope_reconciliation!(lost, previous, candidate)
    end
    assert_includes error.message, "lost historical criteria"

    unparsed = JSON.parse(JSON.generate(@snapshot))
    unparsed_record = unparsed.fetch("issues").find { |issue| issue.fetch("number") == 1 }
    unparsed_record["body"] += "\n- [ ] unclassified scope requirement\n"
    unparsed_record["body_sha256"] = R::S.body_sha256(unparsed_record.fetch("body"))
    assert_raises(R::S::InvalidSnapshot) do
      D.verify_scope_reconciliation!(unparsed, previous, candidate)
    end

    claimed = JSON.parse(JSON.generate(candidate))
    claimed.fetch("resolution").fetch("issues")["1"] = JSON.parse(JSON.generate(
      previous.fetch("resolution.json").fetch("issues").fetch("1")
    ))
    error = assert_raises(R::S::InvalidSnapshot) do
      D.verify_scope_reconciliation!(@snapshot, previous, claimed)
    end
    assert_includes error.message, "retained historical completion or evidence"

    duplicated_snapshot = JSON.parse(JSON.generate(@snapshot))
    duplicated_snapshot.fetch("issues") << JSON.parse(JSON.generate(
      duplicated_snapshot.fetch("issues").find { |issue| issue.fetch("number") == 1 }
    ))
    error = assert_raises(R::S::InvalidSnapshot) do
      D.verify_scope_reconciliation!(duplicated_snapshot, previous, candidate)
    end
    assert_includes error.message, "duplicate issue numbers in snapshot"

    duplicated_candidate = JSON.parse(JSON.generate(candidate))
    duplicated_candidate.fetch("issues").fetch("issues") << JSON.parse(JSON.generate(
      duplicated_candidate.fetch("issues").fetch("issues").find { |issue| issue.fetch("number") == 1 }
    ))
    error = assert_raises(R::S::InvalidSnapshot) do
      D.verify_scope_reconciliation!(@snapshot, previous, duplicated_candidate)
    end
    assert_includes error.message, "duplicate issue numbers in candidate"

    orphan_contract = JSON.parse(JSON.generate(candidate))
    orphan_contract.fetch("criterion_contracts").fetch("pending_contracts")["999.C1"] = {
      "body_id" => "C1", "normalized_sha256" => "0" * 64, "depends_on" => [],
      "mandatory" => true, "status" => "requires_independent_contract"
    }
    error = assert_raises(R::S::InvalidSnapshot) do
      D.verify_scope_reconciliation!(@snapshot, previous, orphan_contract)
    end
    assert_includes error.message, "orphaned [\"999.C1\"]"

    orphan_decision = JSON.parse(JSON.generate(candidate))
    orphan_decision.fetch("resolution").fetch("issues")["999"] = {
      "status" => "open", "criteria" => [], "criterion_evidence" => [], "evidence" => []
    }
    error = assert_raises(R::S::InvalidSnapshot) do
      D.verify_scope_reconciliation!(@snapshot, previous, orphan_decision)
    end
    assert_includes error.message, "orphaned or missing decisions/audit findings"
  end

  def test_history_is_separate_and_all_decisions_are_reset
    catalog = R::S.catalog_file(File.join(R::ROOT, "issues.json"))
    @snapshot = historical_snapshot(File.expand_path("../audit/github-issues-2026-12-13.json", __dir__), catalog)
    @now = Time.iso8601(@snapshot.fetch("captured_at"))
    @review = JSON.parse(JSON.generate(R.build(@snapshot, :migration, now: @now)))
    result = draft
    refute result.fetch("close_allowed")
    assert_equal R.ledger_digests, result.fetch("ledger_sha256")
    result.fetch("previous").each do |name, doc|
      assert_equal R::S.catalog_file(File.join(R::ROOT, name)), doc
    end
    candidate = result.fetch("candidate")
    decisions = candidate.fetch("resolution").fetch("issues")
    assert_equal @snapshot.fetch("issues").size, decisions.size
    decisions.each_value do |entry|
      assert_equal "open", entry.fetch("status")
      assert_equal ["not_run"], entry.fetch("criteria").uniq
      assert_empty entry.fetch("evidence")
    end
    contracts = candidate.fetch("criterion_contracts")
    ids = @review.fetch("issues").flat_map { |row| row.fetch("contract_requests").keys }
    assert_equal ids.sort, contracts.fetch("pending_contracts").keys.sort
    assert_empty ids & contracts.fetch("criteria").keys
  end

  def test_source_ledger_history_is_record_hashed_and_round_trips_losslessly
    result = draft
    previous = result.fetch("previous")
    history = result.fetch("preserved_history")

    assert_equal D::LEDGER_FILES.sort, previous.keys.sort
    assert_equal D::HISTORY_KIND, history.fetch("kind")
    refute history.fetch("close_allowed")
    assert_equal result.fetch("checkout_head"), history.fetch("checkout_head")
    assert_equal result.fetch("snapshot_sha256"), history.fetch("snapshot_sha256")
    assert_equal result.fetch("ledger_sha256"), history.fetch("source_ledger_sha256")
    restored_bytes = D.restore_previous(result, expected_checkout_head: R.checkout_head)
    restored = restored_bytes.to_h { |name, bytes| [name, JSON.parse(bytes)] }
    assert_equal previous, restored

    previous.each do |name, document|
      assert_equal Digest::SHA256.hexdigest(JSON.generate(document)),
                   history.fetch("document_sha256").fetch(name)
      assert_equal Digest::SHA256.hexdigest(File.binread(File.join(R::ROOT, name))),
                   Digest::SHA256.hexdigest(restored_bytes.fetch(name))
    end
    previous.fetch("resolution.json").fetch("issues").each do |number, decision|
      assert_equal Digest::SHA256.hexdigest(JSON.generate(decision)),
                   history.dig("record_sha256", "resolution.json", "issues", number)
    end
    previous.fetch("criterion_contracts.json").fetch("criteria").each do |id, contract|
      assert_equal Digest::SHA256.hexdigest(JSON.generate(contract)),
                   history.dig("record_sha256", "criterion_contracts.json", "criteria", id)
    end

    source = previous.fetch("resolution.json").fetch("issues").fetch("17")
    restored_decision = restored.fetch("resolution.json").fetch("issues").fetch("17")
    assert_equal source.fetch("evidence"), restored_decision.fetch("evidence")
    signed = previous.fetch("criterion_contracts.json").fetch("changes").each_with_index.filter_map do |contract, index|
      [index, contract] if contract.key?("approved_by") || contract.key?("approval")
    end
    refute_empty signed
    restored_signed = restored.fetch("criterion_contracts.json").fetch("changes").select do |contract|
      contract.key?("approved_by") || contract.key?("approval")
    end
    assert_equal signed.map(&:last), restored_signed
    signed.each do |index, record|
      assert_equal Digest::SHA256.hexdigest(JSON.generate(record)),
                   history.dig("record_sha256", "criterion_contracts.json", "changes").fetch(index)
    end
  end

  def test_source_ledger_history_rejects_record_and_digest_corruption
    result = draft
    changed_record = JSON.parse(JSON.generate(result))
    changed_record.fetch("previous").fetch("resolution.json").fetch("issues").fetch("17").fetch("evidence").clear
    error = assert_raises(ArgumentError) do
      D.restore_previous(changed_record, expected_checkout_head: R.checkout_head)
    end
    assert_includes error.message, "digest mismatch"

    changed_record["preserved_history"] = D.history_manifest(
      changed_record.fetch("previous"), ledger_sha256: changed_record.fetch("ledger_sha256"),
      checkout_head: changed_record.fetch("checkout_head"), snapshot_sha256: changed_record.fetch("snapshot_sha256")
    )
    error = assert_raises(ArgumentError) do
      D.restore_previous(changed_record, expected_checkout_head: R.checkout_head)
    end
    assert_includes error.message, "source Git blob document mismatch"

    changed_manifest = JSON.parse(JSON.generate(result))
    changed_manifest.fetch("preserved_history").fetch("record_sha256").fetch("resolution.json").fetch("issues")["17"] = "0" * 64
    error = assert_raises(ArgumentError) do
      D.restore_previous(changed_manifest, expected_checkout_head: R.checkout_head)
    end
    assert_includes error.message, "digest mismatch"
    assert_raises(ArgumentError) do
      D.restore_previous(result, expected_checkout_head: "0" * 40)
    end
  end

  def test_restore_history_cli_recovers_exact_blobs_outside_repo_without_overwrite
    Dir.mktmpdir("assurance-history-") do |dir|
      draft_path = File.join(dir, "draft.json")
      output_dir = File.join(dir, "restored")
      Dir.mkdir(output_dir)
      result = draft
      D.write(draft_path, result)
      command = [RbConfig.ruby, File.expand_path("../tools/assurance_migration_draft.rb", __dir__),
                 "restore-history", draft_path, R.checkout_head, output_dir]
      stdout, stderr, status = Open3.capture3(*command)
      assert status.success?, stderr
      report = JSON.parse(stdout)
      assert_equal "restored_source_ledger_history", report.fetch("kind")
      refute report.fetch("close_allowed")
      recovered = {}
      D::LEDGER_FILES.each do |name|
        bytes = File.binread(File.join(output_dir, name))
        assert_equal File.binread(File.join(R::ROOT, name)), bytes
        assert_equal Digest::SHA256.hexdigest(bytes), report.fetch("files").fetch(name)
        recovered[name] = bytes
      end

      stdout, stderr, status = Open3.capture3(*command)
      refute status.success?
      assert_includes stderr, "history restore output already exists"
      D::LEDGER_FILES.each do |name|
        assert_equal recovered.fetch(name), File.binread(File.join(output_dir, name))
      end
      assert_equal "unapproved_migration_draft", JSON.parse(File.read(draft_path)).fetch("kind")
    end
  end

  def test_closed_issue_diagnostic_is_snapshot_bound_and_has_no_gate_credit
    result = draft
    candidate = result.fetch("candidate")
    diagnostic = result.fetch("closed_issue_reconciliation_diagnostics").find do |row|
      row.fetch("issue_number") == 47
    end
    refute_nil diagnostic
    source = @snapshot.fetch("issues").find { |row| row.fetch("number") == 47 }
    assert_equal({
      "repository_id" => @snapshot.fetch("repository_id"),
      "revision" => source.fetch("revision"),
      "state" => "CLOSED",
      "body_sha256" => source.fetch("body_sha256")
    }, diagnostic.fetch("source_snapshot"))
    assert_equal "snapshot_closed_candidate_not_resolved", diagnostic.fetch("reason")
    assert_equal "open", diagnostic.fetch("ledger_status")
    assert_equal 11, diagnostic.fetch("incomplete_criteria").length
    assert_equal ["not_run"], diagnostic.fetch("incomplete_criteria").map { |row| row.fetch("status") }.uniq
    assert_equal true, diagnostic.fetch("diagnostic_only")
    assert_equal true, diagnostic.fetch("review_required")
    assert_equal false, diagnostic.fetch("reviewed_exception_present")
    assert_equal false, diagnostic.fetch("approval_present")
    assert_equal "none", diagnostic.fetch("gate_effect")
    refute diagnostic.key?("closure_pending")
    refute diagnostic.key?("approval")
    refute diagnostic.key?("approved_by")

    decision = candidate.fetch("resolution").fetch("issues").fetch("47")
    assert_equal "open", decision.fetch("status")
    assert_equal ["not_run"], decision.fetch("criteria").uniq
    assert_empty decision.fetch("evidence")
    refute decision.key?("closure_pending")

    gate_snapshot = {
      "schema_version" => A::STATE_SNAPSHOT_SCHEMA_VERSION,
      "kind" => "rails_formal_github_issue_state_snapshot",
      "issues" => [{ "number" => 47, "state" => "CLOSED" }],
      "closed_issue_reconciliation_diagnostics" => [diagnostic]
    }
    issue = candidate.fetch("issues").fetch("issues").find { |row| row.fetch("number") == 47 }
    gate_error = assert_raises(A::InvalidAssurance) do
      A.validate_issue_state_tracking!([issue], { "47" => decision }, gate_snapshot)
    end
    assert_includes gate_error.message, "issue #47 is CLOSED on GitHub but the ledger says \"open\""

    open_snapshot = JSON.parse(JSON.generate(@snapshot))
    open_snapshot.fetch("issues").find { |row| row.fetch("number") == 47 }["state"] = "OPEN"
    open_issue_numbers = D.closed_issue_reconciliation_diagnostics(open_snapshot, candidate).map do |row|
      row.fetch("issue_number")
    end
    refute_includes open_issue_numbers, 47

    resolved_candidate = JSON.parse(JSON.generate(candidate))
    resolved_candidate.fetch("resolution").fetch("issues").fetch("47")["status"] = "resolved"
    resolved_issue_numbers = D.closed_issue_reconciliation_diagnostics(@snapshot, resolved_candidate).map do |row|
      row.fetch("issue_number")
    end
    refute_includes resolved_issue_numbers, 47
  end

  def test_reopened_17_and_expanded_84_make_unapproved_candidates_without_losing_history
    result = draft
    candidate = result.fetch("candidate")
    catalog = candidate.fetch("issues").fetch("issues").to_h { |row| [row.fetch("number"), row] }
    decisions = candidate.fetch("resolution").fetch("issues")
    pending = candidate.fetch("criterion_contracts").fetch("pending_contracts")
    previous_catalog = result.fetch("previous").fetch("issues.json").fetch("issues").to_h do |row|
      [row.fetch("number"), row]
    end
    previous_resolution = result.fetch("previous").fetch("resolution.json").fetch("issues")

    source_17 = @snapshot.fetch("issues").find { |row| row.fetch("number") == 17 }
    old_ids = previous_catalog.fetch(17).fetch("criterion_ids")
    expected_17 = %w[17.C1 17.C2 17.C3 17.C4 17.U1 17.U2 17.RF.17.C1]
    assert_equal %w[17.C1 17.C2 17.C3 17.C4], old_ids
    issue_17 = catalog.fetch(17)
    assert_equal expected_17, issue_17.fetch("criterion_ids")
    assert_equal source_17.fetch("title"), issue_17.fetch("title")
    assert_equal source_17.fetch("revision"), issue_17.dig("requirements", "issue_revision")
    assert_equal source_17.fetch("body_sha256"), issue_17.dig("requirements", "body_sha256")
    assert_equal "open", decisions.fetch("17").fetch("status")
    assert_equal ["not_run"], decisions.fetch("17").fetch("criteria").uniq
    assert_empty decisions.fetch("17").fetch("evidence")
    assert_equal "resolved", previous_resolution.fetch("17").fetch("status")
    assert_equal 8, previous_resolution.fetch("17").fetch("evidence").length
    %w[17.U1 17.U2 17.RF.17.C1].each do |id|
      assert_equal "requires_independent_contract", pending.fetch(id).fetch("status")
      refute candidate.fetch("criterion_contracts").fetch("criteria").key?(id)
    end

    expected_84 = D.runtime_ids(84)
    old_84_ids = previous_catalog.fetch(84).fetch("criterion_ids")
    assert_equal expected_84, catalog.fetch(84).fetch("criterion_ids")
    new_84_ids = expected_84 - old_84_ids
    assert_equal %w[84.U1 84.U2 84.DF.84.WG1 84.E18.84.1 84.G101 84.G102], new_84_ids
    new_84_ids.each do |id|
      assert_equal "requires_independent_contract", pending.fetch(id).fetch("status")
      refute candidate.fetch("criterion_contracts").fetch("criteria").key?(id)
    end
    assert_equal "open", decisions.fetch("84").fetch("status")
    assert_equal ["not_run"], decisions.fetch("84").fetch("criteria").uniq
    assert_empty decisions.fetch("84").fetch("evidence")
    assert_equal 3, previous_resolution.fetch("84").fetch("evidence").length
    refute result.fetch("close_allowed")
    refute candidate.fetch("import_review").fetch("close_allowed")
  end

  def test_reopened_17_missing_new_condition_is_rejected
    record = @snapshot.fetch("issues").find { |row| row.fetch("number") == 17 }
    record["body"] = record.fetch("body").lines.reject do |line|
      line.start_with?("- [ ] USAP.17.U2 ")
    end.join
    record["body_sha256"] = R::S.body_sha256(record.fetch("body"))
    @review = JSON.parse(JSON.generate(R.build(@snapshot, :migration, now: @now)))
    error = assert_raises(R::S::InvalidSnapshot) { draft }
    assert_includes error.message, "reopened issue #17: missing [\"17.U2\"]"
  end

  def test_migration_indexes_criterion_references_without_making_them_prerequisites
    issues = draft.fetch("candidate").fetch("issues").fetch("issues")
    portfolio = issues.find { |issue| issue.fetch("number") == 33 }
    assert_includes portfolio.fetch("dependencies"), "#176"
    refute_includes portfolio.fetch("blocking_dependencies"), 176
    issues.each do |issue|
      criteria = issue.fetch("requirements").fetch("criteria")
      references = criteria.flat_map { |criterion| criterion.fetch("depends_on") }
      numbers = references | issue.fetch("blocking_dependencies") | Array(issue["conditional_dependencies"])
      assert_equal numbers.sort.map { |n| "##{n}" }, issue.fetch("dependencies"), "issue ##{issue.fetch('number')}"
    end
  end

  def test_current_gate_depends_on_both_lanes_without_blocking_pilots
    candidate = draft.fetch("candidate")
    issues = candidate.fetch("issues").fetch("issues").to_h { |entry| [entry.fetch("number"), entry] }
    assert_equal (87..94).to_a + [110, 119, 123, 125, 137, 153], issues.fetch(95).fetch("blocking_dependencies")
    [119, 137].each do |number|
      pilot = issues.fetch(number)
      assert_equal (86..93).to_a + [104], pilot.fetch("blocking_dependencies")
      assert_equal (96..103).to_a, pilot.fetch("conditional_dependencies")
      refute_includes pilot.fetch("blocking_dependencies"), 95
    end
    refute candidate.fetch("import_review").fetch("close_allowed")
  end

  def test_rejects_lane_substitution_and_unrelated_pilots
    records = @snapshot.fetch("issues")
    index = R::S.dependency_aliases(records)
    gate = records.find { |r| r.fetch("number") == 95 }
    swapped = gate.fetch("body").sub("#119 #110 #125 #137", "#119 #110 #125 #153")
    refute_equal gate.fetch("body"), swapped
    assert_raises(R::S::InvalidSnapshot) do
      R::S.declared_dependencies(gate.merge("body" => swapped), [], index)
    end
    ["ML50: 02", "#119"].each do |token|
      malformed = gate.fetch("body").sub(token, token + " unknown")
      assert_raises(R::S::InvalidSnapshot) do
        R::S.declared_dependencies(gate.merge("body" => malformed), [], index)
      end
    end
    rust = records.find { |r| r.fetch("number") == 119 }
    ruby = records.find { |r| r.fetch("number") == 125 }
    assert_raises(R::S::InvalidSnapshot) do
      R::S.declared_dependencies(ruby.merge("body" => rust.fetch("body")), [], index)
    end
  end

  def test_reports_all_unsupported_declarations
    @snapshot.fetch("issues").each do |record|
      next unless [95, 119, 137].include?(record.fetch("number"))

      record["body"] = record.fetch("body").sub(/^(?:ML50: 02|#86).*$/) { |line| line + " unknown" }
      record["body_sha256"] = R::S.body_sha256(record.fetch("body"))
    end
    @review = JSON.parse(JSON.generate(R.build(@snapshot, :migration, now: @now)))
    error = assert_raises(R::S::InvalidSnapshot) { draft }
    assert_equal %w[95 119 137], error.message.scan(/^#(\d+):/).flatten
  end

  # W84.4: independent inventory of runtime design gates, including both exceptions.
  def test_runtime_design_gates_survive_migration_without_execution_credit
    candidate = draft.fetch("candidate")
    contracts = candidate.fetch("criterion_contracts")
    [84, 85, 95, 161, *(186..198)].each do |number|
      last = { 85 => 101, 186 => 103 }.fetch(number, 102)
      expected = (101..last).map { |suffix| "#{number}.G#{suffix}" }
      body = @snapshot.fetch("issues").find { |row| row.fetch("number") == number }.fetch("body")
      lines = body.scan(/^- \[[ xX]\] (\d+\.G\d{3,} [^\r\n]+)/).flatten
      assert_equal expected, lines.map { |line| line.split.first }
      issue = candidate.fetch("issues").fetch("issues").find { |row| row.fetch("number") == number }
      ids = issue.fetch("criterion_ids")
      assert_equal expected, ids.grep(/\.G\d{3,}\z/)
      requirements = issue.fetch("requirements")
      assert_equal R::S.body_sha256(body), requirements.fetch("body_sha256")
      criteria = requirements.fetch("criteria")
      assert_equal ids, criteria.map { |row| row.fetch("id") }
      decision = candidate.fetch("resolution").fetch("issues").fetch(number.to_s)
      lines.each do |line|
        id = line.split.first
        index = ids.index(id)
        gate = criteria.fetch(index)
        pending = contracts.fetch("pending_contracts").fetch(id)
        assert_equal "gate", gate.fetch("source")
        assert_equal true, gate.fetch("mandatory")
        assert_equal line.strip, gate.fetch("text")
        assert_equal Digest::SHA256.hexdigest(line.delete_prefix(id).strip), gate.fetch("normalized_sha256")
        assert_equal gate.fetch("normalized_sha256"), pending.fetch("normalized_sha256")
        assert_equal "requires_independent_contract", pending.fetch("status")
        refute contracts.fetch("criteria").key?(id)
        assert_equal "not_run", decision.fetch("criteria").fetch(index)
      end
      assert_empty decision.fetch("evidence")
    end
  end

  def test_recomputed_review_cannot_drop_runtime_design_gate
    record = @snapshot.fetch("issues").find { |issue| issue.fetch("number") == 191 }
    record["body"] = record.fetch("body").lines.reject { |line| line.start_with?("- [ ] 191.G102 ") }.join
    record["body_sha256"] = R::S.body_sha256(record.fetch("body"))
    @review = JSON.parse(JSON.generate(R.build(@snapshot, :migration, now: @now)))
    error = assert_raises(R::S::InvalidSnapshot) { draft }
    assert_includes error.message, "191.G102"
  end

  def test_runtime_inventory_checks_both_directions_and_current_content
    records = @snapshot.fetch("issues").to_h { |r| [r.fetch("number"), r] }
    candidate = draft.fetch("candidate")
    verify = -> { D.verify_runtime_inventory!(records, candidate) }
    assert_equal 245, D::RUNTIME_ISSUES.sum { |n| D.runtime_ids(n).size }
    target = candidate.fetch("issues").fetch("issues").find { |r| r.fetch("number") == 191 }
    ids = target.fetch("criterion_ids")
    ["191.G103", "191.G101", "192.G102"].each do |extra|
      ids << extra
      error = assert_raises(R::S::InvalidSnapshot, &verify)
      assert_includes error.message, extra
      ids.pop
    end
    requirements = target.fetch("requirements")
    criteria = requirements.fetch("criteria")
    removed = criteria.delete_at(0)
    error = assert_raises(R::S::InvalidSnapshot, &verify)
    assert_includes error.message, "191.C1"
    criteria.unshift(removed)
    digest = removed.fetch("normalized_sha256")
    removed["normalized_sha256"] = "0" * 64
    assert_raises(R::S::InvalidSnapshot, &verify)
    removed["normalized_sha256"] = digest
    record = records.fetch(191)
    record["body"] += "\n## W191.99 Additional plan\n"
    assert_raises(R::S::InvalidSnapshot, &verify)
    requirements["body_sha256"] = R::S.body_sha256(record.fetch("body"))
    verify.call
    assert_equal ids, D.runtime_ids(191)
    records.delete(85)
    assert_raises(R::S::InvalidSnapshot, &verify)
  end

  def test_runtime_design_gate_rejects_duplicate_and_foreign_ids_and_ignores_work_headings
    body = @snapshot.fetch("issues").find { |row| row.fetch("number") == 191 }.fetch("body")
    parse = ->(text) { R::S.parse_conditions(191, text).map { |row| row.fetch("id") } }
    ids = parse.call(body)
    assert_includes ids, "191.G102"
    assert_equal ids, parse.call(body + "\n## W191.99 Additional plan\n")
    assert_raises(R::S::InvalidSnapshot) do
      parse.call(body + "\n## W191.99 Additional plan\n- [ ] unknown requirement\n")
    end
    %w[191.G101 192.G102].each do |replacement|
      assert_raises(R::S::InvalidSnapshot) { parse.call(body.sub("191.G102", replacement)) }
    end
  end

  def test_priority_proposals_cover_only_pending_conditions
    plans = R::S.catalog_file(File.join(R::ROOT, "priority_contract_proposals.json"))
    assert_equal %w[close_allowed commands issues kind repository_id], plans.keys.sort
    assert_equal "contract_proposals", plans.fetch("kind")
    assert_equal false, plans.fetch("close_allowed")
    assert_equal @snapshot.fetch("repository_id"), plans.fetch("repository_id")
    assert_equal %w[33 36 95], plans.fetch("issues").keys.sort
    registry = draft.fetch("candidate").fetch("criterion_contracts")
    pending = registry.fetch("pending_contracts")
    acceptance_expectation_ids = %w[33.RF.33.C1 36.RF.36.C1 95.G101 95.G102]
    proposal_expectation_ids = plans.fetch("issues").values.flat_map do |row|
      row.fetch("criteria").filter_map { |id, contract| id if contract.key?("acceptance_expectation") }
    end
    assert_equal acceptance_expectation_ids.sort, proposal_expectation_ids.sort
    plans.fetch("issues").each do |number, issue|
      source = @review.fetch("issues").find { |row| row.fetch("number").to_s == number }
      assert_equal %w[body_sha256 criteria revision], issue.keys.sort
      %w[revision body_sha256].each { |field| assert_equal source.fetch(field), issue.fetch(field) }
      ids = pending.keys.select { |id| id.start_with?(number + ".") }
      assert_equal(number == "95" ? 20 : 4, ids.size)
      assert_equal ids.sort, issue.fetch("criteria").keys.sort
      issue.fetch("criteria").each do |id, plan|
        expected_keys = %w[checks expected_proposition negative_control remaining_work request]
        expected_keys << "evidence_requirements" if plan.key?("evidence_requirements")
        expected_keys << "acceptance_expectation" if acceptance_expectation_ids.include?(id)
        assert_equal expected_keys.sort, plan.keys.sort
        assert_equal pending.fetch(id), plan.fetch("request"), id
        assert_equal "requires_independent_contract", plan.dig("request", "status")
        refute registry.fetch("criteria").key?(id)
        %w[expected_proposition negative_control remaining_work].each { |key| refute_empty plan.fetch(key).strip, id }
        if plan.key?("evidence_requirements")
          refute_empty plan.fetch("evidence_requirements"), id
          plan.fetch("evidence_requirements").each { |requirement| refute_empty requirement.strip, id }
        end
        if plan.key?("acceptance_expectation")
          assert_kind_of Hash, plan.fetch("acceptance_expectation"), id
          refute_empty plan.fetch("acceptance_expectation"), id
        end
        refute_empty plan.fetch("checks")
        plan.fetch("checks").each do |path|
          check_path = if path == "rf36_real_rails_d11"
                         assert_equal "bundle exec ruby rails_example/test/active_record_request_test.rb",
                                      plans.fetch("commands").fetch(path)
                         "rails_example/test/active_record_request_test.rb"
                       elsif path.start_with?("test/")
                         path
                       else
                         runner, command_path = plans.fetch("commands").fetch(path).split
                         assert_includes %w[ruby bash], runner
                         command_path
                       end
          if path == "rf36_real_rails_d11"
            assert_equal "rails_example/test/active_record_request_test.rb", check_path
          else
            assert_match(%r{\Atest/[a-z0-9_]+_test\.rb\z}, check_path)
          end
          assert File.file?(File.expand_path("../#{check_path}", __dir__)), check_path
        end
      end
    end
  end

  def test_rails_proposals_match_the_snapshot_without_granting_execution_credit
    proposals = R::S.catalog_file(File.join(R::ROOT, "rails_contract_proposals.json"))
    assert_equal "contract_proposals", proposals.fetch("kind")
    assert_equal false, proposals.fetch("close_allowed")
    assert_equal @snapshot.fetch("repository_id"), proposals.fetch("repository_id")
    result = draft
    candidate = result.fetch("candidate")
    registry = candidate.fetch("criterion_contracts")
    commands = proposals.fetch("commands")
    catalog = R::S.catalog_file(File.join(R::ROOT, "issues.json"))
    missing = R::PARTIAL_58 - catalog.fetch("issues").map { |issue| issue.fetch("number") }
    assert_equal missing.sort, proposals.fetch("issues").keys.map { |key| Integer(key) }.sort
    assert_equal 216, proposals.fetch("issues").values.sum { |row| row.fetch("criteria").size }
    candidate_catalog = candidate.fetch("issues").fetch("issues")
    candidate_by_number = candidate_catalog.to_h { |issue| [issue.fetch("number"), issue] }
    assert_equal R::PARTIAL_58.sort, (candidate_by_number.keys & R::PARTIAL_58).sort
    assert_equal 29, missing.size
    missing.each do |number|
      issue = candidate_by_number.fetch(number)
      proposal = proposals.fetch("issues").fetch(number.to_s)
      source = @review.fetch("issues").find { |row| row.fetch("number") == number }
      assert_equal source.fetch("revision"), issue.dig("requirements", "issue_revision")
      assert_equal source.fetch("body_sha256"), issue.dig("requirements", "body_sha256")
      assert_equal proposal.fetch("criteria").keys.sort, issue.fetch("criterion_ids").sort
      decision = candidate.fetch("resolution").fetch("issues").fetch(number.to_s)
      assert_equal "open", decision.fetch("status")
      assert_equal ["not_run"], decision.fetch("criteria").uniq
      assert_empty decision.fetch("evidence")
    end
    assert_equal catalog, result.fetch("previous").fetch("issues.json")
    proposals.fetch("issues").each do |number, proposal|
      row = @review.fetch("issues").find { |issue| issue.fetch("number").to_s == number }
      assert_equal row.fetch("revision"), proposal.fetch("revision")
      assert_equal row.fetch("body_sha256"), proposal.fetch("body_sha256")
      criteria = proposal.fetch("criteria")
      expected = row.fetch("criteria").map { |c| c.fetch("id") }
      if %w[211 212].include?(number)
        original = (1..5).map { |i| "#{number}.C#{i}" } + ["#{number}.E18.#{number}.1"]
        assert_equal original.sort, expected.sort
      end
      assert_equal expected.sort, criteria.keys.sort
      criteria.each do |id, contract|
        pending = registry.fetch("pending_contracts").fetch(id)
        assert_equal "requires_independent_contract", pending.fetch("status")
        refute registry.fetch("criteria").key?(id)
        %w[body_id normalized_sha256].each { |key| assert_equal pending.fetch(key), contract.fetch(key) }
        %w[expected_proposition negative_control remaining_work].each do |key|
          refute_empty contract.fetch(key).strip, id
        end
        refute_empty contract.fetch("checks")
        contract.fetch("checks").each do |name|
          runner, path = commands.fetch(name).split
          assert_includes %w[ruby bash], runner
          assert File.file?(File.expand_path("../#{path}", __dir__)), path
        end
      end
      decision = candidate.fetch("resolution").fetch("issues").fetch(number)
      assert_equal ["not_run"] * expected.length, decision.fetch("criteria")
      assert_empty decision.fetch("evidence")
    end
  end

  def test_rejects_altered_review
    @review.fetch("issues").first["history"] = nil
    assert_raises(ArgumentError) { draft }
  end

  def test_output_is_exclusive
    Dir.mktmpdir do |dir|
      path = File.join(dir, "draft.json")
      D.write(path, { "original" => true })
      assert_raises(Errno::EEXIST) { D.write(path, {}) }
      assert JSON.parse(File.binread(path)).fetch("original")
    end
  end
end
