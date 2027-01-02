# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/semantic_diff"
require_relative "../lib/rails_formal/policy_composition"

# Issue #57: model structural diff must consider added/removed/changed rows in
# states, transitions, and invariants, ignore unchanged rows for status, and
# keep structural differences separate from behavioral differences. Expected
# values are authored independently of SemanticDiff's implementation.
class Issue57SemanticDiffTest < Minitest::Test
  D = RailsFormal::SemanticDiff
  COMP = RailsFormal::PolicyComposition
  ROOT = File.expand_path("..", __dir__)

  CREATE = { "from" => "none", "to" => "pending", "operation" => "create" }.freeze
  APPROVE = { "from" => "pending", "to" => "approved", "operation" => "approve" }.freeze

  def test_pr_scope_never_infers_behavior_from_a_structural_comparison
    base = { "states" => ["none"], "transitions" => [], "invariants" => [] }
    head = base.merge("states" => %w[none pending], "transitions" => [CREATE])
    [D.pr_report(base, head), D.pr_report(base, head, diff: D.models(base, head)),
     D.pr_report(base, base)].each do |report|
      refute report.fetch("safe_merge_recommended")
      refute report.fetch("no_change_proven")
      refute report.fetch("semantic_change_observed")
      assert_equal false, report.dig("model_diff", "scope", "behavioral_change_evaluated")
      assert_includes D.to_markdown(report), "states, transitions, invariants"
    end
    assert_equal ["pending"], D.pr_report(base, head).dig("model_diff", "states", "added")
  end

  def test_invariant_only_structure_is_visible_in_the_pr
    report = D.pr_report({ "invariants" => [] }, { "invariants" => [{ "id" => "cap", "description" => "limit" }] })
    assert_equal ["cap"], report.dig("model_diff", "invariants", "added")
    assert_includes D.to_markdown(report), "cap"
    refute report.fetch("safe_merge_recommended")
  end

  def test_duplicate_state_or_invariant_ids_cannot_hide_changes
    %w[states invariants].each do |key|
      model = { key => [{ "id" => "same", "value" => 1 }, { "id" => "same", "value" => 2 }] }
      assert_raises(D::InvalidDiff) { D.models(model, model) }
    end
  end

  def test_original_identical_model_with_nonempty_transitions_is_unchanged
    model = {
      "states" => %w[none pending approved],
      "transitions" => [CREATE, APPROVE],
      "invariants" => [{ "id" => "within_balance", "description" => "used <= total" }]
    }

    report = D.models(model, model)

    assert_equal "no_structural_change", report.fetch("status")
    assert_equal 2, report.dig("transitions", "unchanged").length
    assert_empty report.dig("states", "added")
    assert_empty report.dig("states", "removed")
    assert_empty report.dig("states", "changed")
    assert_empty report.dig("transitions", "added")
    assert_empty report.dig("transitions", "removed")
    assert_empty report.dig("invariants", "added")
    assert_empty report.dig("invariants", "removed")
    assert_empty report.dig("invariants", "changed")
    assert_equal false, report.dig("scope", "structural_change")
    assert_equal false, report.dig("scope", "behavioral_change_evaluated")
  end

  def test_original_state_only_counterexample_is_reported_as_structural
    old_model = { "states" => %w[none], "transitions" => [], "invariants" => [] }
    new_model = { "states" => %w[none pending], "transitions" => [], "invariants" => [] }

    report = D.models(old_model, new_model)

    assert_equal "structure_changed", report.fetch("status")
    assert_equal ["pending"], report.dig("states", "added")
    assert_empty report.dig("states", "removed")
    assert_empty report.dig("states", "changed")
    assert_equal({ "added" => [], "removed" => [], "unchanged" => [] }, report.fetch("transitions"))
    assert_equal({ "added" => [], "removed" => [], "changed" => [] }, report.fetch("invariants"))
    assert_equal true, report.dig("scope", "structural_change")
  end

  def test_state_addition_removal_and_value_change_are_all_reported
    added = D.models(
      { "states" => %w[none pending], "transitions" => [CREATE], "invariants" => [] },
      { "states" => %w[none pending approved], "transitions" => [CREATE], "invariants" => [] }
    )
    assert_equal "structure_changed", added.fetch("status")
    assert_equal ["approved"], added.dig("states", "added")
    assert_empty added.dig("states", "removed")
    assert_empty added.dig("states", "changed")
    assert_equal [CREATE], added.dig("transitions", "unchanged")

    removed = D.models(
      { "states" => %w[none pending approved], "transitions" => [CREATE], "invariants" => [] },
      { "states" => %w[none pending], "transitions" => [CREATE], "invariants" => [] }
    )
    assert_equal "structure_changed", removed.fetch("status")
    assert_equal ["approved"], removed.dig("states", "removed")
    assert_empty removed.dig("states", "added")

    changed = D.models(
      { "states" => [{ "id" => "pending", "values" => { "used" => 0 } }],
        "transitions" => [CREATE], "invariants" => [] },
      { "states" => [{ "id" => "pending", "values" => { "used" => 1 } }],
        "transitions" => [CREATE], "invariants" => [] }
    )
    assert_equal "structure_changed", changed.fetch("status")
    assert_equal ["pending"], changed.dig("states", "changed")
    assert_empty changed.dig("states", "added")
    assert_empty changed.dig("states", "removed")
  end

  def test_object_state_without_id_is_compared_as_an_opaque_state_row
    old_model = { "states" => [{ "name" => "pending" }], "transitions" => [], "invariants" => [] }
    unchanged = D.models(old_model, old_model)
    assert_equal "no_structural_change", unchanged.fetch("status")

    new_model = { "states" => [{ "name" => "approved" }], "transitions" => [], "invariants" => [] }
    changed = D.models(old_model, new_model)
    assert_equal "structure_changed", changed.fetch("status")
    assert_equal [{ "name" => "approved" }], changed.dig("states", "added")
    assert_equal [{ "name" => "pending" }], changed.dig("states", "removed")
  end

  def test_transition_only_addition_removal_and_change_are_structural
    invariants = [{ "id" => "within_balance", "description" => "used <= total" }]
    old_model = { "states" => %w[none pending approved], "transitions" => [CREATE], "invariants" => invariants }
    new_model = { "states" => %w[none pending approved], "transitions" => [CREATE, APPROVE],
                  "invariants" => invariants }

    added = D.models(old_model, new_model)
    assert_equal "structure_changed", added.fetch("status")
    assert_equal [APPROVE], added.dig("transitions", "added")
    assert_empty added.dig("transitions", "removed")
    assert_equal [CREATE], added.dig("transitions", "unchanged")
    assert_empty added.dig("states", "added")
    assert_empty added.dig("invariants", "changed")

    removed = D.models(new_model, old_model)
    assert_equal "structure_changed", removed.fetch("status")
    assert_equal [APPROVE], removed.dig("transitions", "removed")
    assert_empty removed.dig("transitions", "added")

    modified = APPROVE.merge("to" => "rejected")
    changed = D.models(new_model, old_model.merge("transitions" => [CREATE, modified]))
    assert_equal "structure_changed", changed.fetch("status")
    assert_equal [modified], changed.dig("transitions", "added")
    assert_equal [APPROVE], changed.dig("transitions", "removed")
    assert_equal [CREATE], changed.dig("transitions", "unchanged")
    assert_empty changed.dig("states", "changed")
    assert_empty changed.dig("invariants", "changed")
  end

  def test_duplicate_transition_count_change_is_not_hidden_by_set_difference
    old_model = { "states" => %w[none pending], "transitions" => [CREATE, CREATE], "invariants" => [] }
    new_model = { "states" => %w[none pending], "transitions" => [CREATE], "invariants" => [] }

    report = D.models(old_model, new_model)

    assert_equal "structure_changed", report.fetch("status")
    assert_equal [CREATE], report.dig("transitions", "removed")
    assert_empty report.dig("transitions", "added")
    assert_equal [CREATE], report.dig("transitions", "unchanged")
  end

  def test_invariant_only_addition_removal_and_change_are_structural
    base = { "states" => %w[none pending], "transitions" => [CREATE],
             "invariants" => [{ "id" => "i1", "description" => "old" },
                              { "id" => "i2", "description" => "same" }] }
    changed_model = base.merge(
      "invariants" => [{ "id" => "i1", "description" => "new" },
                       { "id" => "i2", "description" => "same" }]
    )

    report = D.models(base, changed_model)

    assert_equal "structure_changed", report.fetch("status")
    assert_equal ["i1"], report.dig("invariants", "changed")
    assert_empty report.dig("states", "added")
    assert_empty report.dig("transitions", "added")
    assert_equal [CREATE], report.dig("transitions", "unchanged")
  end

  def test_report_scope_and_markdown_distinguish_structural_from_behavioral
    old_model = {
      "states" => %w[none pending],
      "transitions" => [CREATE],
      "invariants" => [{ "id" => "i1", "description" => "same" }]
    }
    new_model = {
      "states" => %w[none pending approved],
      "transitions" => [CREATE],
      "invariants" => [{ "id" => "i1", "description" => "same" }]
    }

    report = D.models(old_model, new_model)

    assert_equal %w[states transitions invariants], report.dig("scope", "compared_sections")
    assert_equal %w[added removed changed], report.dig("scope", "change_kinds")
    assert_equal true, report.dig("scope", "structural_change")
    assert_equal false, report.dig("scope", "behavioral_change_evaluated")
    limitations = report.fetch("limitations").join(" ")
    %w[added removed changed states transitions invariants behavioral].each do |word|
      assert_includes limitations, word
    end

    markdown = D.to_markdown(report)
    assert_includes markdown, "Comparison scope"
    assert_includes markdown, "State changes"
    assert_includes markdown, "Transition changes"
    assert_includes markdown, "Invariant changes"
    assert_includes markdown, "Structural change detected"
    assert_includes markdown, "Behavioral change evaluated"
    assert_includes markdown, "`false`"
    assert_includes markdown, "approved"
  end

  def test_model_comparison_contract_changes_are_not_reported_as_no_change
    base = {
      "states" => %w[pending approved], "transitions" => [CREATE], "invariants" => [],
      "semantics" => { "source_version" => "policy.v1", "target_version" => "runtime.v1" },
      "observation_map" => { "source" => ["ir.value"], "target" => ["runtime.value"],
                             "pairs" => [{ "source" => "ir.value", "target" => "runtime.value" }] }
    }

    unchanged = D.models(base, base)
    assert_equal "no_structural_change", unchanged.fetch("status")
    assert_equal false, unchanged.dig("scope", "comparison_contract_changed")
    assert_equal false, unchanged.dig("scope", "behavioral_change_evaluated")

    version_changed = D.models(base, base.merge(
      "semantics" => base.fetch("semantics").merge("target_version" => "runtime.v2")
    ))
    assert_equal "comparison_contract_changed", version_changed.fetch("status")
    assert_equal false, version_changed.dig("scope", "structural_change")
    assert_equal true, version_changed.dig("scope", "comparison_contract_changed")
    assert_equal true, version_changed.dig("comparison_contract", "semantics", "changed")
    assert_equal false, version_changed.dig("scope", "behavioral_change_evaluated")

    mapping_changed = D.models(base, base.merge(
      "observation_map" => base.fetch("observation_map").merge(
        "target" => %w[runtime.value runtime.definedness],
        "pairs" => [{ "source" => "ir.value", "target" => "runtime.value" },
                    { "source" => "ir.definedness", "target" => "runtime.definedness" }]
      )
    ))
    assert_equal "comparison_contract_changed", mapping_changed.fetch("status")
    assert_equal false, mapping_changed.dig("scope", "structural_change")
    assert_equal true, mapping_changed.dig("comparison_contract", "observation_map", "changed")
    markdown = D.to_markdown(mapping_changed)
    assert_includes markdown, "Comparison contract changed**: `true`"
    assert_includes markdown, "## Comparison contract"
    assert_includes markdown, "runtime.definedness"
  end

  def test_document_pr_cli_fails_on_contract_only_and_mixed_changes
    Dir.mktmpdir("issue57-document-pr-") do |dir|
      old_path = File.join(dir, "old.json")
      new_path = File.join(dir, "new.json")
      markdown_path = File.join(dir, "report.md")
      base = {
        "states" => %w[none pending], "transitions" => [CREATE], "invariants" => [],
        "semantics" => { "source_version" => "1" },
        "observation_map" => { "source" => ["ir.value"], "target" => ["runtime.value"] }
      }
      changed_contract = base.merge("semantics" => { "source_version" => "2" })
      mixed = changed_contract.merge("states" => %w[none pending approved])

      [[base, base, 0, "review_required_model_structure", "no_structural_change", false, false],
       [base, base.merge("states" => %w[none pending approved]), 0, "review_required_model_structure", "structure_changed", true, false],
       [base, changed_contract, 3, "review_required_model_structure", "comparison_contract_changed", false, true],
       [base, mixed, 3, "review_required_model_structure", "structure_changed", true, true]].each do |old_document, new_document, expected_exit,
                                                                                               expected_report_status, expected_model_status,
                                                                                               structural_change, contract_change|
        File.write(old_path, JSON.generate(old_document))
        File.write(new_path, JSON.generate(new_document))
        stdout, stderr, status = Open3.capture3(
          "C:/Ruby34-x64/bin/ruby.exe", "tools/semantic_diff.rb",
          "--old-document", old_path, "--new-document", new_path,
          "--pr-report", "--markdown", markdown_path,
          chdir: ROOT
        )
        assert_equal expected_exit, status.exitstatus, stderr
        report = JSON.parse(stdout)
        assert_equal expected_report_status, report.fetch("status")
        assert_equal expected_model_status, report.dig("model_diff", "status")
        assert_equal structural_change, report.dig("model_diff", "scope", "structural_change")
        assert_equal contract_change, report.dig("model_diff", "scope", "comparison_contract_changed")
        assert_equal false, report.dig("model_diff", "scope", "behavioral_change_evaluated")
        markdown = File.read(markdown_path, encoding: "UTF-8")
        assert_includes markdown, "Comparison contract changed**: `#{contract_change}`"
        assert_includes markdown, "## Comparison contract"
        assert_equal contract_change, report.dig("model_diff", "comparison_contract", "semantics", "changed")
        assert_equal "1", report.dig("model_diff", "comparison_contract", "semantics", "old", "source_version")
        assert_equal new_document.dig("semantics", "source_version"),
                     report.dig("model_diff", "comparison_contract", "semantics", "new", "source_version")
      end
    end
  end

  def test_behavioral_change_is_reported_separately_from_structural_model_diff
    old_model = {
      "states" => %w[pending approved],
      "transitions" => [],
      "invariants" => [],
      "operations" => [{ "id" => "approve", "from" => "pending", "to" => "approved",
                         "guard" => "role == \"admin\"", "updates" => { "used" => "used" } }]
    }
    new_model = {
      "states" => %w[pending approved],
      "transitions" => [],
      "invariants" => [],
      "operations" => [{ "id" => "approve", "from" => "pending", "to" => "approved",
                         "guard" => "role == \"member\"", "updates" => { "used" => "used" } }]
    }

    structural = D.models(old_model, new_model)
    assert_equal "no_structural_change", structural.fetch("status")

    behavioral = D.operations(old_model, new_model,
                              domains: { "role" => %w[admin member], "used" => [0, 1] })
    assert_equal "differences_found", behavioral.fetch("status")
    assert_equal true, behavioral.fetch("complete")
    changes = behavioral.fetch("differences").map { |row| row.fetch("change") }
    assert_includes changes, "allow_to_deny"
    assert_includes changes, "deny_to_allow"
  end

  def test_usap57_u1_observation_map_and_version_contracts_boundary
    path = COMP.build_path("not(not(a)) and b", types: { "a" => "bool", "b" => "bool" })
    accepted = COMP.check_document(path)
    assert_equal "accepted", accepted.fetch("status"), accepted.inspect
    assert_equal "equiv", accepted.fetch("relation_direction")
    assert_equal %w[policy_ir.bool.value policy_ir.bool.definedness],
                 accepted.dig("observation_map", "source")
    assert_equal %w[ruby_ast.bool.value ruby_ast.bool.definedness],
                 accepted.dig("observation_map", "target")

    stages = path.fetch("stages")
    assert_equal "rails.policy_expression.boolean.normalized.v1",
                 stages[0].dig("semantics", "target_version")
    assert_equal stages[0].dig("semantics", "target_version"),
                 stages[1].dig("semantics", "source_version")

    dropped_observation = {
      "source" => ["policy_ir_normalized.bool.value"],
      "target" => ["ruby_ast.bool.value"],
      "pairs" => [{ "source" => "policy_ir_normalized.bool.value", "target" => "ruby_ast.bool.value" }]
    }
    dropped = COMP.check_document(path.merge(
      "stages" => [stages[0], stages[1].merge("observation_map" => dropped_observation)]
    ))
    assert_equal "rejected", dropped.fetch("status"), dropped.inspect
    assert_equal "observation_dropped", dropped.fetch("reason")

    version_mismatch = COMP.check_document(path.merge(
      "stages" => [stages[0].merge(
        "semantics" => stages[0].fetch("semantics").merge("target_version" => "stale.v0")
      ), stages[1]]
    ))
    assert_equal "rejected", version_mismatch.fetch("status"), version_mismatch.inspect
    assert_equal "semantics_version_mismatch", version_mismatch.fetch("reason")
  end

  def test_cli_model_diff_reports_scope_and_rejects_incomplete_invocation
    Dir.mktmpdir("issue57-semantic-diff-") do |dir|
      old_path = File.join(dir, "old.json")
      new_path = File.join(dir, "new.json")
      markdown_path = File.join(dir, "report.md")
      File.write(old_path, JSON.generate(
        "states" => %w[none], "transitions" => [CREATE], "invariants" => []
      ))
      File.write(new_path, JSON.generate(
        "states" => %w[none pending], "transitions" => [CREATE], "invariants" => []
      ))

      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "tools/semantic_diff.rb",
        "--old-model", old_path, "--new-model", new_path, "--markdown", markdown_path,
        chdir: ROOT
      )
      assert_equal 0, status.exitstatus, stderr
      report = JSON.parse(stdout)
      assert_equal "structure_changed", report.fetch("status")
      assert_equal true, report.dig("scope", "structural_change")
      assert_equal false, report.dig("scope", "behavioral_change_evaluated")
      assert_equal ["pending"], report.dig("states", "added")
      markdown = File.read(markdown_path, encoding: "UTF-8")
      assert_includes markdown, "Comparison scope"
      assert_includes markdown, "State changes"
      assert_includes markdown, "Behavioral change evaluated"

      _stdout2, _stderr2, missing_status = Open3.capture3(
        RbConfig.ruby, "tools/semantic_diff.rb", "--old-model", old_path,
        chdir: ROOT
      )
      refute_equal 0, missing_status.exitstatus

      old_contract_path = File.join(dir, "old-contract.json")
      new_contract_path = File.join(dir, "new-contract.json")
      File.write(old_contract_path, JSON.generate(
        "states" => %w[none pending], "transitions" => [CREATE], "invariants" => [],
        "semantics" => { "target_version" => "model.v1" },
        "observation_map" => { "source" => ["ir.value"], "target" => ["runtime.value"] }
      ))
      File.write(new_contract_path, JSON.generate(
        "states" => %w[none pending], "transitions" => [CREATE], "invariants" => [],
        "semantics" => { "target_version" => "model.v2" },
        "observation_map" => { "source" => ["ir.value"], "target" => ["runtime.value", "runtime.definedness"] }
      ))
      contract_stdout, _contract_stderr, contract_status = Open3.capture3(
        RbConfig.ruby, "tools/semantic_diff.rb",
        "--old-model", old_contract_path, "--new-model", new_contract_path,
        "--markdown", markdown_path,
        chdir: ROOT
      )
      assert_equal 3, contract_status.exitstatus
      contract_report = JSON.parse(contract_stdout)
      assert_equal "comparison_contract_changed", contract_report.fetch("status")
      assert_equal false, contract_report.dig("scope", "structural_change")
      assert_equal true, contract_report.dig("scope", "comparison_contract_changed")
      assert_includes File.read(markdown_path, encoding: "UTF-8"), "Comparison contract"
    end
  end
end
