# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/policy_expression_atom_synthesis"

class PolicyExpressionAtomGovernanceTest < Minitest::Test
  E = RailsFormal::PolicyExpressionEvaluation
  S = RailsFormal::PolicyExpressionAtomSynthesis
  PE = RailsFormal::PolicyExpression
  SQL = "sql_orders_0a1b2c"

  def facts(rows, variables: nil)
    variables ||= {
      "actor_user_id" => "int", "owner_user_id" => "Set[int]", "#{SQL}_row_count" => "int"
    }
    { "variables" => variables.map { |name, type| { "name" => name, "type" => type } },
      "insufficient_observation_groups" => [],
      "rows" => rows.map do |values, result|
        { "example" => "fixture-row", "values" => values.transform_values(&:to_s), "result" => result }
      end }
  end

  def training_rows
    [
      [{ "actor_user_id" => 1, "owner_user_id" => "Set(1)", "#{SQL}_row_count" => 1 }, true],
      [{ "actor_user_id" => 2, "owner_user_id" => "Set(2)", "#{SQL}_row_count" => 1 }, true],
      [{ "actor_user_id" => 1, "owner_user_id" => "Set(2)", "#{SQL}_row_count" => 1 }, false],
      [{ "actor_user_id" => 2, "owner_user_id" => "Set(1)", "#{SQL}_row_count" => 1 }, false]
    ]
  end

  def holdout_rows
    [
      [{ "actor_user_id" => 7, "owner_user_id" => "Set(7)", "#{SQL}_row_count" => 1 }, true],
      [{ "actor_user_id" => 8, "owner_user_id" => "Set(7)", "#{SQL}_row_count" => 1 }, false]
    ]
  end

  def access(overrides = {})
    { "generation_used_holdout_labels" => false, "selection_used_holdout_labels" => false,
      "evaluation_used_holdout_labels" => true }.merge(overrides)
  end

  def manifest(training:, holdout:, access: self.access, trace_fields: [], entity_fields: [])
    E.build_manifest(training: training, holdout: holdout, seed: 21,
                     provenance: { "fixture" => "neutral split fixture" },
                     created_at: Time.iso8601("2026-12-10T00:00:00Z"),
                     trace_fields: trace_fields, entity_fields: entity_fields, access: access)
  end

  def test_manifest_records_seed_time_provenance_datasets_and_digests
    training = facts(training_rows)
    holdout = facts(holdout_rows)
    data = manifest(training: training, holdout: holdout)
    assert_equal "rails_formal_split_manifest", data.fetch("kind")
    assert_equal 21, data.fetch("seed")
    assert_equal "2026-12-10T00:00:00Z", data.fetch("created_at")
    assert_equal "neutral split fixture", data.dig("provenance", "fixture")
    assert_equal 4, data.dig("datasets", "training", "row_count")
    assert_equal 2, data.dig("datasets", "holdout", "row_count")
    assert_match(/\A[0-9a-f]{64}\z/, data.dig("datasets", "training", "sha256"))
  end

  def test_deep_copy_reordering_and_changed_row_ids_are_still_the_same_holdout
    training = facts(training_rows)
    copied = JSON.parse(JSON.generate(training))
    copied["rows"].reverse!
    copied["rows"].each_with_index { |row, index| row["example"] = "renamed-#{index}" }
    report = E.verify_split(training: training, holdout: copied, manifest: nil, access: access)
    assert_equal "leaked", report.fetch("status")
    assert_equal false, report.fetch("independent")
    assert(report.fetch("issues").any? { _1.include?("same dataset digest") || _1.include?("reuse") })
  end

  def test_same_trace_split_is_leaked_even_when_the_rows_differ
    training = facts(training_rows)
    training["rows"].each { |row| row["trace_id"] = "trace-1" }
    holdout = facts(holdout_rows)
    holdout["rows"].each { |row| row["trace_id"] = "trace-1" }
    data = manifest(training: training, holdout: holdout, trace_fields: ["trace_id"])
    report = E.verify_split(training: training, holdout: holdout, manifest: data,
                            trace_fields: ["trace_id"], access: access)
    assert_equal "leaked", report.fetch("status")
    assert(report.fetch("issues").any? { _1.include?("trace overlap") })
  end

  def test_same_entity_split_is_leaked_even_when_the_rows_differ
    training = facts(training_rows)
    training["rows"].each { |row| row["entity_id"] = "employee-1" }
    holdout = facts(holdout_rows)
    holdout["rows"].each { |row| row["entity_id"] = "employee-1" }
    data = manifest(training: training, holdout: holdout, entity_fields: ["entity_id"])
    report = E.verify_split(training: training, holdout: holdout, manifest: data,
                            entity_fields: ["entity_id"], access: access)
    assert_equal "leaked", report.fetch("status")
    assert(report.fetch("issues").any? { _1.include?("entity overlap") })
  end

  def test_empty_holdout_and_missing_manifest_are_incomplete_not_independent
    training = facts(training_rows)
    empty = { "variables" => training.fetch("variables"), "rows" => [] }
    report = E.verify_split(training: training, holdout: empty, manifest: nil, access: access)
    assert_equal "incomplete", report.fetch("status")
    assert_equal false, report.fetch("independent")
    assert_includes report.fetch("issues"), "holdout dataset is empty"
    assert_includes report.fetch("issues"), "split manifest was not fixed before generation"
  end

  def test_generation_or_selection_label_access_is_leaked
    training = facts(training_rows)
    holdout = facts(holdout_rows)
    data = manifest(training: training, holdout: holdout)
    leaked = E.verify_split(training: training, holdout: holdout, manifest: data,
                            access: access("selection_used_holdout_labels" => true))
    assert_equal "leaked", leaked.fetch("status")
    assert(leaked.fetch("issues").any? { _1.include?("selection/tuning") })
  end

  def test_manifest_digest_mismatch_and_missing_evaluation_access_are_incomplete
    training = facts(training_rows)
    holdout = facts(holdout_rows)
    data = manifest(training: training, holdout: holdout)
    changed = JSON.parse(JSON.generate(training))
    changed["rows"][0]["values"]["actor_user_id"] = "99"
    stale = E.verify_split(training: changed, holdout: holdout, manifest: data, access: access)
    assert_equal "incomplete", stale.fetch("status")
    assert(stale.fetch("issues").any? { _1.include?("digest does not match") })

    not_evaluated = E.verify_split(training: training, holdout: holdout, manifest: data,
                                   access: access("evaluation_used_holdout_labels" => false))
    assert_equal "incomplete", not_evaluated.fetch("status")
  end

  def test_a_bare_supported_intervention_is_self_reported_not_evidence
    report = E.verify_intervention_records({ "owner_user_id.contains(actor_user_id)" => { "status" => "supported" } })
    assert_equal "self_reported_supported", report.fetch("status")
    assert_equal "self_reported_supported", report.dig("atoms", "owner_user_id.contains(actor_user_id)", "verified_status")
  end

  def test_a_real_intervention_execution_and_artifact_is_accepted_and_tampering_is_detected
    Dir.mktmpdir do |root|
      record = E.record_intervention(
        atom: "owner_user_id.contains(actor_user_id)", command: [RbConfig.ruby, "-e", "exit 0"],
        root: root, run_id: "run-ok", provenance: { "runner" => "neutral-test" }
      )
      accepted = E.verify_intervention_records({ "owner_user_id.contains(actor_user_id)" => record }, root: root)
      assert_equal "supported", accepted.fetch("status")

      artifact = File.join(root, record.dig("evidence", "artifact", "path"))
      File.write(artifact, "tampered")
      tampered = E.verify_intervention_records({ "owner_user_id.contains(actor_user_id)" => record }, root: root)
      assert_equal "self_reported_supported", tampered.fetch("status")
      assert(tampered.fetch("issues").any? { _1.include?("digest is stale") })
    end
  end

  def test_comparison_marks_a_single_class_holdout_as_unverified_coverage
    training = facts(training_rows)
    holdout = facts([
      [{ "actor_user_id" => 7, "owner_user_id" => "Set(7)", "#{SQL}_row_count" => 1 }, true],
      [{ "actor_user_id" => 8, "owner_user_id" => "Set(7)", "#{SQL}_row_count" => 1 }, true]
    ])
    data = manifest(training: training, holdout: holdout)
    report = S.compare_with_holdout(
      training, [PE.parse("owner_user_id.contains(actor_user_id)")], holdout: holdout,
      split_manifest: data, access: access, seed: 21,
      llm_provenance: { "model" => "neutral-fixture-llm", "budget" => { "tokens" => 10 } }
    )
    assert_equal "unverified_holdout_coverage", report.fetch("status")
    assert_equal false, report.fetch("superiority_claimed")
    assert_equal "evaluated_unverified_single_class", report.dig("metrics", "mixed", "status")
  end

  def test_llm_request_contains_only_training_catalog_and_no_holdout_labels
    training = facts(training_rows)
    holdout = facts(holdout_rows)
    request = RailsFormal::PolicyExpressionAtomProposer.build_request(training)
    sent = JSON.generate(request)
    refute_includes sent, "\"result\""
    refute_includes sent, "actor_user_id\":\"7"
    refute_includes sent, "actor_user_id\":\"8"
    assert(sent.include?("actor_user_id"))
    refute(sent.include?(holdout.dig("rows", 0, "values", "actor_user_id")))
  end
end
