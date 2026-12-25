# frozen_string_literal: true

require "digest"
require "minitest/autorun"
require "open3"
require_relative "ml50_test_helper"

class ML50CapabilityTest < Minitest::Test
  include ML50TestHelper

  def matrix(document = capabilities, observation_document = observations)
    RailsFormal::ML50.capability_matrix(
      document,
      snapshot: snapshot,
      observations: observation_document,
      root: root
    )
  end

  def test_matrix_covers_every_language_direction_and_feature
    result = matrix
    assert_equal 50, result.fetch("languages").length
    assert_equal 200, result.fetch("summary").fetch("capability_cells")
    assert_equal 0, result.fetch("summary").fetch("success_cells")
    assert_equal 200, result.fetch("summary").fetch("non_success_cells")
    assert_equal 200, result.fetch("summary").dig("by_kind", "blocked")
    refute result.fetch("summary").fetch("unsupported_or_unknown_counted_as_success")
    result.fetch("languages").each do |row|
      assert_equal 4, row.fetch("capabilities").length
      row.fetch("capabilities").each do |cell|
        refute cell.fetch("success")
        assert_equal "blocked", cell.fetch("evidence_kind")
      end
    end
  end

  def test_checked_in_matrix_is_generated_from_evidence_not_hand_edited
    checked_in = RailsFormal::ML50.load_json(File.join(root, "rails_formal/ml50/capability_matrix.json"))
    assert_equal matrix, checked_in
    assert_equal RailsFormal::ML50.file_sha256(File.join(root, "rails_formal/ml50/snapshot.json")),
                 checked_in.dig("generated_from", "snapshot_sha256")
  end

  def test_unsupported_and_unknown_are_not_success_kinds
    assert_empty RailsFormal::ML50::SUCCESS_KINDS & RailsFormal::ML50::NON_SUCCESS_KINDS
    RailsFormal::ML50::NON_SUCCESS_KINDS.each do |kind|
      refute_includes RailsFormal::ML50::SUCCESS_KINDS, kind
    end
  end

  def test_valid_evidence_backed_claim_promotes_exactly_one_cell
    document = capability_bundle("valid_parsed_claim")
    RailsFormal::ML50.validate_capabilities!(document, snapshot: snapshot, observations: observations, root: root)
    result = matrix(document)
    assert_equal 1, result.fetch("summary").fetch("success_cells")
    assert_equal 199, result.fetch("summary").fetch("non_success_cells")
    ruby = result.fetch("languages").find { |row| row.fetch("ml50_id") == "ML50-L16" }
    cell = ruby.fetch("capabilities").find { |item| item.fetch("direction") == "source_to_model" && item.fetch("feature") == "subset.integer_arithmetic" }
    assert cell.fetch("success")
    assert_equal "parsed", cell.fetch("evidence_kind")
    assert_equal ["EV-ML50-L16-S2M-PARSED"], cell.fetch("evidence_ids")
    other = ruby.fetch("capabilities").find { |item| item.fetch("direction") == "model_to_source" && item.fetch("feature") == "subset.integer_arithmetic" }
    refute other.fetch("success")
  end

  def test_matrix_does_not_bypass_claim_or_toolchain_validation
    document = capability_bundle("valid_parsed_claim")
    document.fetch("claims").first["kind"] = "unsupported"
    assert_raises(RailsFormal::ML50::InvalidCatalog) { matrix(document) }
    document = capability_bundle("valid_parsed_claim")
    document["evidence"].first["tool_version"] = "9.9.9"
    assert_raises(RailsFormal::ML50::InvalidCatalog) { matrix(document) }
    document = capability_bundle("valid_parsed_claim")
    document["evidence"].clear
    assert_raises(RailsFormal::ML50::InvalidCatalog) { matrix(document) }
  end

  def test_one_success_cannot_hide_unsupported_evidence_for_the_same_revision
    document = capability_bundle("valid_parsed_claim")
    records = document.fetch("evidence")
    records << records.first.merge("id" => "EV-ML50-L16-CONFLICT", "kind" => "unsupported", "status" => "unsupported")
    assert_invalid("conflicts with EV-ML50-L16-CONFLICT") { matrix(document) }
  end

  def test_evidence_fixture_is_reproducible_and_digest_matches
    artifact = File.join(root, "test/fixtures/ml50/evidence/parsed_trace.txt")
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, File.join(root, "test/fixtures/ml50/evidence/emit_parsed_trace.rb"))
    assert status.success?, stderr
    assert_equal File.binread(artifact), stdout
    assert_equal Digest::SHA256.hexdigest(stdout), RailsFormal::ML50.file_sha256(artifact)
  end

  def test_proved_claim_without_evidence_is_rejected
    document = capability_bundle("overclaim_proved")
    assert_invalid("references missing evidence") do
      RailsFormal::ML50.validate_capabilities!(document, snapshot: snapshot, observations: observations, root: root)
    end
  end

  def test_unknown_kind_cannot_be_claimed_as_success
    document = capability_bundle("overclaim_unknown")
    assert_invalid("non-success evidence kind unknown") do
      RailsFormal::ML50.validate_capabilities!(document, snapshot: snapshot, observations: observations, root: root)
    end
  end

  def test_claim_for_language_without_toolchain_fails_closed
    document = capability_bundle("missing_toolchain")
    assert_invalid("toolchain is not observed as available") do
      RailsFormal::ML50.validate_capabilities!(document, snapshot: snapshot, observations: observations, root: root)
    end
  end

  def test_missing_observations_fail_closed_for_success_claims
    document = capability_bundle("valid_parsed_claim")
    assert_invalid("toolchain is not observed as available") do
      RailsFormal::ML50.validate_capabilities!(document, snapshot: snapshot, observations: nil, root: root)
    end
  end

  def test_duplicate_claim_for_the_same_cell_is_rejected
    document = capability_bundle("valid_parsed_claim")
    document.fetch("claims") << deep_dup(document.fetch("claims").first)
    assert_invalid("duplicate ML50 capability claim") do
      RailsFormal::ML50.validate_capabilities!(document, snapshot: snapshot, observations: observations, root: root)
    end
  end

  def test_claim_with_wrong_evidence_kind_is_rejected
    document = capability_bundle("valid_parsed_claim")
    document.fetch("evidence").first["kind"] = "typed"
    assert_invalid("does not match its evidence record") do
      RailsFormal::ML50.validate_capabilities!(document, snapshot: snapshot, observations: observations, root: root)
    end
  end

  def test_stale_artifact_digest_is_rejected
    document = capability_bundle("valid_parsed_claim")
    document.fetch("evidence").first.fetch("artifact")["sha256"] = "0" * 64
    assert_invalid("artifact digest is stale") do
      RailsFormal::ML50.validate_capabilities!(document, snapshot: snapshot, observations: observations, root: root)
    end
  end

  def test_missing_artifact_is_rejected
    document = capability_bundle("valid_parsed_claim")
    document.fetch("evidence").first.fetch("artifact")["path"] = "test/fixtures/ml50/evidence/missing.txt"
    assert_invalid("artifact is missing") do
      RailsFormal::ML50.validate_capabilities!(document, snapshot: snapshot, observations: observations, root: root)
    end
  end

  def test_schema_rejects_evidence_kind_outside_the_enum
    document = capability_bundle("valid_parsed_claim")
    document.fetch("evidence").first["kind"] = "vibes"
    assert_invalid("JSON Schema") do
      RailsFormal::ML50.validate_capabilities!(document, snapshot: snapshot, observations: observations, root: root)
    end
  end

  def test_toolchain_observation_cannot_be_available_without_a_probe_or_version
    document = deep_dup(observations)
    ruby = document.fetch("languages").find { |entry| entry.fetch("ml50_id") == "ML50-L16" }
    ruby.fetch("probe")["exit_code"] = 1
    assert_invalid("needs a successful probe") do
      RailsFormal::ML50.validate_observations!(document, snapshot: snapshot, root: root)
    end
  end

  def test_quickstart_cannot_pass_without_available_toolchain
    document = deep_dup(observations)
    python = document.fetch("languages").find { |entry| entry.fetch("ml50_id") == "ML50-L01" }
    python.fetch("quickstart")["status"] = "passed"
    assert_invalid("without an available toolchain") do
      RailsFormal::ML50.validate_observations!(document, snapshot: snapshot, root: root)
    end
  end

  def test_quickstart_output_must_match_the_declared_stdout
    document = deep_dup(observations)
    ruby = document.fetch("languages").find { |entry| entry.fetch("ml50_id") == "ML50-L16" }
    ruby.fetch("quickstart")["stdout"] = "ML50_BAD\n"
    assert_invalid("output differs from its declaration") do
      RailsFormal::ML50.validate_observations!(document, snapshot: snapshot, root: root)
    end
  end
end
