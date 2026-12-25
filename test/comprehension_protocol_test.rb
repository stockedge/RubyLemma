# frozen_string_literal: true

require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/architecture"
require_relative "../lib/rails_formal/spec_views"

# #43 comprehension-study protocol and external-evidence gate. The study design
# is validated, but no human result is claimed here. A design-only protocol is
# external_required and a results-shaped file without provenance is
# insufficient_evidence even when the design gate is ready for analysis.
class ComprehensionProtocolTest < Minitest::Test
  A = RailsFormal::Architecture
  S = RailsFormal::SpecViews
  ROOT = File.expand_path("..", __dir__)
  PROTOCOL = File.join(ROOT, "test/fixtures/comprehension/protocol_v1.json")
  SYNTHETIC = File.join(ROOT, "test/fixtures/spec_views/comprehension_study.json")

  def study(path)
    JSON.parse(File.read(path, encoding: "utf-8"))
  end

  def gate(document)
    S::ComprehensionGate.new(document).evaluate
  end

  def test_protocol_only_study_stays_external
    document = study(PROTOCOL)
    design = gate(document)
    assert_equal "insufficient_evidence", design.fetch("status")
    assert(design.fetch("problems").any? { |problem| problem.include?("has no answers") })
    assert_equal "no comprehension claim", design.fetch("claims_allowed").first

    report = A.comprehension_evidence(document, gate_report: design, root: ROOT)
    assert_equal "external_required", report.fetch("status")
    assert_equal false, report.fetch("human_results_claimed")
    assert_equal ["no comprehension claim"], report.fetch("claims_allowed")
    assert_nil report.fetch("comparison")
    assert(report.fetch("problems").any? { |problem| problem.include?("protocol_only") })
  end

  def test_results_shaped_fixture_without_provenance_is_not_human_evidence
    document = study(SYNTHETIC)
    design = gate(document)
    # The design gate may accept the numbers; that is not human provenance.
    assert_includes %w[ready_for_analysis insufficient_evidence], design.fetch("status")

    report = A.comprehension_evidence(document, gate_report: design, root: ROOT)
    assert_equal "insufficient_evidence", report.fetch("status")
    assert_equal false, report.fetch("human_results_claimed")
    assert_equal ["no comprehension claim"], report.fetch("claims_allowed")
    assert(report.fetch("problems").any? { |problem| problem.include?("not a completed human study") })
  end

  def test_claimed_human_study_without_consent_or_artifact_is_rejected
    document = study(SYNTHETIC)
    document["provenance"] = {
      "kind" => "executed_human_study",
      "ethics_approval" => "IRB-neutral-001",
      "consent" => false
    }
    report = A.comprehension_evidence(document, gate_report: gate(document), root: ROOT)
    assert_equal "insufficient_evidence", report.fetch("status")
    assert(report.fetch("problems").any? { |problem| problem.include?("consent") })
    assert(report.fetch("problems").any? { |problem| problem.include?("raw response artifact") })
    assert_equal ["no comprehension claim"], report.fetch("claims_allowed")
  end

  def test_stale_raw_response_artifact_is_rejected
    document = study(SYNTHETIC)
    document["provenance"] = {
      "kind" => "executed_human_study",
      "ethics_approval" => "IRB-neutral-001",
      "consent" => true,
      "raw_responses" => { "path" => "test/fixtures/comprehension/protocol_v1.json", "sha256" => "0" * 64 }
    }
    report = A.comprehension_evidence(document, gate_report: gate(document), root: ROOT)
    assert_equal "insufficient_evidence", report.fetch("status")
    assert(report.fetch("problems").any? { |problem| problem.include?("stale") })
  end

  def test_proof_count_and_line_count_are_not_comprehension_metrics
    document = study(PROTOCOL)
    document["tasks"].first["metrics"] = { "proof_count" => 42 }
    design = gate(document)
    assert_equal "insufficient_evidence", design.fetch("status")
    assert(design.fetch("problems").any? { |problem| problem.include?("forbidden proof/line-count proxy") })
    report = A.comprehension_evidence(document, gate_report: design, root: ROOT)
    assert_equal "external_required", report.fetch("status")
    assert_equal ["no comprehension claim"], report.fetch("claims_allowed")
  end
end
