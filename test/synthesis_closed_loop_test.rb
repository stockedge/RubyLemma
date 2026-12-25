# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/domain_synthesis"
require_relative "../lib/rails_formal/policy_expression_synthesizer"
require_relative "../lib/rails_formal/policy_witness_concretizer"
require_relative "fixtures/synthesis/neutral_policy"

# #59 R3/R5: a neutral business fixture, real Z3, a real Ruby implementation,
# a measured observation, and resynthesis. No expected label is written by the
# test into the observation; the result comes from calling the implementation.
class SynthesisClosedLoopTest < Minitest::Test
  Domains = RailsFormal::DomainSynthesis
  Synthesizer = RailsFormal::PolicyExpressionSynthesizer
  Concrete = RailsFormal::PolicyWitnessConcretizer
  Distinguisher = RailsFormal::PolicyExpressionDistinguisher
  PE = RailsFormal::PolicyExpression

  def setup
    skip "z3 is not installed" unless system(ENV["Z3_BIN"] || "z3", "--version", out: File::NULL, err: File::NULL)
  end

  def facts
    {
      "variables" => [{ "name" => "admin", "type" => "bool" }, { "name" => "active", "type" => "bool" }],
      "insufficient_observation_groups" => [],
      "rows" => [
        { "values" => { "admin" => "false", "active" => "true" }, "result" => false },
        { "values" => { "admin" => "true", "active" => "true" }, "result" => true }
      ]
    }
  end

  def pair
    {
      "policy" => "NeutralAdminPolicy", "predicate" => "allow?",
      "pair" => "admin vs admin and active",
      "left" => "admin", "right" => "admin and active"
    }
  end

  def atom_names(source)
    PE.atoms(PE.parse(source)).map { PE.to_quint(_1) }.sort
  end

  def smt_provider
    lambda do |current_facts, current_pair|
      Distinguisher.distinguish(
        current_facts, current_pair.fetch("left"), current_pair.fetch("right"), integer_domain: :full
      )
    end
  end

  def executor_for(implementation)
    lambda do |witness, _pair, plan: nil|
      admin = witness.fetch("admin")
      active = witness.fetch("active")
      result = implementation.allow?(admin:, active:)
      trace = {
        "module" => implementation.name,
        "implementation" => implementation::IMPLEMENTATION,
        "inputs" => { "admin" => admin, "active" => active },
        "result" => result
      }
      {
        "status" => "observed",
        "row_values" => { "admin" => admin.to_s, "active" => active.to_s },
        "result" => result,
        "trace" => trace,
        "implementation_digest" => implementation.digest
      }
    end
  end

  def run_loop(implementation, archive: nil, max_rounds: 2)
    Concrete::ResynthesisLoop.new(
      facts:, pairs: [pair], smt_provider:, executor: executor_for(implementation),
      archive:, known_defects: [],
      synthesizer: ->(current_facts) { Synthesizer.synthesize(current_facts, max_size: 4) }
    ).run(max_rounds:)
  end

  def test_real_z3_witness_is_executed_by_a_neutral_implementation_and_resynthesized
    Dir.mktmpdir do |directory|
      archive = Concrete::RegressionArchive.new(File.join(directory, "regressions"))
      report = run_loop(NeutralSynthesisFixture::AllowByAdmin, archive:)
      result = report.fetch("pairs").first

      assert_equal "real_counterexample", result.fetch("classification")
      assert_equal true, result.fetch("counterexample_claimed")
      assert_equal "counterexample_observed", result.fetch("stop_reason")
      assert_equal 1, result.fetch("rounds")
      attempt = result.fetch("attempts").first
      assert_equal({ "admin" => true, "active" => false }, attempt.fetch("witness"))
      assert_equal "observed", attempt.fetch("outcome")
      assert_equal true, attempt.fetch("judgement").fetch("distinguishes")
      assert_equal ["right"], attempt.fetch("judgement").fetch("falsified_expressions")
      refute_empty attempt.dig("digests", "smt_script_sha256").to_s
      assert_equal NeutralSynthesisFixture::AllowByAdmin.digest, attempt.dig("digests", "implementation_sha256")
      refute_empty attempt.dig("digests", "trace_sha256").to_s

      assert_equal "admin", result.fetch("expression")
      assert_equal "synthesized", result.dig("resynthesis", "status")
      assert_equal 3, report.fetch("observations").length
      assert_equal 3, report.fetch("observation_count")
      refute_empty report.fetch("observation_digest")
      assert_empty report.dig("stop", "unresolved_pairs")

      version_space = Domains::VersionSpace.new(
        expressions: ["admin", "admin and active"], rows: report.fetch("observations")
      ).analyze
      assert_includes version_space.fetch("inconsistent"), "admin and active"
      assert_equal ["admin"], version_space.fetch("minimal_candidates")
      assert_equal "unique_consistent_candidate", version_space.fetch("combined_status")

      saved = JSON.parse(File.read(Dir.glob(File.join(directory, "regressions", "*.json")).first))
      assert_equal NeutralSynthesisFixture::AllowByAdmin.digest, saved.fetch("implementation_digest")
      assert_equal true, saved.fetch("expected_result")
      assert_equal attempt.dig("digests", "trace_sha256"), saved.dig("digests", "trace_sha256")
    end
  end

  # #59 R4: changing the implementation changes the measured observation and the
  # resynthesis outcome, so the test is bound to the implementation rather than
  # to a manually supplied label.
  def test_changing_the_implementation_changes_the_measured_resynthesis
    admin_report = run_loop(NeutralSynthesisFixture::AllowByAdmin)
    and_report = run_loop(NeutralSynthesisFixture::AllowByAdminAndActive)
    admin_result = admin_report.fetch("pairs").first
    and_result = and_report.fetch("pairs").first

    assert_equal true, admin_result.dig("attempts", 0, "judgement").fetch("actual_result")
    assert_equal false, and_result.dig("attempts", 0, "judgement").fetch("actual_result")
    assert_equal "admin", admin_result.fetch("expression")
    assert_equal %w[active admin], atom_names(and_result.fetch("expression"))
    refute_equal admin_result.dig("attempts", 0, "digests", "implementation_sha256"),
                 and_result.dig("attempts", 0, "digests", "implementation_sha256")

    admin_space = Domains::VersionSpace.new(expressions: ["admin", "admin and active"], rows: admin_report.fetch("observations")).analyze
    and_space = Domains::VersionSpace.new(expressions: ["admin", "admin and active"], rows: and_report.fetch("observations")).analyze
    assert_includes admin_space.fetch("inconsistent"), "admin and active"
    assert_equal ["admin"], admin_space.fetch("minimal_candidates")
    assert_includes and_space.fetch("inconsistent"), "admin"
    assert_equal ["admin and active"], and_space.fetch("minimal_candidates")
  end

  def test_committed_closed_loop_evidence_is_bound_to_the_same_implementation
    path = File.expand_path("fixtures/synthesis/closed_loop_evidence.json", __dir__)
    document = JSON.parse(File.read(path))
    assert_equal "rails_formal_neutral_synthesis_loop_evidence", document.fetch("kind")
    attempt = document.dig("loop", "pairs", 0, "attempts", 0)
    assert_equal({ "admin" => true, "active" => false }, attempt.fetch("witness"))
    assert_equal NeutralSynthesisFixture::AllowByAdmin.digest, attempt.dig("digests", "implementation_sha256")
    assert_equal "real_counterexample", document.dig("loop", "pairs", 0, "classification")
    assert_equal "admin", document.dig("loop", "pairs", 0, "expression")
    assert_equal "unique_consistent_candidate", document.dig("version_space", "combined_status")
    refute_match(%r{[A-Za-z]:\\}, JSON.generate(document))
    refute_includes JSON.generate(document), "/home/"
  end
end
