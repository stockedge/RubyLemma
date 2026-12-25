# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "json"
require "open3"

class AffineBoundsWorkflowTest < Minitest::Test
  CLI = File.expand_path("../tools/spec_workflow.rb", __dir__)

  def setup
    @dir = Dir.mktmpdir
    @state = File.join(@dir, "state.json")
  end

  def teardown
    FileUtils.remove_entry(@dir)
  end

  def cli(*args)
    out, err, status = Open3.capture3(RbConfig.ruby, CLI, *args, "--state", @state)
    assert status.success?, err
    JSON.parse(out)
  end

  def fit(*cases)
    rows = cases.map { |x, op, y| { input: [x], operator: op, output: y } }
    cli("generalize", "--domain", "affine_bounds", "--training-examples", rows.to_json)
  end

  def ask(x)
    cli("ask", "--input", [x].to_json)
  end

  def proof
    result = cli("subsumption", "--check")
    assert_equal "lean_checked", result["status"], result.inspect
    assert_includes result["lean_source"], "theorem agreement_complete"
  end

  def test_learns_unique_line_from_rspec_bounds_and_detects_mutant
    impl = File.join(@dir, "tariff.rb")
    File.write(impl, "class Tariff; def self.cost(n) = 4 * n - 3; end")
    spec = File.join(@dir, "tariff_spec.rb")
    File.write(spec, <<~SPEC)
      require_relative "tariff"
      RSpec.describe Tariff do
        it "sets the tariff" do
          expect(Tariff.cost(0)).to eq(-3)
          expect(Tariff.cost(3)).to be > 7
          expect(Tariff.cost(3)).to be <= 11
        end
      end
    SPEC
    cli("extract", "--spec", spec, "--class", "Tariff", "--method", "cost")
    assert_equal "bounds", cli("generalize")["domain"]
    assert_equal "unsupported", ask(10)["status"]
    doc = cli("generalize", "--domain", "affine_bounds")
    assert_equal [[4, -3]], doc["candidates"].map { |c| c["coefficients"] }
    assert_equal 37, ask(10)["answer"]
    assert_equal "underspecified", ask(10)["status"]
    assert_equal "unsupported", cli("ask", "--input", "[10]", "--question-kind", "point_observation")["status"]
    proof
    assert_equal "matched_on_probes", cli("correspond", "--impl-file", impl)["status"]
    File.write(impl, "class Tariff; def self.cost(n) = 4 * n - 3 + (n == 1 ? 1 : 0); end")
    assert_equal "counterexample", cli("correspond", "--impl-file", impl)["status"]
  end

  def test_underconstrained_lines_may_agree_on_one_point
    doc = fit([-3, "==", 11], [2, "!=", 6])
    assert_equal 2, doc["candidates"].size
    assert_nil ask(0)["answer"]
    assert_equal 11, ask(-3)["answer"]
    refute_equal [-3], cli("distinguish")["distinguishing_input"]
    proof
  end

  def test_generalize_evaluates_affine_bounds_on_runtime_holdout
    impl = File.join(@dir, "bounded_tariff.rb")
    File.write(impl, "class BoundedTariff; def self.cost(n) = 3 * n + 2; end")
    spec = File.join(@dir, "bounded_tariff_spec.rb")
    File.write(spec, <<~SPEC)
      require_relative "bounded_tariff"
      RSpec.describe BoundedTariff do
        it("zero") { expect(BoundedTariff.cost(0)).to eq(2) }
        it("one") { expect(BoundedTariff.cost(1)).to eq(5) }
        it("two") do
          expect(BoundedTariff.cost(2)).to be > 7
          expect(BoundedTariff.cost(2)).to be <= 8
        end
      end
    SPEC
    extracted = cli("extract", "--spec", spec, "--class", "BoundedTariff", "--method", "cost")
    assert_equal 4, extracted.dig("counts", "success")

    generated = cli("generalize", "--domain", "affine_bounds", "--holdout-ratio", "0.25")

    assert_equal "finite_holdout_examples_only", generated.dig("holdout_evaluation", "scope")
    refute_equal "unknown", generated.dig("holdout_evaluation", "status"), generated.dig("holdout_evaluation", "candidate_results").inspect
    assert generated.fetch("candidates").all? { |candidate| candidate["normative_approved"] == false }
  end

  def test_exclusions_and_constraints_at_distinct_inputs
    doc = fit([0, "==", 1], [-4, ">=", -15], [-4, "<=", -7], [1, "!=", 3], [2, "!=", 7])
    assert_equal [[4, 1]], doc["candidates"].map { |c| c["coefficients"] }
    assert_equal 401, ask(100)["answer"]
    proof
    bad = fit([0, "==", 0], [2, "==", 1])
    assert_equal "no_candidates_found", bad["status"]
    result = cli("subsumption", "--check")
    assert_equal "lean_infeasible", result["status"]
    assert_equal 0, result["checked_assertions"]
    assert_includes result["lean_source"], "theorem no_integer_affine_fit"
    assert_equal "unsupported", ask(1)["status"]
    assert_equal "contradictory_expectations", fit([2, "<", 0], [2, ">=", 0])["status"]
  end

  def test_unbounded_half_plane_cannot_freeze_intercept_or_slope
    fit([0, ">=", 3])
    [-100, 0, 100].each { |x| assert_nil ask(x)["answer"] }
    proof
  end
end
