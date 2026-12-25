# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/integer_polynomial"

class IntegerPolynomialWorkflowTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  CLI = File.expand_path("../tools/spec_workflow.rb", __dir__)

  def run_cli(*args)
    out, err, status = Open3.capture3(RbConfig.ruby, CLI, *args, "--state", @state)
    assert status.success?, err
    JSON.parse(out)
  end

  def with_examples(rows, domain: nil)
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      @path = File.join(dir, "bill_test.rb")
      File.write(@path, <<~APP)
        require "minitest/autorun"
        class Billing
          def self.charge(units, weight)
            7 + 3 * units - 2 * weight + units * weight
          end
        end
        class BillTest < Minitest::Test
          def test_table
            #{rows.inspect}.each do |units, weight, charge|
              assert_equal charge, Billing.charge(units, weight)
            end
          end
        end
      APP
      args = ["extract", "--minitest", @path, "--class", "Billing", "--method", "charge"]
      args += ["--domain", domain] if domain
      run_cli(*args)
      yield run_cli("generalize")
    end
  end

  def test_recovers_cross_term_without_reading_implementation_or_loading_it_to_answer
    with_examples([[0, 0, 7], [1, 0, 10], [2, 0, 13], [0, 1, 5], [0, 2, 3], [1, 1, 9]]) do |result|
      assert_equal "polynomial", result["domain"]
      assert_equal "candidates_generated", result["status"]
      assert_equal 1, result["candidates"].size
      assert_equal 0, result["free_parameters"]
      assert_equal 6, result.fetch("training_examples_checked").size
      candidate = result["candidates"].first
      assert_equal false, candidate["normative_approved"]
      assert_equal 6, candidate["evidence_ids"].uniq.size
      answer = run_cli("ask", "--input", "[4,5]")
      assert_equal "underspecified", answer["status"]
      assert_equal 29, answer["answer"]
      assert_equal "unsupported", run_cli("ask", "--input", "[4,5]", "--question-kind", "current_implementation")["status"]
      assert_equal "unsupported", run_cli("ask", "--input", "[4]")["status"]
      assert_equal "unsupported", run_cli("ask", "--input", "[4,5.0]")["status"]
      assert_equal "no_candidates_to_distinguish", run_cli("distinguish")["status"]
      assert_equal 6, run_cli("view").fetch("rows").size
      proof = run_cli("subsumption", "--check")
      assert_equal "lean_checked", proof["status"]
      assert_equal 6, proof.fetch("checked_assertions")
      assert_includes proof.fetch("lean_source"), "theorem candidate_0_row_5"
      assert_equal "observed_for_this_input_only", run_cli("ask", "--question-kind", "point_observation", "--input", "[1,1]")["status"]
      File.write(@path, "raise 'must not run'")
      assert_equal "evidence_stale", run_cli("ask", "--input", "[4,5]")["status"]
      assert_equal "evidence_stale", run_cli("subsumption", "--check")["status"]
      assert_equal "evidence_stale", run_cli("distinguish")["status"]
      File.delete(@path)
      assert_equal false, run_cli("reverify")["fresh"]
    end
  end

  def test_finds_disagreement_off_the_observed_axes
    with_examples([[0, 0, 7], [1, 0, 10], [2, 0, 13], [0, 1, 5], [0, 2, 3]]) do |result|
      assert_equal 1, result["free_parameters"]
      assert_equal "ambiguous", result.dig("ambiguity", "status")
      assert_kind_of Array, result.dig("ambiguity", "witness_input")
      proof = run_cli("subsumption", "--check")
      assert_equal "lean_checked", proof["status"]
      assert_equal 10, proof.fetch("checked_assertions")
      assert_includes proof["lean_source"], "theorem candidates_differ"
      assert_includes proof["lean_source"], "theorem family_row_4 (p1 : Int)"
      assert_includes proof.dig("lean", "stdout"), "family_row_4"
      witness = run_cli("distinguish")
      assert_equal "distinguishing_input_found", witness["status"]
      x, y = witness.fetch("distinguishing_input")
      refute_equal 0, x * y
      refute_equal witness["output_a"], witness["output_b"]
      answer = run_cli("ask", "--input", [x, y].to_json)
      assert_nil answer["answer"]
      assert_equal 2, answer["candidate_outputs"].map { |c| c["output"] }.uniq.size
      assert_equal "ambiguous", answer.dig("candidate_ambiguity", "status")
      assert_kind_of Array, answer.dig("candidate_ambiguity", "witness_input")
      agreed = run_cli("ask", "--input", "[4,0]")
      assert_equal "underspecified", agreed.fetch("status")
      assert_nil agreed.fetch("answer")
      assert_equal "ambiguous", agreed.dig("candidate_ambiguity", "status")
    end
  end

  def test_distinguishes_every_pair_in_multi_candidate_version_space_and_proves_each_witness
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      examples = [{ "input" => [0, 0, 0], "output" => 7, "polarity" => "to", "evidence_id" => "one-row" }]
      generated = run_cli("generalize", "--domain", "polynomial", "--training-examples", examples.to_json)
      assert_equal "candidates_generated", generated.fetch("status")
      assert_equal 10, generated.fetch("candidates").length

      distinction = run_cli("distinguish")
      assert_equal "distinguishing_input_found", distinction.fetch("status")
      assert_equal 45, distinction.dig("pairwise_search", "candidate_pair_count")
      assert_equal 45, distinction.fetch("pair_results").length
      distinction.fetch("pair_results").each do |pair|
        refute_equal pair.fetch("output_a"), pair.fetch("output_b")
      end

      proof = run_cli("subsumption", "--check")
      assert_equal "lean_checked", proof.fetch("status"), proof.inspect
      assert_includes proof.fetch("lean_source"), "theorem candidates_8_9_differ"
      assert_includes proof.dig("lean", "stdout"), "candidates_8_9_differ"
      assert_equal 45, proof.fetch("checked_pairwise_distinctions")
    end
  end

  def test_refuses_non_affine_data_in_affine_mode
    with_examples([[0, 0, 7], [1, 0, 10], [0, 1, 5], [1, 1, 9]], domain: "affine") do |result|
      assert_equal "affine", result["domain"]
      assert_equal "unsupported", run_cli("subsumption", "--check")["status"]
      assert_equal "no_candidates_found", result["status"]
      assert_empty result["candidates"]
      assert_equal "unsupported", run_cli("ask", "--input", "[4,5]")["status"]
    end
  end
  def test_exact_integer_fit_and_inconsistent_examples
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      examples = [{ input: [0], output: 0 }, { input: [2], output: 1 }]
      args = ["generalize", "--domain", "affine", "--training-examples"]
      assert_equal "no_candidates_found", run_cli(*args, examples.to_json)["status"]
      examples << { input: [2], output: 2 }
      assert_equal "contradictory_expectations", run_cli(*args, examples.to_json)["status"]
      assert_equal "contradictory", run_cli("ask", "--input", "[2]")["status"]
      assert_equal "missing_example", run_cli(*args, "[]")["status"]
      assert_equal "unsupported", run_cli("ask", "--input", "[2]")["status"]
    end
  end

  def test_correspond_checks_transpiled_lean_against_implementation_on_new_inputs
    with_examples([[0, 0, 7], [1, 0, 10], [2, 0, 13], [0, 1, 5], [0, 2, 3], [1, 1, 9]]) do
      implementation = File.join(File.dirname(@state), "billing.rb")
      File.write(implementation, <<~APP)
        class Billing
          def self.charge(x, y) = 7 + 3*x - 2*y + x*y
        end
      APP
      args = ["correspond", "--impl-file", implementation, "--seed", "159", "--trials", "20"]
      doc = run_cli(*args)
      assert_equal "matched_on_probes", doc["status"], doc.inspect
      assert_operator doc.fetch("checked_inputs"), :>=, 26
      assert_equal false, doc["impl_correspondence_verified"]
      assert_match(/\A[0-9a-f]{64}\z/, doc.fetch("generated_ruby_sha256"))
      assert_equal "unsupported", run_cli("ask", "--question-kind", "current_implementation", "--input", "[4,5]")["status"]
      File.write(implementation, File.read(implementation).sub(" + x*y", " + x*y + (x < 0 ? 1 : 0)"))
      changed = run_cli(*args)
      assert_equal "counterexample", changed["status"]
      witness = changed.fetch("counterexample")
      assert_operator witness["input"][0], :<, 0
      assert_equal witness["expected"] + 1, witness["observed"]
    end
  end

  def test_explicit_examples_have_no_observation_or_fixture_provenance
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      rows = [[-1, 1], [0, 0], [1, 0]].map { |x, y| { input: [x], output: y } }
      result = run_cli("generalize", "--domain", "polynomial", "--training-examples", rows.to_json)
      assert_nil result["target"]
      assert_equal "unsupported", run_cli("ask", "--input", "[-1]", "--question-kind", "point_observation")["status"]
      assert_equal 6, run_cli("ask", "--input", "[-3]")["answer"]
      assert_equal "lean_checked", run_cli("subsumption", "--check")["status"]
      File.write(File.join(dir, "curve.rb"), "class Curve; def self.f(n) = n * (n - 1) / 2; end")
      replay = run_cli("correspond", "--impl-file", File.join(dir, "curve.rb"), "--impl-class", "Curve", "--impl-method", "f")
      assert_equal "matched_on_probes", replay["status"], replay.inspect
    end
  end

  def test_rspec_integer_equality_does_not_certify_a_float_as_an_integer
    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      path = File.join(dir, "float_spec.rb")
      File.write(path, <<~SPEC)
        class Cost
          def self.total(x) = x.to_f
        end
        RSpec.describe Cost do
          it "permits numeric equality" do
            expect(Cost.total(3)).to eq(3)
          end
        end
      SPEC
      run_cli("extract", "--spec", path, "--class", "Cost", "--method", "total")
      assert_equal "unsupported_input", run_cli("generalize")["status"]
      assert_equal "unsupported", run_cli("ask", "--input", "[3]", "--question-kind", "point_observation")["status"]
    end
  end

  def test_randomized_recovery_on_independent_points_and_negative_inputs
    random = Random.new(47)
    poly = RailsFormal::IntegerPolynomial
    30.times do
      a, b, c, d, e, f = Array.new(6) { random.rand(-7..7) }
      oracle = ->(x, y) { a + b*x + c*y + d*x*x + e*x*y + f*y*(y-1)/2 }
      points = [[0, 0], [3, 0], [-2, 0], [0, -3], [0, 2], [-2, 4]].shuffle(random: random)
      examples = points.map.with_index do |point, i|
        { "input" => point, "output" => oracle.call(*point), "polarity" => "to", "evidence_id" => i.to_s }
      end
      result = poly.synthesize(examples, "polynomial", {})
      assert_equal 0, result["free_parameters"]
      evaluator = poly.evaluators(result).first.fetch("eval")
      10.times do
        point = Array.new(2) { random.rand(-100..100) }
        assert_equal oracle.call(*point), evaluator.call(point)
      end
      partial = poly.synthesize(examples.take(3), "polynomial", {})
      parameterization = partial.fetch("parameterization")
      assert_equal "integer_affine_lattice", parameterization.fetch("kind")
      assert_equal "all_integers", parameterization.fetch("parameter_domain")
      assert_equal "not_proved", parameterization.fetch("completeness_proof_status")
      parameters = Array.new(partial.fetch("free_parameters")) { random.rand(-5..5) }
      examples.take(3).each do |row|
        assert_equal row.fetch("output"), poly.evaluate_parameterized(partial, row.fetch("input"), parameters)
      end
      poly.evaluators(partial).each do |candidate|
        points.take(3).each { |point| assert_equal oracle.call(*point), candidate["eval"].call(point) }
      end
      assert_raises(ArgumentError) { poly.evaluate_parameterized(partial, points.first, parameters + [0]) }
      forged_family = JSON.parse(JSON.generate(partial))
      forged_family.dig("parameterization", "origin_coefficients")[0] += 1
      assert_raises(ArgumentError) { poly.evaluate_parameterized(forged_family, points.first, parameters) }
      refute_equal poly.distinguish(partial)["output_a"], poly.distinguish(partial)["output_b"]
    end
  end

  def test_unknown_domain_is_rejected_instead_of_being_treated_as_affine
    poly = RailsFormal::IntegerPolynomial
    rows = [{ "input" => [2, 3], "output" => 7, "polarity" => "to", "evidence_id" => "row-1" }]

    result = poly.synthesize(rows, "quartic", "target")

    assert_equal "unsupported_domain", result.fetch("status")
    assert_empty result.fetch("candidates")
    assert_raises(ArgumentError) { poly.terms(2, "quartic") }
    assert_raises(ArgumentError) { poly.terms(0, "affine") }
    assert_raises(ArgumentError) { poly.terms(-1, "affine") }
    assert_raises(ArgumentError) { poly.terms(1.5, "affine") }
  end

  def test_malformed_rows_and_missing_evidence_are_reported_without_raising
    poly = RailsFormal::IntegerPolynomial

    assert_equal "unsupported_input", poly.synthesize(nil, "affine", "target").fetch("status")
    assert_equal "unsupported_input", poly.synthesize([nil], "affine", "target").fetch("status")
    missing_id = [{ "input" => [2], "output" => 7, "polarity" => "to" }]
    assert_equal "unsupported_evidence", poly.synthesize(missing_id, "affine", "target").fetch("status")
    blank_id = [missing_id.first.merge("evidence_id" => "  ")]
    assert_equal "unsupported_evidence", poly.synthesize(blank_id, "affine", "target").fetch("status")
  end

  def test_cubic_newton_basis_recovers_three_way_interactions_and_checks_generated_lean
    poly = RailsFormal::IntegerPolynomial
    columns = poly.terms(2, "cubic")
    coefficients = [3, -2, 4, 5, -3, 2, 1, -4, 3, -2]
    probes = columns.map do |term|
      input = [0, 0]
      term.each { |index| input[index] += 1 }
      input
    end
    assert_equal [[0, 0], [1, 0], [0, 1], [2, 0], [1, 1], [0, 2], [3, 0], [2, 1], [1, 2], [0, 3]], probes
    rows = probes.map.with_index do |input, index|
      { "input" => input, "output" => poly.dot(coefficients, poly.features(columns, input)),
        "polarity" => "to", "evidence_id" => "cubic-#{index}" }
    end

    artifact = poly.synthesize(rows, "cubic", "three_way_rule")

    assert_equal "candidates_generated", artifact.fetch("status")
    assert_equal 10, artifact.fetch("terms").size
    assert_equal 0, artifact.fetch("free_parameters")
    evaluator = poly.evaluators(artifact).fetch(0).fetch("eval")
    expected = ->(input) { poly.dot(coefficients, poly.features(columns, input)) }
    [[-3, 2], [-1, -2], [0, 4], [3, -2], [8, 5]].each do |input|
      assert_equal expected.call(input), evaluator.call(input)
    end

    source = poly.lean_source(artifact)
    random = Random.new(731)
    unseen_inputs = Array.new(20) { Array.new(2) { random.rand(-9..9) } }
    unseen_theorems = unseen_inputs.each_with_index.map do |input, index|
      expected_value = expected.call(input)
      "theorem candidate_0_unseen_#{index} : candidate_0 #{poly.lean_args(input, 2)} = (#{expected_value} : Int) := by decide\n#print axioms candidate_0_unseen_#{index}\n"
    end.join
    source += unseen_theorems
    stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: source, chdir: ROOT)
    assert status.success?, "#{stderr}\n#{stdout}"
    assert_includes stdout, "candidate_0_row_9"
    assert_includes stdout, "candidate_0_unseen_19"

    Dir.mktmpdir do |dir|
      @state = File.join(dir, "state.json")
      cli_artifact = run_cli("generalize", "--domain", "cubic", "--training-examples", rows.to_json)
      assert_equal "candidates_generated", cli_artifact.fetch("status")
      assert_equal "cubic", cli_artifact.fetch("domain")
      cli_proof = run_cli("subsumption", "--check")
      assert_equal "lean_checked", cli_proof.fetch("status"), cli_proof.inspect
      assert_equal 10, cli_proof.fetch("checked_assertions")

      underfit = poly.synthesize(rows.take(1), "cubic", "three_way_rule")
      assert_equal 10, underfit.fetch("candidates").size
      distinction = poly.distinguish(underfit)
      assert_equal 45, distinction.dig("pairwise_search", "candidate_pair_count")
      assert_equal 45, distinction.fetch("pair_results").size
      assert distinction.fetch("pair_results").all? { |pair| pair.fetch("output_a") != pair.fetch("output_b") }
      pair_source = poly.lean_source(underfit)
      pair_stdout, pair_stderr, pair_status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: pair_source, chdir: ROOT)
      assert pair_status.success?, "#{pair_stderr}\n#{pair_stdout}"
      assert_includes pair_stdout, "candidates_8_9_differ"
    end
  end

  def test_cubic_newton_basis_scales_to_three_variables_and_checks_every_candidate_pair
    poly = RailsFormal::IntegerPolynomial
    columns = poly.terms(3, "cubic")
    assert_equal 20, columns.size
    coefficients = Array.new(columns.size) { |index| (index * 7 % 13) - 6 }
    probes = columns.map do |term|
      input = [0, 0, 0]
      term.each { |index| input[index] += 1 }
      input
    end
    rows = probes.map.with_index do |input, index|
      { "input" => input, "output" => poly.dot(coefficients, poly.features(columns, input)),
        "polarity" => "to", "evidence_id" => "cubic-3d-#{index}" }
    end
    artifact = poly.synthesize(rows, "cubic", "three_way_rule_3d")
    assert_equal "candidates_generated", artifact.fetch("status")
    assert_equal 0, artifact.fetch("free_parameters")
    evaluator = poly.evaluators(artifact).fetch(0).fetch("eval")
    random = Random.new(73)
    20.times do
      input = Array.new(3) { random.rand(-8..8) }
      assert_equal poly.dot(coefficients, poly.features(columns, input)), evaluator.call(input)
    end

    underfit = poly.synthesize(rows.take(1), "cubic", "three_way_rule_3d")
    assert_equal 20, underfit.fetch("candidates").size
    distinction = poly.distinguish(underfit)
    assert_equal 190, distinction.fetch("pair_results").size
    assert distinction.fetch("pair_results").all? { |pair| pair.fetch("output_a") != pair.fetch("output_b") }
    pair_source = poly.lean_source(underfit)
    pair_stdout, pair_stderr, pair_status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: pair_source, chdir: ROOT)
    assert pair_status.success?, "#{pair_stderr}\n#{pair_stdout}"
    assert_includes pair_stdout, "candidates_18_19_differ"

    full_source = poly.lean_source(artifact)
    full_evaluator = poly.evaluators(artifact).fetch(0).fetch("eval")
    unseen_inputs = Array.new(20) { Array.new(3) { random.rand(-8..8) } }
    unseen_theorems = unseen_inputs.each_with_index.map do |input, index|
      expected_value = full_evaluator.call(input)
      "theorem candidate_0_unseen_#{index} : candidate_0 #{poly.lean_args(input, 3)} = (#{expected_value} : Int) := by decide\n#print axioms candidate_0_unseen_#{index}\n"
    end.join
    full_source += unseen_theorems
    stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: full_source, chdir: ROOT)
    assert status.success?, "#{stderr}\n#{stdout}"
    assert_includes stdout, "candidate_0_unseen_19"
  end

end
