# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require_relative "../lib/rails_formal/integer_polynomial"

class IntegerPolynomialParameterizationTest < Minitest::Test
  P = RailsFormal::IntegerPolynomial
  ROOT = File.expand_path("..", __dir__)

  def test_small_integer_oracle_solutions_are_all_represented_by_the_reported_lattice
    rows = [{ "input" => [1, 1], "output" => 0, "polarity" => "to", "evidence_id" => "sum_zero" }]
    artifact = P.synthesize(rows, "affine", "sum_zero")
    assert_equal "candidates_generated", artifact.fetch("status")

    represented = (-4..4).to_a.repeated_permutation(artifact.fetch("free_parameters")).map do |parameters|
      P.parameterized_coefficients(artifact, parameters)
    end.uniq
    bounded_solutions = (-2..2).to_a.repeated_permutation(3).select do |coefficients|
      P.dot(P.features(artifact.fetch("terms"), [1, 1]), coefficients).zero?
    end

    assert_equal 19, bounded_solutions.length
    missing = bounded_solutions.reject { |coefficients| represented.include?(coefficients) }
    assert_empty missing, "solver lattice omitted bounded solutions: #{missing.inspect}"
  end

  def test_parameterized_family_matches_every_recorded_row_for_large_signed_parameters
    rows = [
      { "input" => [1, 1], "output" => 8, "polarity" => "to", "evidence_id" => "sum" },
      { "input" => [0, 0], "output" => 8, "polarity" => "to", "evidence_id" => "origin" }
    ]
    artifact = P.synthesize(rows, "affine", "constant")
    parameters = Array.new(artifact.fetch("free_parameters"), 10_000)
    rows.each do |row|
      assert_equal row.fetch("output"), P.evaluate_parameterized(artifact, row.fetch("input"), parameters)
    end
  end

  def test_multiple_constraints_and_gcd_obstruction_match_an_independent_coefficient_oracle
    underdetermined_rows = [
      { "input" => [1, 0], "output" => 2, "polarity" => "to", "evidence_id" => "x" },
      { "input" => [0, 1], "output" => -1, "polarity" => "to", "evidence_id" => "y" }
    ]
    artifact = P.synthesize(underdetermined_rows, "affine", "two_constraints")
    represented = (-8..8).to_a.repeated_permutation(artifact.fetch("free_parameters")).map do |parameters|
      P.parameterized_coefficients(artifact, parameters)
    end.uniq
    bounded_solutions = (-3..3).to_a.repeated_permutation(3).select do |coefficients|
      underdetermined_rows.all? do |row|
        P.dot(P.features(artifact.fetch("terms"), row.fetch("input")), coefficients) == row.fetch("output")
      end
    end
    assert_equal 4, bounded_solutions.length
    assert_empty bounded_solutions.reject { |coefficients| represented.include?(coefficients) }

    # c0 = 0 and c0 + 2*c1 = 1 has no integer solution, despite
    # each row being individually satisfiable over integer coefficients.
    gcd_obstruction = [
      { "input" => [0], "output" => 0, "polarity" => "to", "evidence_id" => "zero" },
      { "input" => [2], "output" => 1, "polarity" => "to", "evidence_id" => "odd_residual" }
    ]
    assert_equal "no_candidates_found", P.synthesize(gcd_obstruction, "affine", "gcd_obstruction").fetch("status")
  end

  def test_seeded_random_integer_systems_have_no_bounded_solution_omissions
    random = Random.new(20_261_221)
    terms = P.terms(1, "polynomial")
    checked_solutions = 0

    24.times do |case_id|
      inputs = (-2..3).to_a.sample(random.rand(1..2), random: random)
      hidden = Array.new(terms.length) { random.rand(-2..2) }
      rows = inputs.each_with_index.map do |value, row_id|
        input = [value]
        { "input" => input, "output" => P.dot(P.features(terms, input), hidden),
          "polarity" => "to", "evidence_id" => "random-#{case_id}-#{row_id}" }
      end
      artifact = P.synthesize(rows, "polynomial", "random-#{case_id}")
      assert_equal "candidates_generated", artifact.fetch("status"), "case #{case_id}"

      represented = (-12..12).to_a.repeated_permutation(artifact.fetch("free_parameters")).map do |parameters|
        P.parameterized_coefficients(artifact, parameters)
      end.uniq
      bounded_solutions = (-3..3).to_a.repeated_permutation(terms.length).select do |coefficients|
        rows.all? do |row|
          P.dot(P.features(terms, row.fetch("input")), coefficients) == row.fetch("output")
        end
      end
      missing = bounded_solutions.reject { |coefficients| represented.include?(coefficients) }
      assert_empty missing, "case #{case_id} omitted bounded solutions: #{missing.inspect}"
      checked_solutions += bounded_solutions.length
    end

    assert_operator checked_solutions, :>, 200
  end

  def test_two_variable_affine_systems_cover_random_row_layouts
    random = Random.new(73_129)
    terms = P.terms(2, "affine")
    checked_solutions = 0

    40.times do |case_id|
      points = Array.new(random.rand(1..3)) { [random.rand(-2..2), random.rand(-2..2)] }.uniq
      hidden = Array.new(terms.length) { random.rand(-2..2) }
      rows = points.each_with_index.map do |input, row_id|
        { "input" => input, "output" => P.dot(P.features(terms, input), hidden),
          "polarity" => "to", "evidence_id" => "affine-2d-#{case_id}-#{row_id}" }
      end
      artifact = P.synthesize(rows, "affine", "affine-2d-#{case_id}")
      assert_equal "candidates_generated", artifact.fetch("status"), "case #{case_id}"

      represented = (-10..10).to_a.repeated_permutation(artifact.fetch("free_parameters")).map do |parameters|
        P.parameterized_coefficients(artifact, parameters)
      end.uniq
      bounded_solutions = (-2..2).to_a.repeated_permutation(terms.length).select do |coefficients|
        rows.all? do |row|
          P.dot(P.features(terms, row.fetch("input")), coefficients) == row.fetch("output")
        end
      end
      missing = bounded_solutions.reject { |coefficients| represented.include?(coefficients) }
      assert_empty missing, "case #{case_id} omitted bounded solutions: #{missing.inspect}"
      checked_solutions += bounded_solutions.length
    end

    assert_equal 205, checked_solutions
  end

  def test_random_cubic_newton_systems_cover_bounded_integer_coefficients
    random = Random.new(9_913)
    terms = P.terms(1, "cubic")
    checked_solutions = 0

    16.times do |case_id|
      inputs = (-2..4).to_a.sample(random.rand(1..3), random: random)
      hidden = Array.new(terms.length) { random.rand(-1..1) }
      rows = inputs.each_with_index.map do |value, row_id|
        input = [value]
        { "input" => input, "output" => P.dot(P.features(terms, input), hidden),
          "polarity" => "to", "evidence_id" => "cubic-1d-#{case_id}-#{row_id}" }
      end
      artifact = P.synthesize(rows, "cubic", "cubic-1d-#{case_id}")
      assert_equal "candidates_generated", artifact.fetch("status"), "case #{case_id}"

      represented = (-8..8).to_a.repeated_permutation(artifact.fetch("free_parameters")).map do |parameters|
        P.parameterized_coefficients(artifact, parameters)
      end.uniq
      bounded_solutions = (-1..1).to_a.repeated_permutation(terms.length).select do |coefficients|
        rows.all? do |row|
          P.dot(P.features(terms, row.fetch("input")), coefficients) == row.fetch("output")
        end
      end
      missing = bounded_solutions.reject { |coefficients| represented.include?(coefficients) }
      assert_empty missing, "case #{case_id} omitted bounded solutions: #{missing.inspect}"
      checked_solutions += bounded_solutions.length
    end

    assert_equal 71, checked_solutions
  end

  def test_large_negative_inputs_preserve_small_coefficients_with_large_parameters
    terms = P.terms(1, "cubic")
    expected_coefficients = [1, 2, -1, -2]
    base_inputs = [7, -1_000, -7]

    base_inputs.permutation.each_with_index do |inputs, permutation_id|
      rows = inputs.each_with_index.map do |value, row_id|
        input = [value]
        { "input" => input, "output" => P.dot(P.features(terms, input), expected_coefficients),
          "polarity" => "to", "evidence_id" => "large-negative-#{permutation_id}-#{row_id}" }
      end
      artifact = P.synthesize(rows, "cubic", "large-negative-#{permutation_id}")
      assert_equal "candidates_generated", artifact.fetch("status")
      assert_equal 1, artifact.fetch("free_parameters")

      origin = artifact.dig("parameterization", "origin_coefficients")
      direction = artifact.dig("parameterization", "basis_directions").fetch(0)
      pivot = direction.index { |coefficient| !coefficient.zero? }
      delta = expected_coefficients.fetch(pivot) - origin.fetch(pivot)
      assert_equal 0, delta % direction.fetch(pivot), "permutation #{permutation_id}"
      parameter = delta / direction.fetch(pivot)
      assert_operator parameter.abs, :>, 20
      assert_equal expected_coefficients, P.parameterized_coefficients(artifact, [parameter])
    end
  end

  def test_generated_lean_family_matches_ruby_parameterized_evaluation
    rows = [{ "input" => [1, 1], "output" => 0, "polarity" => "to", "evidence_id" => "origin" }]
    artifact = P.synthesize(rows, "affine", "lean_runtime_mirror")
    forged = Marshal.load(Marshal.dump(artifact))
    forged.dig("parameterization", "basis_directions", 0)[0] += 1
    assert_raises(ArgumentError) { P.lean_source(forged) }
    assert_raises(ArgumentError) { P.evaluate_parameterized(forged, [3, -4], [-7, 11]) }
    cases = [
      [[3, -4], [-7, 11]],
      [[0, 0], [0, 0]],
      [[100, -100], [4, -9]],
      [[1_000, -2_000], [200, -333]]
    ]
    source = P.lean_source(artifact)
    cases.each_with_index do |(input, parameters), index|
      expected = P.evaluate_parameterized(artifact, input, parameters)
      lean_call = (["family"] + P.lean_args(input, 2).split + parameters.map { |value| "(#{value})" }).join(" ")
      source += <<~LEAN

        theorem runtime_parameterized_family_matches_ruby_#{index} : #{lean_call} = (#{expected} : Int) := by decide
        #print axioms runtime_parameterized_family_matches_ruby_#{index}
      LEAN
    end

    stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: source, chdir: ROOT)
    assert status.success?, "#{stderr}\n#{stdout}"
    artifact.fetch("training_examples_checked").each_index do |row_index|
      assert_includes stdout, "family_origin_row_#{row_index}"
      artifact.fetch("parameterization").fetch("basis_directions").each_index do |direction_index|
        assert_includes stdout, "family_direction_#{direction_index + 1}_row_#{row_index}"
      end
      assert_includes stdout, "family_row_#{row_index}"
    end
    cases.each_index do |index|
      theorem_name = "runtime_parameterized_family_matches_ruby_#{index}"
      assert_includes stdout, theorem_name
      assert_includes stdout, "'#{theorem_name}' does not depend on any axioms"
    end
    refute_match(/sorryAx|native_decide|Lean\.trustCompiler/, stdout)
  end

  def test_zero_parameter_family_is_still_generated_and_proved_in_lean
    rows = [
      { "input" => [0], "output" => 7, "polarity" => "to", "evidence_id" => "zero" },
      { "input" => [1], "output" => 10, "polarity" => "to", "evidence_id" => "one" }
    ]
    artifact = P.synthesize(rows, "affine", "fully_determined")
    assert_equal 0, artifact.fetch("free_parameters")
    input = [-100]
    expected = P.evaluate_parameterized(artifact, input, [])
    source = P.lean_source(artifact)
    assert_includes source, "def family (x1 : Int) : Int := family_origin x1"
    source += "\ntheorem determined_family_matches_ruby : family (-100) = (#{expected} : Int) := by decide\n#print axioms determined_family_matches_ruby\n"

    stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--stdin", stdin_data: source, chdir: ROOT)
    assert status.success?, "#{stderr}\n#{stdout}"
    %w[family_origin_row_0 family_row_0 family_origin_row_1 family_row_1 determined_family_matches_ruby].each do |theorem|
      assert_includes stdout, theorem
    end
    refute_match(/sorryAx|native_decide|Lean\.trustCompiler/, stdout)
  end
end
