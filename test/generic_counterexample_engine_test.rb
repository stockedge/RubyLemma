# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/generic_counterexample_engine"

class GenericCounterexampleEngineTest < Minitest::Test
  E = RailsFormal::GenericCounterexampleEngine

  def test_integer_boundary_set_includes_candidate_critical_points_within_bounds
    values = E.boundary_values("type" => "int", "min" => -5, "max" => 15,
      "critical_values" => [-6, -3, 7, 16, "9"])

    assert_includes values, -3
    assert_includes values, 7
    refute_includes values, -6
    refute_includes values, 16
    refute_includes values, 9
  end

  def test_integer_critical_point_finds_counterexample_that_default_boundaries_miss
    result = E.search(
      domain: { "type" => "int", "min" => 0, "max" => 10_000, "critical_values" => [5_137] },
      trials: 0,
      observe: ->(value) { value == 5_137 },
      expect: ->(_value) { false }
    )

    assert_equal true, result.fetch("counterexample_found")
    assert_equal 5_137, result.dig("minimal_counterexample", "minimized_input")
    assert_includes result.dig("search_space", "domain", "critical_values"), 5_137
  end

  def test_discovers_and_shrinks_counterexample_on_arbitrary_unknown_function
    domain = {
      "type" => "record",
      "fields" => {
        "base" => { "type" => "int", "min" => -50, "max" => 50 },
        "delta" => { "type" => "int", "min" => -50, "max" => 50 }
      }
    }

    # Unknown buggy function: ignores delta and always adds 1
    buggy = ->(inp) { inp["base"] + 1 }
    spec  = ->(inp) { inp["base"] + inp["delta"] }

    res = E.search(domain: domain, seed: 2026, trials: 50, observe: buggy, expect: spec)
    assert_equal true, res["counterexample_found"]
    assert res["passed_count"] > 0, "normal controls where delta == 1 should pass"
    assert res["failure_count"] > 0

    ce = res["minimal_counterexample"]
    assert_equal({ "base" => 0, "delta" => 0 }, ce["minimized_input"])
    assert_equal 0, ce["minimized_size_score"]
    assert_equal 1, ce["observed"]
    assert_equal 0, ce["expected"]
    refute_empty res["counterexample_sha256"]

    # Fixed function: zero failures across the exact same search space
    fixed = ->(inp) { inp["base"] + inp["delta"] }
    res_fixed = E.search(domain: domain, seed: 2026, trials: 50, observe: fixed, expect: spec)
    assert_equal false, res_fixed["counterexample_found"]
    assert_equal 0, res_fixed["failure_count"]
    assert_nil res_fixed["minimal_counterexample"]
  end

  def test_shrinks_duplicate_element_array_counterexample_deterministically
    domain = {
      "type" => "array",
      "min_length" => 0,
      "max_length" => 5,
      "element" => { "type" => "int", "min" => 1, "max" => 5 }
    }

    # Buggy: forgets .uniq on a set-returning query
    buggy = ->(arr) { arr }
    spec  = ->(arr) { arr.uniq }

    r1 = E.search(domain: domain, seed: 77, trials: 30, observe: buggy, expect: spec)
    r2 = E.search(domain: domain, seed: 77, trials: 30, observe: buggy, expect: spec)

    assert_equal true, r1["counterexample_found"]
    assert_equal r1["counterexample_sha256"], r2["counterexample_sha256"]
    # Minimal duplicate array has length 2 with identical minimal element [1, 1]
    assert_equal [1, 1], r1.dig("minimal_counterexample", "minimized_input")
  end

  def test_shrink_budget_exhaustion_does_not_claim_local_minimality
    domain = { "type" => "int", "min" => 0, "max" => 20 }
    result = E.shrink_counterexample(domain: domain, initial_input: 20, max_steps: 1) do |value|
      value >= 11
    end

    assert_equal false, result.fetch("local_minimum_proved")
    assert_equal true, result.fetch("budget_exhausted")
    assert_equal "budget_exhausted_not_known_local_minimum", result.fetch("minimality")
    assert_equal "budget_exhausted_not_known_local_minimum", result.fetch("minimality_definition")
    assert_operator result.fetch("final_neighborhood_candidate_count"), :>, result.fetch("final_neighborhood_evaluated_count")
    assert_equal 1, result.fetch("final_neighborhood_evaluated_count")
  end

  def test_full_final_neighborhood_check_can_claim_one_step_minimality
    domain = { "type" => "int", "min" => 10, "max" => 20 }
    result = E.shrink_counterexample(domain: domain, initial_input: 11, max_steps: 1) do |value|
      value >= 11
    end

    assert_equal true, result.fetch("local_minimum_proved")
    assert_equal false, result.fetch("budget_exhausted")
    assert_equal "1step_minimal_under_size_score", result.fetch("minimality")
    assert_equal result.fetch("final_neighborhood_candidate_count"), result.fetch("final_neighborhood_evaluated_count")
  end
end
