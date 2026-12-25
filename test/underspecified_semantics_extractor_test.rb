# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/underspecified_semantics_extractor"

class UnderspecifiedSemanticsExtractorTest < Minitest::Test
  U = RailsFormal::UnderspecifiedSemanticsExtractor

  def test_discount_price_generic_search_finds_distinguishing_input_without_hardcoding_101_10
    cand_a = {
      "id" => "discount_A_floor_after",
      "eval" => ->(inp) { (inp["price"] * (100 - inp["rate"])) / 100 }
    }
    cand_b = {
      "id" => "discount_B_floor_discount",
      "eval" => ->(inp) { inp["price"] - ((inp["price"] * inp["rate"]) / 100) }
    }

    # Both candidates match all 4 training examples
    [[1000, 10, 900], [2000, 20, 1600], [5000, 50, 2500], [1000, 0, 1000]].each do |p, r, exp|
      assert_equal exp, cand_a["eval"].call({ "price" => p, "rate" => r })
      assert_equal exp, cand_b["eval"].call({ "price" => p, "rate" => r })
    end

    # Generic search discovers and shrinks a distinguishing input without hardcoding (101, 10)
    domain = {
      "type" => "record",
      "fields" => {
        "price" => { "type" => "int", "min" => 0, "max" => 500 },
        "rate" => { "type" => "int", "min" => 0, "max" => 100 }
      }
    }
    res = U.find_distinguishing_input(domain: domain, candidate_a: cand_a, candidate_b: cand_b, seed: 7, trials: 50)
    assert_equal "distinguishing_input_found", res["status"]
    refute_equal res["output_a"], res["output_b"]
    assert_equal true, res.fetch("local_minimum_proved")
    assert_equal false, res.fetch("budget_exhausted")
    assert_equal "1step_minimal_under_size_score", res.fetch("minimality")

    # Independent regression example (101, 10) -> A=90, B=91 (kept ONLY in test, never in engine)
    reg_in = { "price" => 101, "rate" => 10 }
    assert_equal 90, cand_a["eval"].call(reg_in)
    assert_equal 91, cand_b["eval"].call(reg_in)
    prompt = U.format_discount_clarification(price: 101, rate: 10, output_a: 90, output_b: 91)
    assert_equal "101円を10%引きにした結果は90円と91円のどちらか。端数はどの段階で処理するか", prompt

    # Distinguish single-point answer vs general rule approval, and exclude opened example from holdout
    narrow_pt = U.narrow_candidates(
      candidates: [cand_a, cand_b],
      decision_kind: "single_point_answer",
      approved_input: reg_in,
      approved_output: 90,
      opened_eval_ids: ["eval_discount_101_10"]
    )
    assert_equal ["discount_A_floor_after"], narrow_pt["surviving_candidate_ids"]
    assert_equal false, narrow_pt["general_rule_normatively_approved"]
    assert_equal ["eval_discount_101_10"], narrow_pt["excluded_from_future_holdout_eval"]

    narrow_rule = U.narrow_candidates(
      candidates: [cand_a, cand_b],
      decision_kind: "general_rule_approval",
      approved_rule_id: "discount_A_floor_after"
    )
    assert_equal true, narrow_rule["general_rule_normatively_approved"]
    assert_equal 1, narrow_rule["rejected_candidates"].length
  end

  def test_all_candidate_pairs_are_searched_when_the_first_pair_is_equivalent
    candidates = [
      { "id" => "identity_a", "eval" => ->(value) { value } },
      { "id" => "identity_b", "eval" => ->(value) { value } },
      { "id" => "even_only", "eval" => ->(value) { value.even? } }
    ]

    result = U.find_all_distinguishing_inputs(
      domain: { "type" => "int", "min" => -3, "max" => 3 },
      candidates: candidates,
      seed: 17,
      trials: 0
    )

    assert_equal "distinguishing_inputs_found", result["status"]
    assert_equal 3, result["candidate_pair_count"]
    assert_equal 2, result["distinguishing_pair_count"]
    first_pair, second_pair, third_pair = result.fetch("pair_results")
    assert_equal "no_distinguishing_input_found_in_domain", first_pair["status"]
    assert_equal "finite_integer_domain", first_pair.fetch("search_scope")
    assert_equal true, first_pair.fetch("search_is_exhaustive")
    assert_equal 7, first_pair.fetch("tested_input_count")
    assert_equal true, result.fetch("search_is_exhaustive")
    assert_equal "distinguishing_input_found", second_pair["status"]
    assert_equal "distinguishing_input_found", third_pair["status"]
    assert_equal %w[identity_a identity_b], [first_pair["candidate_a_id"], first_pair["candidate_b_id"]]
  end

  def test_finite_integer_domain_is_exhausted_and_large_domain_stays_bounded
    same_a = { "id" => "same_a", "eval" => ->(value) { value % 2 } }
    same_b = { "id" => "same_b", "eval" => ->(value) { value % 2 } }
    finite = U.find_distinguishing_input(domain: { "type" => "int", "min" => -5, "max" => 5 },
                                         candidate_a: same_a, candidate_b: same_b, trials: 0)
    assert_equal "no_distinguishing_input_found_in_domain", finite.fetch("status")
    assert_equal true, finite.fetch("search_is_exhaustive")
    assert_equal 11, finite.fetch("tested_input_count")

    large = U.find_distinguishing_input(domain: { "type" => "int", "min" => -10_000, "max" => 10_000 },
                                        candidate_a: same_a, candidate_b: same_b, trials: 1)
    assert_equal "bounded_sample", large.fetch("search_scope")
    assert_equal false, large.fetch("search_is_exhaustive")
    refute_equal "no_distinguishing_input_found_in_domain", large.fetch("status")
  end

  def test_boolean_and_enum_domains_are_fully_enumerated
    bool_a_calls = []
    bool_b_calls = []
    bools = U.find_distinguishing_input(
      domain: { "type" => "bool" },
      candidate_a: { "id" => "bool_a", "eval" => ->(value) { bool_a_calls << value; value ? 1 : 0 } },
      candidate_b: { "id" => "bool_b", "eval" => ->(value) { bool_b_calls << value; 0 } }
    )
    assert_equal "finite_boolean_domain", bools.fetch("search_scope")
    assert_equal true, bools.fetch("search_is_exhaustive")
    assert_equal 2, bools.fetch("tested_input_count")
    assert_equal true, bools.fetch("distinguishing_input")
    assert_equal "first_mismatch_in_enumeration_order", bools.fetch("witness_selection")
    refute bools.key?("minimality")
    assert_equal [false, false, true, true], bool_a_calls
    assert_equal [false, false, true, true], bool_b_calls

    enums = U.find_distinguishing_input(
      domain: { "type" => "enum", "values" => %w[draft approved rejected] },
      candidate_a: { "id" => "enum_a", "eval" => ->(value) { value == "approved" } },
      candidate_b: { "id" => "enum_b", "eval" => ->(_value) { false } }
    )
    assert_equal "finite_enum_domain", enums.fetch("search_scope")
    assert_equal true, enums.fetch("search_is_exhaustive")
    assert_equal 3, enums.fetch("tested_input_count")
    assert_equal "approved", enums.fetch("distinguishing_input")
  end

  def test_empty_enum_does_not_claim_exhaustive_success
    result = U.find_distinguishing_input(
      domain: { "type" => "enum", "values" => [] },
      candidate_a: { "id" => "empty_a", "eval" => ->(_value) { true } },
      candidate_b: { "id" => "empty_b", "eval" => ->(_value) { false } }
    )
    assert_equal "search_unknown", result.fetch("status")
    assert_equal "empty_enum_domain", result.fetch("reason")
    refute_equal true, result["search_is_exhaustive"]
    refute_equal "no_distinguishing_input_found_in_domain", result["status"]
  end

  def test_duplicate_enum_values_are_normalized_and_reported_as_the_enumerated_domain
    result = U.find_distinguishing_input(
      domain: { "type" => "enum", "values" => %w[draft approved draft] },
      candidate_a: { "id" => "enum_same_a", "eval" => ->(value) { value.length } },
      candidate_b: { "id" => "enum_same_b", "eval" => ->(value) { value.length } }
    )
    assert_equal true, result.fetch("search_is_exhaustive")
    assert_equal 2, result.fetch("tested_input_count")
    assert_equal %w[draft approved], result.dig("search_space", "domain_values_enumerated")
  end

  def test_both_evaluators_receive_the_same_frozen_enum_inputs
    seen_a = []
    seen_b = []
    result = U.find_distinguishing_input(
      domain: { "type" => "enum", "values" => ["draft", "approved"] },
      candidate_a: { "id" => "input_a", "eval" => ->(value) { seen_a << [value, value.object_id, value.frozen?]; value.length } },
      candidate_b: { "id" => "input_b", "eval" => ->(value) { seen_b << [value, value.object_id, value.frozen?]; value.length } }
    )
    assert_equal true, result.fetch("search_is_exhaustive")
    assert_equal seen_a, seen_b
    assert seen_a.all? { |_value, _object_id, frozen| frozen }
    assert_equal 2, seen_a.map(&:first).uniq.length
  end

  def test_large_duplicate_enum_array_is_bounded_by_declared_entries
    values = Array.new(4097, "same")
    result = U.find_distinguishing_input(
      domain: { "type" => "enum", "values" => values },
      candidate_a: { "id" => "duplicate_a", "eval" => ->(value) { value } },
      candidate_b: { "id" => "duplicate_b", "eval" => ->(value) { value } },
      trials: 0
    )
    assert_equal "bounded_sample", result.fetch("search_scope")
    assert_equal false, result.fetch("search_is_exhaustive")
  end

  def test_oversized_scalar_domain_is_not_marked_exhaustive
    oversized = "x" * (U::MAX_EXHAUSTIVE_DOMAIN_BYTES + 1)
    result = U.find_distinguishing_input(
      domain: { "type" => "enum", "values" => [oversized] },
      candidate_a: { "id" => "oversized_a", "eval" => ->(value) { value.bytesize } },
      candidate_b: { "id" => "oversized_b", "eval" => ->(_value) { 0 } },
      trials: 0
    )
    refute_equal true, result["search_is_exhaustive"]
    refute_equal "finite_enum_domain", result["search_scope"]
  end

  def test_mutable_enum_values_do_not_receive_an_exhaustive_claim
    domain = { "type" => "enum", "values" => [{ "state" => "draft" }, { "state" => "approved" }] }
    result = U.find_distinguishing_input(
      domain: domain,
      candidate_a: { "id" => "mutating_a", "eval" => ->(value) { value["state"].replace("changed") } },
      candidate_b: { "id" => "reader_b", "eval" => ->(value) { value.fetch("state") } },
      trials: 0
    )
    refute_equal true, result["search_is_exhaustive"]
    refute_equal "finite_enum_domain", result["search_scope"]
  end

  def test_mutating_a_frozen_scalar_enum_input_returns_unknown
    result = U.find_distinguishing_input(
      domain: { "type" => "enum", "values" => ["draft", "approved"] },
      candidate_a: { "id" => "mutating_scalar", "eval" => ->(value) { value.replace("changed") } },
      candidate_b: { "id" => "identity_scalar", "eval" => ->(value) { value } }
    )
    assert_equal "search_unknown", result.fetch("status")
    assert_equal "search_execution_failed", result.fetch("reason")
    refute_equal true, result["search_is_exhaustive"]
  end

  def test_stateful_candidate_evaluator_cannot_claim_finite_exhaustiveness
    counter = 0
    result = U.find_distinguishing_input(
      domain: { "type" => "bool" },
      candidate_a: { "id" => "stateful", "eval" => ->(_value) { counter += 1 } },
      candidate_b: { "id" => "stable", "eval" => ->(_value) { 0 } }
    )
    assert_equal "search_unknown", result.fetch("status")
    assert_equal "candidate_evaluator_not_repeatable", result.fetch("reason")
    assert_equal 1, result.fetch("tested_input_count")
    refute_equal true, result["search_is_exhaustive"]
  end

  def test_candidate_count_and_failed_pair_search_are_not_reported_as_no_ambiguity
    domain = { "type" => "int", "min" => 0, "max" => 1 }
    none = U.find_all_distinguishing_inputs(domain: domain, candidates: [])
    one = U.find_all_distinguishing_inputs(domain: domain, candidates: [{ "id" => "only", "eval" => ->(value) { value } }])

    assert_equal "no_candidates_to_distinguish", none.fetch("status")
    assert_equal 0, none.fetch("candidate_pair_count")
    assert_equal "single_candidate_no_pair", one.fetch("status")
    assert_equal 1, one.fetch("candidate_count")
    assert_equal 0, one.fetch("candidate_pair_count")

    broken = [
      { "id" => "broken", "eval" => ->(_value) { raise "candidate unavailable" } },
      { "id" => "identity", "eval" => ->(value) { value } }
    ]
    incomplete = U.find_all_distinguishing_inputs(domain: domain, candidates: broken, trials: 0)
    assert_equal "search_incomplete", incomplete.fetch("status")
    assert_equal false, incomplete.fetch("search_is_exhaustive")
    assert_equal 1, incomplete.fetch("incomplete_pair_count")
    assert_equal "search_unknown", incomplete.fetch("pair_results").fetch(0).fetch("status")
    assert_equal "search_execution_failed", incomplete.fetch("pair_results").fetch(0).fetch("reason")
  end

  def test_one_unstable_pair_prevents_aggregate_success_despite_other_witness
    counter = 0
    result = U.find_all_distinguishing_inputs(
      domain: { "type" => "bool" },
      candidates: [
        { "id" => "always_zero", "eval" => ->(_value) { 0 } },
        { "id" => "always_one", "eval" => ->(_value) { 1 } },
        { "id" => "stateful", "eval" => ->(_value) { counter += 1 } }
      ]
    )

    assert_equal "search_incomplete", result.fetch("status")
    assert_equal false, result.fetch("search_is_exhaustive")
    assert_equal 1, result.fetch("distinguishing_pair_count")
    assert_equal 2, result.fetch("incomplete_pair_count")
  end

  def test_pair_budget_exhaustion_is_incomplete_and_never_claims_exhaustiveness
    candidates = 92.times.map do |index|
      { "id" => "candidate_#{index}", "eval" => ->(_value) { 0 } }
    end

    result = U.find_all_distinguishing_inputs(domain: { "type" => "bool" }, candidates: candidates)

    assert_equal "search_incomplete", result.fetch("status")
    assert_equal 4186, result.fetch("candidate_pair_count")
    assert_equal 4096, result.fetch("evaluated_candidate_pair_count")
    assert_equal true, result.fetch("pair_budget_exhausted")
    assert_equal false, result.fetch("search_is_exhaustive")
    assert_equal 0, result.fetch("distinguishing_pair_count")
  end

  def test_stateful_counter_and_rails_duplicate_owner_invitations
    # Domain 2: Stateful counter (initial=5, training [1, -1, 3] -> [6, 5, 8])
    c_unclamped = {
      "id" => "counter_unclamped",
      "eval" => ->(inp) { v = 5; inp["deltas"].map { |d| v += d } }
    }
    c_clamped = {
      "id" => "counter_clamped_zero",
      "eval" => ->(inp) { v = 5; inp["deltas"].map { |d| v = [0, v + d].max } }
    }
    assert_equal [6, 5, 8], c_unclamped["eval"].call({ "deltas" => [1, -1, 3] })
    assert_equal [6, 5, 8], c_clamped["eval"].call({ "deltas" => [1, -1, 3] })

    counter_domain = {
      "type" => "record",
      "fields" => {
        "deltas" => { "type" => "array", "min_length" => 1, "max_length" => 3, "element" => { "type" => "int", "min" => -10, "max" => 5 } }
      }
    }
    c_res = U.find_distinguishing_input(domain: counter_domain, candidate_a: c_unclamped, candidate_b: c_clamped, seed: 11, trials: 40)
    assert_equal "distinguishing_input_found", c_res["status"]
    refute_equal c_res["output_a"], c_res["output_b"]

    # Domain 3: Rails duplicate owner invitations (comparing BOTH count AND target set)
    r_dedup = {
      "id" => "invite_distinct_owners",
      "eval" => ->(inp) { s = inp["owner_ids"].uniq; { "count" => s.length, "targets" => s } }
    }
    r_raw = {
      "id" => "invite_raw_multiset",
      "eval" => ->(inp) { s = inp["owner_ids"]; { "count" => s.length, "targets" => s } }
    }
    inv_domain = {
      "type" => "record",
      "fields" => {
        "owner_ids" => { "type" => "array", "min_length" => 1, "max_length" => 4, "element" => { "type" => "int", "min" => 1, "max" => 3 } }
      }
    }
    r_res = U.find_distinguishing_input(domain: inv_domain, candidate_a: r_dedup, candidate_b: r_raw, seed: 13, trials: 30)
    assert_equal "distinguishing_input_found", r_res["status"]
    assert_equal 1, r_res.dig("output_a", "count")
    assert_equal 2, r_res.dig("output_b", "count")
    refute_equal r_res.dig("output_a", "targets"), r_res.dig("output_b", "targets")
  end
end
