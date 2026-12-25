# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/spec_candidate_generator"
require_relative "../lib/rails_formal/rspec_expectation_extractor"
require_relative "../lib/rails_formal/predicate_rules"

class SpecCandidateGeneratorTest < Minitest::Test
  G = RailsFormal::SpecCandidateGenerator
  WORK1_IR_PATH = File.expand_path("../rails_formal/evidence/work1_rspec_expectation_ir.json", __dir__)

  # Unit fixtures routed through this helper explicitly model rows already
  # confirmed by the runtime extractor. Contract tests call the generator
  # directly so omitted or ambiguous runtime evidence is still covered.
  def synthesize_candidates(expectations:, **options)
    confirmed = expectations.map { |expectation| runtime_confirmed(expectation) }
    G.synthesize_candidates(expectations: confirmed, **options)
  end

  def runtime_confirmed(expectation)
    expectation.merge("execution_status" => expectation.fetch("execution_status", "passed"),
                      "runtime_match_status" => expectation.fetch("runtime_match_status", "matched"))
  end

  def test_group_split_prevents_example_group_leakage_and_test_only_payload_hides_impl
    ir = JSON.parse(File.read(WORK1_IR_PATH, encoding: "utf-8"))
    split = G.split_by_example_group(ir.fetch("expectations"), holdout_ratio: 0.25)

    train_groups = split["train_expectations"].map { |e| e["example_id"] }.uniq
    eval_groups = split["eval_expectations"].map { |e| e["example_id"] }.uniq
    assert_empty(train_groups & eval_groups, "example groups must never straddle train and eval")

    payload = G.build_test_only_prompt_payload(
      expectations: split["train_expectations"],
      target: ir.fetch("target")
    )
    assert_equal "test_only_no_impl", payload["condition"]
    refute payload.key?("implementation_source")
    refute payload.key?("eval_expectations")
    refute payload.key?("past_adjudications")
    assert_match(/\A[0-9a-f]{64}\z/, payload["input_digest"])
  end

  def test_group_split_is_independent_of_checkout_specific_example_ids
    rows = [
      { "example_id" => "external/a1/spec.rb:L1", "operation" => { "method" => "allowed?", "args" => [1] },
        "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => true,
        "polarity" => "to", "example_description" => "accept one", "runtime_match_status" => "matched" },
      { "example_id" => "external/a1/spec.rb:L2", "operation" => { "method" => "allowed?", "args" => [2] },
        "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => true,
        "polarity" => "to", "example_description" => "accept two", "runtime_match_status" => "matched" },
      { "example_id" => "external/a1/spec.rb:L3", "operation" => { "method" => "allowed?", "args" => [3] },
        "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => false,
        "polarity" => "to", "example_description" => "reject three", "runtime_match_status" => "matched" },
      { "example_id" => "external/a1/spec.rb:L4", "operation" => { "method" => "allowed?", "args" => [4] },
        "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => false,
        "polarity" => "to", "example_description" => "reject four", "runtime_match_status" => "matched" }
    ]
    relocated = rows.map { |row| row.merge("example_id" => row.fetch("example_id").sub("a1", "b9")) }

    first = G.split_by_example_group(rows, holdout_ratio: 0.25)
    second = G.split_by_example_group(relocated, holdout_ratio: 0.25)
    stable_projection = ->(split, key) { split.fetch(key).map { |row| row.fetch("example_description") }.sort }
    assert_equal stable_projection.call(first, "train_expectations"), stable_projection.call(second, "train_expectations")
    assert_equal stable_projection.call(first, "eval_expectations"), stable_projection.call(second, "eval_expectations")
  end

  def test_group_split_is_independent_of_expectation_row_order
    rows = [
      { "expectation_id" => "a1", "example_id" => "group-a", "example_description" => "accept low",
        "operation" => { "args" => [1] }, "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => true },
      { "expectation_id" => "a2", "example_id" => "group-a", "example_description" => "accept mid",
        "operation" => { "args" => [2] }, "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => true },
      { "expectation_id" => "b1", "example_id" => "group-b", "example_description" => "reject low",
        "operation" => { "args" => [3] }, "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => false },
      { "expectation_id" => "b2", "example_id" => "group-b", "example_description" => "reject mid",
        "operation" => { "args" => [4] }, "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => false },
      { "expectation_id" => "c1", "example_id" => "group-c", "example_description" => "accept high",
        "operation" => { "args" => [5] }, "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => true },
      { "expectation_id" => "c2", "example_id" => "group-c", "example_description" => "reject high",
        "operation" => { "args" => [6] }, "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => false }
    ]
    reordered = rows.reverse

    first = G.split_by_example_group(rows, holdout_ratio: 0.34, salt: "stable")
    second = G.split_by_example_group(reordered, holdout_ratio: 0.34, salt: "stable")
    stable_projection = ->(split, key) do
      split.fetch(key).map { |row| row.fetch("example_description") }.sort
    end
    assert_equal stable_projection.call(first, "train_expectations"), stable_projection.call(second, "train_expectations")
    assert_equal stable_projection.call(first, "eval_expectations"), stable_projection.call(second, "eval_expectations")
    assert_equal first.fetch("train_example_ids"), second.fetch("train_example_ids")
    assert_equal first.fetch("eval_example_ids"), second.fetch("eval_example_ids")
  end

  def test_group_split_canonicalizes_nested_hash_key_order_and_rejects_key_collisions
    rows = 4.times.map do |index|
      { "expectation_id" => "e#{index}", "example_id" => "g#{index}",
        "operation" => { "receiver" => "Policy", "args" => [index], "method" => "allowed?" },
        "matcher" => { "name" => "eq", "polarity" => "to" },
        "expected_value" => index.even?, "example_description" => "case #{index}" }
    end
    reordered_keys = rows.map do |row|
      row.merge("operation" => row.fetch("operation").to_a.reverse.to_h,
                "matcher" => row.fetch("matcher").to_a.reverse.to_h)
    end
    first = G.split_by_example_group(rows, holdout_ratio: 0.5, salt: "canonical")
    second = G.split_by_example_group(reordered_keys, holdout_ratio: 0.5, salt: "canonical")

    assert_equal first.fetch("train_example_ids"), second.fetch("train_example_ids")
    assert_equal first.fetch("eval_example_ids"), second.fetch("eval_example_ids")

    collision = rows.dup
    collision[0] = collision[0].merge("operation" => { "args" => [0], :args => [1] })
    invalid = G.split_by_example_group(collision, holdout_ratio: 0.5)
    assert_equal "unknown", invalid.fetch("status")
    assert_equal "example_group_semantics_not_canonicalizable", invalid.fetch("reason")
  end

  def test_group_split_refuses_missing_or_malformed_example_identity
    empty = G.split_by_example_group([])
    assert_equal "unknown", empty.fetch("status")
    assert_equal "expectations_missing_for_group_split", empty.fetch("reason")

    [
      { "expectation_id" => "missing" },
      { "expectation_id" => "blank", "example_id" => "" },
      { "expectation_id" => "non_string", "example_id" => 7 },
      nil
    ].each do |row|
      split = G.split_by_example_group([row])

      assert_equal "unknown", split.fetch("status"), row.inspect
      assert_equal "example_group_identity_missing_or_invalid", split.fetch("reason")
      assert_empty split.fetch("train_expectations")
      assert_empty split.fetch("eval_expectations")
    end
  end

  def test_group_split_refuses_invalid_ratio_salt_and_expectation_identity
    rows = [
      { "expectation_id" => "e1", "example_id" => "g1" },
      { "expectation_id" => "e2", "example_id" => "g2" }
    ]
    [0, 1, -0.1, 1.1, Float::NAN, Float::INFINITY, Complex(0.25, 0), "0.25"].each do |ratio|
      split = G.split_by_example_group(rows, holdout_ratio: ratio)

      assert_equal "unknown", split.fetch("status"), ratio.inspect
      assert_equal "holdout_ratio_must_be_finite_and_between_zero_and_one", split.fetch("reason")
    end

    bad_salt = G.split_by_example_group(rows, salt: "")
    assert_equal "holdout_salt_must_be_nonempty_string", bad_salt.fetch("reason")

    [
      [{ "example_id" => "g1" }],
      [{ "expectation_id" => "", "example_id" => "g1" }],
      [{ "expectation_id" => "duplicate", "example_id" => "g1" },
       { "expectation_id" => "duplicate", "example_id" => "g2" }]
    ].each do |invalid_rows|
      split = G.split_by_example_group(invalid_rows)

      assert_equal "expectation_identity_missing_or_duplicated", split.fetch("reason")
      assert_empty split.fetch("train_expectations")
      assert_empty split.fetch("eval_expectations")
    end
  end

  def test_group_split_keeps_train_and_eval_groups_when_multiple_groups_exist
    [2, 3, 7].each do |group_count|
      rows = group_count.times.map do |index|
        { "expectation_id" => "e#{index}", "example_id" => "group-#{index}" }
      end
      split = G.split_by_example_group(rows, holdout_ratio: 0.99)

      assert_equal "partitioned", split.fetch("status")
      assert_equal group_count, split.fetch("train_example_ids").length + split.fetch("eval_example_ids").length
      assert_equal 1, split.fetch("train_example_ids").length
      assert_equal group_count - 1, split.fetch("eval_example_ids").length
      refute_empty split.fetch("train_expectations")
      refute_empty split.fetch("eval_expectations")
    end
  end

  def test_group_split_reports_unknown_when_only_one_example_group_exists
    split = G.split_by_example_group([
      { "expectation_id" => "e1", "example_id" => "only-group" },
      { "expectation_id" => "e2", "example_id" => "only-group" }
    ], holdout_ratio: 0.25)

    assert_equal "unknown", split.fetch("status")
    assert_equal "independent_holdout_requires_multiple_example_groups", split.fetch("reason")
    assert_empty split.fetch("train_example_ids")
    assert_empty split.fetch("eval_example_ids")
    assert_empty split.fetch("train_expectations")
    assert_empty split.fetch("eval_expectations")
  end

  def test_deterministic_synthesis_proposes_multiple_distinct_candidates_for_amount_rule
    ir = JSON.parse(File.read(WORK1_IR_PATH, encoding: "utf-8"))
    active = ir.fetch("expectations").select { |e| e["extraction_status"] == "extracted" && !e["hypothesis_only"] }

    res = synthesize_candidates(expectations: active, target: ir.fetch("target"))
    assert_equal "candidates_generated", res["status"]
    assert_operator res["candidates"].length, :>=, 2
    assert_operator res["candidates"].length, :<=, 6
    res["candidates"].each do |c|
      assert_equal "deterministic_synthesis", c["source_kind"]
      assert_equal false, c["normative_approved"]
      refute_empty c["evidence_ids"]
      refute_empty c["underspecified_regions"]
    end
    # Ensure distinct semantics (e.g., upper bound 100_000 inclusive vs < 100_001 vs lower bound 0 vs >= -0)
    exprs = res["candidates"].map { |c| c["canonical_expr"] }
    assert_equal exprs.uniq.length, exprs.length, "equivalent candidates must be deduplicated"
    ambiguity = res.fetch("ambiguity")
    assert_equal "ambiguous", ambiguity.fetch("status")
    assert_equal "generated_candidate_set", ambiguity.fetch("scope")
    assert_operator ambiguity.fetch("candidate_outputs").values.uniq.length, :>, 1
  end

  def test_candidate_output_digest_binds_the_published_candidate_set
    examples = [[2_000, true], [4_000, true], [1, false], [3, false]].map do |value, output|
      { "expectation_id" => "digest-#{value}", "operation" => { "args" => [value] },
        "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => output,
        "extraction_status" => "extracted" }
    end

    result = synthesize_candidates(expectations: examples, target: { "class" => "DigestPolicy", "method" => "allowed?" })

    assert_equal 5, result.fetch("candidates").length
    expected_digest = Digest::SHA256.hexdigest(JSON.generate(result.fetch("candidates")))
    assert_equal expected_digest, result.dig("provenance", "output_digest")
  end

  def test_synthesis_publishes_all_distinct_candidates_from_the_supported_grammar
    examples = [[2_000, true], [4_000, true], [1, false], [3, false]].map do |value, output|
      { "expectation_id" => "complete-#{value}", "operation" => { "args" => [value] },
        "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => output,
        "extraction_status" => "extracted" }
    end

    result = synthesize_candidates(expectations: examples, target: { "class" => "CompleteSetPolicy", "method" => "allowed?" })

    assert_equal "candidates_generated", result.fetch("status")
    assert_equal 5, result.fetch("candidates").length
    assert_equal result.fetch("candidates").length,
                 result.fetch("candidates").map { |candidate| candidate.fetch("canonical_expr") }.uniq.length
    assert_equal result.fetch("candidates").length, result.fetch("provenance").dig("settings", "candidate_count")
    assert_equal "supported_integer_interval_congruence_grammar",
                 result.fetch("provenance").dig("settings", "enumeration_scope")
    assert_equal Digest::SHA256.hexdigest(JSON.generate(result.fetch("candidates"))),
                 result.dig("provenance", "output_digest")
  end

  def test_synthesis_includes_constant_boolean_hypotheses_for_one_sided_observations
    examples = [[1, false], [2, false]].map do |value, output|
      { "expectation_id" => "constant-#{value}", "operation" => { "args" => [value] },
        "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => output,
        "extraction_status" => "extracted" }
    end
    all_false = synthesize_candidates(expectations: examples, target: { "class" => "ConstantPolicy", "method" => "allowed?" })
    false_candidate = all_false.fetch("candidates").find { |candidate| candidate.fetch("candidate_id") == "cand_always_false" }
    refute_nil false_candidate
    refute G.integer_candidate(false_candidate).fetch("eval").call(-100)
    false_proof = G.prove_candidate_training_consistency(all_false, repo_root: File.expand_path("..", __dir__))
    assert_equal "lean_checked", false_proof.fetch("status"), false_proof.fetch("stderr")

    positive_examples = examples.map { |example| example.merge("expected_value" => true) }
    all_true = synthesize_candidates(expectations: positive_examples,
                                     target: { "class" => "ConstantPolicy", "method" => "allowed?" })
    true_candidate = all_true.fetch("candidates").find { |candidate| candidate.fetch("candidate_id") == "cand_always_true" }
    refute_nil true_candidate
    assert G.integer_candidate(true_candidate).fetch("eval").call(-100)
    assert_equal "ambiguous", all_true.dig("ambiguity", "status")
    assert_equal "lean_checked", all_true.dig("ambiguity", "lean_verification", "status")
    true_proof = G.prove_candidate_training_consistency(all_true, repo_root: File.expand_path("..", __dir__))
    assert_equal "lean_checked", true_proof.fetch("status"), true_proof.fetch("stderr")
  end

  def test_ambiguity_search_finds_step_witness_inside_negative_interval
    candidates = [
      { "candidate_id" => "singleton", "precondition" => "x.is_a?(Integer)",
        "postcondition_expr" => "-5 <= x && x <= -5", "candidate_search_domain" => { "min" => -10, "max" => 10 },
        "evidence_ids" => ["singleton-evidence"] },
      { "candidate_id" => "step_five", "precondition" => "x.is_a?(Integer)",
        "postcondition_expr" => "-5 <= x && x <= 2 && (x % 5 == 0)", "candidate_search_domain" => { "min" => -10, "max" => 10 },
        "evidence_ids" => ["step-evidence"] }
    ]

    ambiguity = G.candidate_set_ambiguity(candidates)

    assert_equal "ambiguous", ambiguity.fetch("status")
    assert_equal 0, ambiguity.fetch("witness_input")
    assert_equal({ "singleton" => false, "step_five" => true }, ambiguity.fetch("candidate_outputs"))
  end

  def test_candidate_set_ambiguity_uses_anchor_proofs_beyond_old_pair_budget
    candidates = Array.new(92) do |index|
      { "candidate_id" => "candidate_#{index}", "precondition" => "x.is_a?(Integer)",
        "postcondition_expr" => "x >= 0", "evidence_ids" => ["evidence-#{index}"] }
    end

    ambiguity = G.candidate_set_ambiguity(candidates)

    assert_equal "no_critical_point_disagreement", ambiguity.fetch("status")
    assert_equal 4_186, ambiguity.fetch("total_candidate_pairs")
    assert_equal 91, ambiguity.fetch("evaluated_anchor_comparisons")
    assert_equal true, ambiguity.fetch("decision_complete")
    assert_equal "lean_checked", ambiguity.dig("lean_verification", "status")
    assert_equal 91, ambiguity.dig("lean_verification", "theorem_names").size
  end

  def test_anchor_search_proves_ambiguity_when_a_late_candidate_has_a_witness
    candidates = Array.new(92) do |index|
      predicate = index == 91 ? "x >= 1" : "x >= 0"
      { "candidate_id" => "candidate_#{index}", "precondition" => "x.is_a?(Integer)",
        "postcondition_expr" => predicate, "evidence_ids" => ["evidence-#{index}"] }
    end

    ambiguity = G.candidate_set_ambiguity(candidates)

    assert_equal "ambiguous", ambiguity.fetch("status")
    assert_equal 0, ambiguity.fetch("witness_input")
    assert_equal 91, ambiguity.fetch("evaluated_anchor_comparisons")
    assert_equal 4_186, ambiguity.fetch("total_candidate_pairs")
    assert_equal "lean_checked", ambiguity.dig("lean_verification", "status")
  end

  def test_ambiguity_search_handles_nonzero_residue_classes_over_all_integers
    candidates = [1, 3].map do |remainder|
      { "candidate_id" => "residue_#{remainder}", "precondition" => "x.is_a?(Integer)",
        "postcondition_expr" => "-20 <= x && x <= 20 && (x % 4 == #{remainder})",
        "evidence_ids" => ["residue-#{remainder}"] }
    end

    ambiguity = G.candidate_set_ambiguity(candidates)
    parsed = candidates.map { |candidate| G.integer_candidate(candidate) }

    assert_equal "ambiguous", ambiguity.fetch("status")
    assert_equal(-19, ambiguity.fetch("witness_input"))
    assert_equal({ "residue_1" => true, "residue_3" => false }, ambiguity.fetch("candidate_outputs"))
    assert_equal true, parsed.first.fetch("eval").call(-3)
    assert_equal false, parsed.first.fetch("eval").call(-2)
    assert_equal "lean_checked", ambiguity.dig("lean_verification", "status")
  end

  def test_unbounded_nonzero_congruence_candidates_are_compared_over_all_integers
    candidates = [
      { "candidate_id" => "mod5", "precondition" => "x.is_a?(Integer)",
        "postcondition_expr" => "x % 5 == 2", "evidence_ids" => ["mod5"] },
      { "candidate_id" => "mod10", "precondition" => "x.is_a?(Integer)",
        "postcondition_expr" => "x % 10 == 2", "evidence_ids" => ["mod10"] }
    ]

    ambiguity = G.candidate_set_ambiguity(candidates)
    evaluator = G.integer_candidate(candidates.first).fetch("eval")

    assert_equal "ambiguous", ambiguity.fetch("status")
    assert_equal(-3, ambiguity.fetch("witness_input"))
    assert_equal({ "mod5" => true, "mod10" => false }, ambiguity.fetch("candidate_outputs"))
    assert_equal true, evaluator.call(-3)
    assert_equal "lean_checked", ambiguity.dig("lean_verification", "status")
  end

  def test_invalid_integer_residue_fails_closed
    candidate = { "candidate_id" => "invalid_residue", "precondition" => "x.is_a?(Integer)",
                  "postcondition_expr" => "-20 <= x && x <= 20 && (x % 4 == 4)",
                  "evidence_ids" => ["invalid-residue"] }

    assert_nil G.integer_candidate(candidate)
    assert_equal "unknown", G.candidate_set_ambiguity([candidate, candidate.merge("candidate_id" => "other")]).fetch("status")
  end

  def test_interval_congruence_difference_decision_matches_exhaustive_integer_oracle
    classes = (1..7).flat_map do |modulus|
      (0...modulus).map do |remainder|
        candidate = { "candidate_id" => "m#{modulus}_r#{remainder}", "precondition" => "x.is_a?(Integer)",
                      "postcondition_expr" => "-30 <= x && x <= 30 && (x % #{modulus} == #{remainder})",
                      "evidence_ids" => ["m#{modulus}-r#{remainder}"] }
        [G.integer_candidate(candidate).fetch("eval"), G.integer_candidate_semilinear(candidate)]
      end
    end

    classes.each do |left_eval, left_semilinear|
      classes.each do |right_eval, right_semilinear|
        expected_difference = (-30..30).any? { |value| left_eval.call(value) != right_eval.call(value) }
        witness = G.integer_predicate_difference_witness(left_semilinear, right_semilinear)

        assert_equal expected_difference, !witness.nil?
        assert_includes(-30..30, witness) if witness
        assert_operator left_eval.call(witness), :!=, right_eval.call(witness) if witness
      end
    end
  end

  def test_unbounded_congruence_difference_decision_matches_lcm_period_oracle
    classes = (1..10).flat_map do |modulus|
      (0...modulus).map do |remainder|
        candidate = { "candidate_id" => "m#{modulus}_r#{remainder}", "precondition" => "x.is_a?(Integer)",
                      "postcondition_expr" => "x % #{modulus} == #{remainder}",
                      "evidence_ids" => ["unbounded-m#{modulus}-r#{remainder}"] }
        G.integer_candidate_semilinear(candidate)
      end
    end

    classes.each_with_index do |left, index|
      classes.drop(index + 1).each do |right|
        period = left.fetch("modulus").lcm(right.fetch("modulus"))
        expected_difference = (0...period).any? do |value|
          value % left.fetch("modulus") == left.fetch("remainder") &&
            value % right.fetch("modulus") != right.fetch("remainder")
        end || (0...period).any? do |value|
          value % right.fetch("modulus") == right.fetch("remainder") &&
            value % left.fetch("modulus") != left.fetch("remainder")
        end
        witness = G.integer_predicate_difference_witness(left, right)

        assert_equal expected_difference, !witness.nil?
        if witness
          left_holds = witness % left.fetch("modulus") == left.fetch("remainder")
          right_holds = witness % right.fetch("modulus") == right.fetch("remainder")
          assert_operator left_holds, :!=, right_holds
        end
      end
    end
  end

  def test_mixed_bounded_and_unbounded_interval_congruence_decision_matches_oracle
    # Every finite boundary is in [-3, 3] and every period is at most lcm(1..4)=12,
    # so [-24, 24] includes each finite interval and multiple cycles on both unbounded tails.
    endpoints = [nil, -3, 0, 3]
    domains = endpoints.product(endpoints).filter_map do |min, max|
      next if min && max && min > max

      { "min" => min, "max" => max }
    end.uniq
    classes = (1..4).flat_map do |modulus|
      (0...modulus).map { |remainder| { "modulus" => modulus, "remainder" => remainder } }
    end
    predicates = domains.product(classes).map do |domain, congruence|
      domain.merge(congruence)
    end

    predicates.each do |left|
      predicates.each do |right|
        expected_difference = (-24..24).any? do |value|
          left_holds = (!left["min"] || value >= left["min"]) && (!left["max"] || value <= left["max"]) &&
                       value % left["modulus"] == left["remainder"]
          right_holds = (!right["min"] || value >= right["min"]) && (!right["max"] || value <= right["max"]) &&
                        value % right["modulus"] == right["remainder"]
          left_holds != right_holds
        end
        witness = G.integer_predicate_difference_witness(left, right)

        assert_equal expected_difference, !witness.nil?, "left=#{left.inspect} right=#{right.inspect} witness=#{witness.inspect}"
        if witness
          left_holds = (!left["min"] || witness >= left["min"]) && (!left["max"] || witness <= left["max"]) &&
                       witness % left["modulus"] == left["remainder"]
          right_holds = (!right["min"] || witness >= right["min"]) && (!right["max"] || witness <= right["max"]) &&
                        witness % right["modulus"] == right["remainder"]
          assert_operator left_holds, :!=, right_holds
        end
      end
    end
  end

  def test_large_boundary_and_period_witness_search_matches_independent_oracle
    random = Random.new(95_2026)
    predicate = lambda do
      left, right = 2.times.map { random.rand(-2_000_000..2_000_000) }.minmax
      min = random.rand(4).zero? ? nil : left
      max = random.rand(4).zero? ? nil : right
      modulus = random.rand(1..80)
      { "min" => min, "max" => max, "modulus" => modulus, "remainder" => random.rand(0...modulus) }
    end

    300.times do |index|
      left = predicate.call
      right = predicate.call
      period = left.fetch("modulus").lcm(right.fetch("modulus"))
      finite_edges = [left["min"], left["max"], right["min"], right["max"]].compact
      radius = period * 2
      lower = (finite_edges.min || 0) - radius
      upper = (finite_edges.max || 0) + radius
      accepts = lambda do |row, value|
        (!row["min"] || value >= row["min"]) && (!row["max"] || value <= row["max"]) &&
          value % row["modulus"] == row["remainder"]
      end
      expected_difference = (lower..upper).any? { |value| accepts.call(left, value) != accepts.call(right, value) }
      witness = G.integer_predicate_difference_witness(left, right)

      assert_equal expected_difference, !witness.nil?, "pair #{index}: #{left.inspect} vs #{right.inspect}"
      assert_operator accepts.call(left, witness), :!=, accepts.call(right, witness) if witness
    end
  end

  def test_ambiguity_search_finds_global_witness_outside_search_domain
    candidates = [
      { "candidate_id" => "parity", "precondition" => "x.is_a?(Integer)",
        "postcondition_expr" => "x % 2 == 0", "candidate_search_domain" => { "min" => 100, "max" => 200 },
        "evidence_ids" => ["parity-evidence"] },
      { "candidate_id" => "sparse_step", "precondition" => "x.is_a?(Integer)",
        "postcondition_expr" => "-1000 <= x && x <= 1000 && (x % 1000 == 0)",
        "candidate_search_domain" => { "min" => 100, "max" => 200 }, "evidence_ids" => ["step-evidence"] }
    ]

    ambiguity = G.candidate_set_ambiguity(candidates)

    assert_equal "ambiguous", ambiguity.fetch("status")
    assert_equal(-1002, ambiguity.fetch("witness_input"))
    assert_equal({ "parity" => true, "sparse_step" => false }, ambiguity.fetch("candidate_outputs"))
  end

  def test_ambiguity_decision_is_complete_over_all_integers_for_supported_grammar
    candidates = [
      { "candidate_id" => "lower_ten", "precondition" => "x.is_a?(Integer)",
        "postcondition_expr" => "x >= 10", "candidate_search_domain" => { "min" => 100, "max" => 200 },
        "evidence_ids" => ["lower-ten"] },
      { "candidate_id" => "lower_eleven", "precondition" => "x.is_a?(Integer)",
        "postcondition_expr" => "x >= 11", "candidate_search_domain" => { "min" => 100, "max" => 200 },
        "evidence_ids" => ["lower-eleven"] }
    ]
    equivalent = candidates.map { |candidate| candidate.merge("postcondition_expr" => "x >= 10") }

    ambiguity = G.candidate_set_ambiguity(candidates)
    equivalence = G.candidate_set_ambiguity(equivalent)

    assert_equal "ambiguous", ambiguity.fetch("status")
    assert_equal 10, ambiguity.fetch("witness_input")
    assert_equal({ "lower_ten" => true, "lower_eleven" => false }, ambiguity.fetch("candidate_outputs"))
    assert_equal "no_critical_point_disagreement", equivalence.fetch("status")
    assert_equal "all_integers", equivalence.fetch("decision_scope")
    assert_equal "exact_integer_interval_congruence", equivalence.fetch("decision_method")
    assert_equal true, equivalence.fetch("decision_complete")
    assert_equal true, equivalence.fetch("global_equivalence_proved")
    assert_equal "lean_checked", equivalence.dig("lean_verification", "status")
    assert_equal "lean_checked", ambiguity.dig("lean_verification", "status")
  end

  def test_negative_inside_positive_interval_excludes_closed_interval
    examples = [[0, true], [10, true], [3, false]].map do |amount, value|
      { "expectation_id" => amount.to_s, "operation" => { "args" => [amount] },
        "matcher" => { "name" => "eq", "polarity" => "to" },
        "expected_value" => value, "extraction_status" => "extracted" }
    end
    result = synthesize_candidates(expectations: examples, target: { "class" => "A", "method" => "ok?" })
    assert_equal ["cand_interval_step_10_1", "cand_even"], result["candidates"].map { |c| c["candidate_id"] }
    assert_includes result["rejected_candidates"].first["rejection_reasons"], "contradicts_training_example"
  end

  def test_equal_matcher_for_immediate_boolean_outputs_can_seed_candidates
    examples = [[1, true], [5, false]].map do |amount, value|
      { "expectation_id" => "equal-#{amount}", "operation" => { "args" => [amount] },
        "matcher" => { "name" => "equal", "polarity" => "to" },
        "expected_value" => value, "extraction_status" => "extracted" }
    end

    result = synthesize_candidates(expectations: examples, target: { "class" => "EqualPolicy", "method" => "allowed?" })
    assert_equal "candidates_generated", result.fetch("status"), result.inspect
    refute_empty result.fetch("candidates")
  end

  def test_runtime_unconfirmed_expectations_cannot_expand_or_contradict_candidates
    base = {
      "extraction_status" => "extracted",
      "matcher" => { "name" => "eq", "polarity" => "to" },
      "runtime_match_status" => "matched"
    }
    examples = [
      base.merge("expectation_id" => "passed-positive", "operation" => { "args" => [10] },
                 "example_id" => "passed-group", "expected_value" => true, "execution_status" => "passed"),
      base.merge("expectation_id" => "passed-negative", "operation" => { "args" => [5] },
                 "example_id" => "negative-group", "expected_value" => false, "execution_status" => "passed"),
      base.merge("expectation_id" => "unreached-contradiction", "operation" => { "args" => [10] },
                 "expected_value" => false, "execution_status" => "not_reached"),
      base.merge("expectation_id" => "ambiguous-match", "operation" => { "args" => [8] },
                 "expected_value" => true, "execution_status" => "passed", "runtime_match_status" => "ambiguous")
    ]

    result = synthesize_candidates(expectations: examples, target: { "class" => "A", "method" => "ok?" })

    assert_equal "candidates_generated", result.fetch("status")
    assert_equal %w[passed-negative passed-positive], result.fetch("training_examples_checked").map { |row| row.fetch("evidence_id") }.sort
    assert_equal %w[negative-group passed-group], result.fetch("training_examples_checked").map { |row| row.fetch("example_id") }.sort
    assert_equal [
      { "expectation_id" => "ambiguous-match", "reason" => "runtime_match_ambiguous" },
      { "expectation_id" => "unreached-contradiction", "reason" => "runtime_execution_not_reached" }
    ], result.fetch("dropped_expectations").sort_by { |row| row.fetch("expectation_id") }
    assert_nil result["contradiction_subset"]

    leaked_holdout = base.merge("expectation_id" => "same-example-holdout", "example_id" => "passed-group",
                                "operation" => { "args" => [12] }, "expected_value" => true,
                                "execution_status" => "passed")
    holdout_result = G.synthesize_candidates(
      expectations: examples, holdout_expectations: [leaked_holdout],
      target: { "class" => "A", "method" => "ok?" }
    )
    assert_equal "holdout_overlaps_training_example_group",
                 holdout_result.dig("holdout_evaluation", "reason")
    assert_equal "holdout_inconclusive", holdout_result.fetch("status")
  end

  def test_static_only_expectations_cannot_train_candidates_or_contradictions
    rows = [
      { "expectation_id" => "static-positive", "extraction_status" => "extracted",
        "operation" => { "args" => [10] }, "matcher" => { "name" => "eq", "polarity" => "to" },
        "expected_value" => true },
      { "expectation_id" => "static-contradiction", "extraction_status" => "extracted",
        "operation" => { "args" => [10] }, "matcher" => { "name" => "eq", "polarity" => "to" },
        "expected_value" => false }
    ]

    result = G.synthesize_candidates(expectations: rows, target: { "class" => "Policy", "method" => "allowed?" })

    assert_equal "unsupported_expectations", result.fetch("status")
    assert_empty result.fetch("candidates")
    assert_equal [
      { "expectation_id" => "static-contradiction", "reason" => "runtime_execution_missing" },
      { "expectation_id" => "static-positive", "reason" => "runtime_execution_missing" }
    ], result.fetch("dropped_expectations").sort_by { |row| row.fetch("expectation_id") }
    assert_nil result["contradiction_subset"]
  end

  def test_mixed_runtime_and_static_rows_keep_dropped_provenance_on_range_fast_path
    confirmed_range = {
      "expectation_id" => "range-confirmed", "extraction_status" => "extracted",
      "execution_status" => "passed", "runtime_match_status" => "matched",
      "observed_value" => 1.5, "expected_value" => { "min" => 1.0, "max" => 2.0, "exclusive" => false },
      "operation" => { "args" => [] }, "matcher" => { "name" => "be_between", "polarity" => "to" }
    }
    static_only = {
      "expectation_id" => "range-static", "extraction_status" => "extracted",
      "expected_value" => { "min" => 1.0, "max" => 2.0, "exclusive" => false },
      "operation" => { "args" => [] }, "matcher" => { "name" => "be_between", "polarity" => "to" }
    }

    result = G.synthesize_candidates(expectations: [confirmed_range, static_only],
                                     target: { "class" => "Price", "method" => "value" })

    assert_equal "candidates_generated", result.fetch("status")
    assert_equal ["range-confirmed"], result.fetch("training_examples_checked").map { |row| row.fetch("evidence_id") }
    assert_equal [{ "expectation_id" => "range-static", "reason" => "runtime_execution_missing" }],
                 result.fetch("dropped_expectations")
  end

  def test_target_mismatch_fast_path_preserves_runtime_gate_drop_reasons
    foreign = {
      "expectation_id" => "foreign", "extraction_status" => "extracted",
      "execution_status" => "passed", "runtime_match_status" => "matched",
      "operation" => { "receiver" => "OtherPolicy", "method" => "allowed?", "args" => [1] },
      "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => true
    }
    static = { "expectation_id" => "unconfirmed", "extraction_status" => "extracted" }

    result = G.synthesize_candidates(expectations: [foreign, static],
                                     target: { "class" => "Policy", "method" => "allowed?" })

    assert_equal "unsupported_expectations", result.fetch("status")
    assert_equal [
      { "expectation_id" => "foreign", "reason" => "expectation_target_mismatch" },
      { "expectation_id" => "unconfirmed", "reason" => "runtime_execution_missing" }
    ], result.fetch("dropped_expectations").sort_by { |row| row.fetch("expectation_id") }
  end

  def test_integer_synthesis_uses_declared_parameter_name_and_unit
    examples = [[0, true], [10, true], [3, false]].map do |count, value|
      {
        "expectation_id" => "retry-#{count}",
        "operation" => { "args" => [count] },
        "input_types_and_units" => { "retry_count" => { "type" => "integer", "unit" => "attempts" } },
        "matcher" => { "name" => "eq", "polarity" => "to" },
        "expected_value" => value,
        "extraction_status" => "extracted"
      }
    end

    result = synthesize_candidates(expectations: examples, target: { "class" => "JobPolicy", "method" => "retryable?" })
    assert_equal "candidates_generated", result["status"]
    assert_equal %w[cand_interval_step_10_1 cand_even], result.fetch("candidates").map { |candidate| candidate.fetch("candidate_id") }
    candidate = result.fetch("candidates").find { |row| row.fetch("candidate_id") == "cand_interval_step_10_1" }
    assert_equal({ "retry_count" => "integer", "return" => "boolean" }, candidate.fetch("types"))
    assert_equal "retry_count.is_a?(Integer)", candidate.fetch("precondition")
    assert_equal "0 <= retry_count && retry_count <= 10 && (retry_count % 10 == 0)", candidate.fetch("postcondition_expr")
    assert_includes candidate.fetch("assumptions"), "retry_count is Integer in attempts"

    executable = G.integer_candidate(candidate, parameter: "retry_count")
    assert_equal true, executable.fetch("eval").call(10)
    assert_equal false, executable.fetch("eval").call(5)
    assert_equal false, executable.fetch("eval").call("10")

    parity = result.fetch("candidates").find { |row| row.fetch("candidate_id") == "cand_even" }
    parity_eval = G.integer_candidate(parity, parameter: "retry_count").fetch("eval")
    assert_equal true, parity_eval.call(-2)
    assert_equal false, parity_eval.call(-3)
  end

  def test_integer_synthesis_preserves_symbol_keyed_target_identity
    examples = [[2, true], [1, false]].map do |value, outcome|
      { "expectation_id" => "symbol-target-#{value}", "operation" => { "args" => [value] },
        "matcher" => { "name" => "eq", "polarity" => "to" },
        "expected_value" => outcome, "extraction_status" => "extracted" }
    end

    result = synthesize_candidates(expectations: examples,
                                   target: { class: "SymbolTargetPolicy", method: "allowed?" })

    assert_equal "candidates_generated", result.fetch("status")
    assert_equal ["SymbolTargetPolicy.allowed?"], result.fetch("candidates").map { |candidate| candidate.fetch("operation") }.uniq
  end

  def test_rational_range_synthesis_preserves_symbol_keyed_target_identity
    expectation = {
      "expectation_id" => "symbol-range",
      "extraction_status" => "extracted", "execution_status" => "passed",
      "runtime_match_status" => "matched", "observed_value" => 1.5,
      "operation" => { "args" => [] },
      "matcher" => { "name" => "be_between", "polarity" => "to" },
      "expected_value" => { "min" => 1.0, "max" => 2.0, "exclusive" => false }
    }

    result = synthesize_candidates(expectations: [expectation],
                                   target: { class: "SymbolRangePolicy", method: "value" })

    assert_equal "candidates_generated", result.fetch("status")
    assert_equal "SymbolRangePolicy.value", result.dig("candidates", 0, "operation")
  end

  def test_invalid_target_identity_fails_closed_without_raising
    expectation = { "expectation_id" => "invalid-target", "operation" => { "args" => [1] },
                    "matcher" => { "name" => "eq", "polarity" => "to" },
                    "expected_value" => true, "extraction_status" => "extracted" }

    [nil, [], {}, { class: "Policy" }, { class: 42, method: "allowed?" }].each do |target|
      result = synthesize_candidates(expectations: [expectation], target: target)

      assert_equal "unsupported_expectations", result.fetch("status"), target.inspect
      assert_empty result.fetch("candidates"), target.inspect
      assert_equal [{ "expectation_id" => "invalid-target", "reason" => "target_identity_invalid" }],
        result.fetch("dropped_expectations"), target.inspect
    end
  end

  def test_integer_synthesis_generalizes_observed_odd_partition_and_checks_unseen_values
    examples = [[1, true], [3, true], [5, true], [0, false], [2, false], [4, false]].map do |value, outcome|
      {
        "expectation_id" => "parity-#{value}",
        "operation" => { "args" => [value] },
        "input_types_and_units" => { "value" => { "type" => "integer" } },
        "matcher" => { "name" => "eq", "polarity" => "to" },
        "expected_value" => outcome,
        "extraction_status" => "extracted"
      }
    end

    result = synthesize_candidates(expectations: examples, target: { "class" => "ParityRule", "method" => "odd?" })
    assert_equal "candidates_generated", result.fetch("status")
    assert_equal ["cand_odd"], result.fetch("candidates").map { |candidate| candidate.fetch("candidate_id") }

    executable = G.integer_candidate(result.fetch("candidates").first, parameter: "value").fetch("eval")
    assert_equal true, executable.call(-7)
    assert_equal false, executable.call(-8)
    assert_equal true, executable.call(10_001)
    assert_equal false, executable.call("10001")
    (-20..20).each do |value|
      assert_equal value.odd?, executable.call(value), "candidate and CRuby Integer#odd? differ at #{value}"
    end
    prediction = result.dig("candidates", 0, "falsifiable_prediction")
    assert_equal false, executable.call(prediction.fetch("input"))
    assert_equal false, prediction.fetch("predicted_output")
  end

  def test_parity_candidate_requires_complete_observed_partition
    examples = [[1, true], [3, true], [0, false], [2, false], [4, true]].map do |value, outcome|
      {
        "expectation_id" => "mixed-parity-#{value}",
        "operation" => { "args" => [value] },
        "matcher" => { "name" => "eq", "polarity" => "to" },
        "expected_value" => outcome,
        "extraction_status" => "extracted"
      }
    end

    result = synthesize_candidates(expectations: examples, target: { "class" => "ParityRule", "method" => "odd?" })
    refute_includes result.fetch("candidates").map { |candidate| candidate.fetch("candidate_id") }, "cand_odd"
    refute_includes result.fetch("candidates").map { |candidate| candidate.fetch("candidate_id") }, "cand_even"
  end

  def test_integer_candidate_critical_points_follow_supported_expression_and_signed_bounds
    interval = {
      "precondition" => "amount_yen.is_a?(Integer)",
      "postcondition_expr" => "-20 <= amount_yen && amount_yen <= 30 && (amount_yen % 7 == 0)"
    }
    lower = {
      "precondition" => "amount_yen.is_a?(Integer)",
      "postcondition_expr" => "amount_yen >= -9"
    }
    unsupported = interval.merge("postcondition_expr" => "amount_yen > -20")

    interval_points = G.integer_candidate_critical_values(interval, min: -40, max: 40)
    assert_includes interval_points, -21
    assert_includes interval_points, -20
    assert_includes interval_points, 30
    assert_includes interval_points, 28
    assert_includes interval_points, 35
    refute_includes interval_points, -42
    assert_equal [-40, -39, -10, -9, -8, 39, 40], G.integer_candidate_critical_values(lower, min: -40, max: 40)
    assert_empty G.integer_candidate_critical_values(unsupported, min: -40, max: 40)
  end

  def test_lean_consistency_check_proves_training_rows_and_rejects_mutated_candidate
    examples = [[-3, true], [-1, true], [0, false], [2, false]].map do |value, outcome|
      {
        "expectation_id" => "proof-parity-#{value}",
        "operation" => { "args" => [value] },
        "matcher" => { "name" => "eq", "polarity" => "to" },
        "expected_value" => outcome,
        "extraction_status" => "extracted"
      }
    end
    candidate_set = synthesize_candidates(
      expectations: examples,
      target: { "class" => "ParityRule", "method" => "odd?" }
    )

    proof = G.prove_candidate_training_consistency(candidate_set, repo_root: File.expand_path("..", __dir__))
    assert_equal "lean_checked", proof.fetch("status"), proof.fetch("stderr")
    assert_equal "lake env lean --stdin", proof.fetch("command")
    assert_match(/Lean \(version /, proof.fetch("lean_version"))
    assert_equal "training_example_consistency_only", proof.fetch("scope")
    assert_equal 12, proof.fetch("theorem_names").length
    assert_empty proof.fetch("missing_theorem_reports")
    assert_empty proof.fetch("forbidden_axioms")

    mutated = Marshal.load(Marshal.dump(candidate_set))
    parameter = G.lean_integer_candidate_parameter(mutated.fetch("candidates").first)
    mutated.fetch("candidates").first["postcondition_expr"] = "#{parameter} % 2 == 0"
    rejected = G.prove_candidate_training_consistency(mutated, repo_root: File.expand_path("..", __dir__))
    assert_equal "lean_check_failed", rejected.fetch("status")
    assert_operator rejected.fetch("exit_code"), :>, 0

    incomplete = Marshal.load(Marshal.dump(candidate_set))
    incomplete["training_examples_checked"] = []
    unknown = G.prove_candidate_training_consistency(incomplete, repo_root: File.expand_path("..", __dir__))
    assert_equal "unknown", unknown.fetch("status")
    refute_equal "lean_checked", unknown.fetch("status")
  end

  def test_lean_candidate_checks_time_out_as_unknown
    previous_timeout = ENV["RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS"]
    ENV["RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS"] = "0.001"
    candidate_set = {
      "candidates" => [{ "candidate_id" => "odd", "precondition" => "amount.is_a?(Integer)",
                         "postcondition_expr" => "amount % 2 == 1" }],
      "training_examples_checked" => [{ "input" => 1, "output" => true, "evidence_id" => "evidence-1" }]
    }
    proof = G.prove_candidate_training_consistency(candidate_set, repo_root: File.expand_path("..", __dir__))
    assert_equal "unknown", proof.fetch("status")
    assert_equal true, proof.fetch("timed_out")
    refute_equal "lean_checked", proof.fetch("status")

    candidates = [
      { "precondition" => "amount.is_a?(Integer)", "postcondition_expr" => "amount % 2 == 0" },
      { "precondition" => "amount.is_a?(Integer)", "postcondition_expr" => "amount % 2 == 1" }
    ]
    ambiguity = G.verify_candidate_ambiguity_lean(
      candidates, witness: 0, pair: [0, 1], repo_root: File.expand_path("..", __dir__)
    )
    assert_equal "unknown", ambiguity.fetch("status")
    assert_equal true, ambiguity.fetch("timed_out")
    refute_equal "lean_checked", ambiguity.fetch("status")
  ensure
    previous_timeout.nil? ? ENV.delete("RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS") : ENV["RAILS_FORMAL_RUNTIME_TIMEOUT_SECONDS"] = previous_timeout
  end

  def test_rational_return_range_candidate_checks_float_examples_with_lean
    Dir.mktmpdir("float-range-to-candidate") do |dir|
      spec = File.join(dir, "price_spec.rb")
      File.write(spec, <<~RUBY)
        class FloatPriceRule
          def self.price(value)
            value
          end
        end
        RSpec.describe FloatPriceRule do
          it "accepts a return inside the numeric interval" do
            expect(FloatPriceRule.price(1.5)).to be_between(1.0, 2.0).exclusive
          end
          it "rejects a return outside the numeric interval" do
            expect(FloatPriceRule.price(2.1)).not_to be_between(1.0, 2.0).exclusive
          end
          it "rejects the exclusive upper endpoint" do
            expect(FloatPriceRule.price(2.0)).not_to be_between(1.0, 2.0).exclusive
          end
        end
      RUBY
      extraction = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: spec, target_class: "FloatPriceRule", target_method: "price",
        repo_root: File.expand_path("..", __dir__)
      )
      expectations = extraction.fetch("expectations")
      assert_equal 3, expectations.length
      assert expectations.all? { |row| row["extraction_status"] == "extracted" && row["execution_status"] == "passed" }
      result = synthesize_candidates(
        expectations: expectations, target: extraction.fetch("target")
      )
    assert_equal "rational_range_predicate", result.fetch("candidate_family")
    assert_equal "candidates_generated", result.fetch("status")
    candidate = result.fetch("candidates").fetch(0)
    evaluator = G.method(:rational_range_accepts?)
    assert_equal true, evaluator.call(candidate.fetch("range"), 1.5)
    assert_equal false, evaluator.call(candidate.fetch("range"), 2.0)
    assert_equal false, evaluator.call(candidate.fetch("range"), 2.1)
    assert_equal false, evaluator.call(candidate.fetch("range"), Float::INFINITY)

    proof = G.prove_candidate_training_consistency(result, repo_root: File.expand_path("..", __dir__))
    assert_equal "lean_checked", proof.fetch("status"), proof.fetch("stderr")
    assert_equal 3, proof.fetch("theorem_names").length
    assert_empty proof.fetch("missing_theorem_reports")
    assert_empty proof.fetch("forbidden_axioms")

    mutated = Marshal.load(Marshal.dump(result))
    mutated.fetch("candidates").first.fetch("range")["upper"] = G.rational_pair(2.2)
    rejected = G.prove_candidate_training_consistency(mutated, repo_root: File.expand_path("..", __dir__))
    assert_equal "lean_check_failed", rejected.fetch("status")
    end
  end

  def test_unsupported_multi_argument_expectations_are_not_silently_dropped
    examples = [
      {
        "expectation_id" => "policy-1",
        "operation" => { "args" => [1, 2] },
        "input_types_and_units" => {
          "requested" => { "type" => "integer" },
          "limit" => { "type" => "integer" }
        },
        "matcher" => { "name" => "eq", "polarity" => "to" },
        "expected_value" => true,
        "extraction_status" => "extracted"
      }
    ]

    result = synthesize_candidates(expectations: examples, target: { "class" => "Policy", "method" => "allowed?" })
    assert_equal "unsupported_expectations", result["status"]
    assert_empty result["candidates"]
    assert_equal [{ "expectation_id" => "policy-1", "reason" => "unsupported_integer_boolean_input_shape" }], result["dropped_expectations"]
  end

  def test_synthesis_preserves_distinct_one_sided_and_interval_boundaries
    synthesize = lambda do |negative|
      examples = [[10, true], [20, true], [negative, false]].map do |amount, value|
        {
          "expectation_id" => "boundary-#{amount}",
          "operation" => { "args" => [amount] },
          "input_types_and_units" => { "amount_yen" => { "type" => "integer", "unit" => "JPY" } },
          "matcher" => { "name" => "eq", "polarity" => "to" },
          "expected_value" => value,
          "extraction_status" => "extracted"
        }
      end
      synthesize_candidates(expectations: examples, target: { "class" => "Rule", "method" => "allowed?" })
    end

    lower_result = synthesize.call(0)
    assert_equal "candidates_generated", lower_result["status"]
    lower_candidates = lower_result.fetch("candidates").to_h do |candidate|
      [candidate.fetch("candidate_id"), G.amount_candidate(candidate).fetch("eval")]
    end
    assert_equal true, lower_candidates.fetch("cand_lower_bound_1").call(1)
    assert_equal false, lower_candidates.fetch("cand_lower_bound_1").call(0)
    assert_equal false, lower_candidates.fetch("cand_closed_interval").call(1)
    assert_equal true, lower_candidates.fetch("cand_closed_interval").call(10)

    upper_result = synthesize.call(30)
    assert_equal "candidates_generated", upper_result["status"]
    upper_candidates = upper_result.fetch("candidates").to_h do |candidate|
      [candidate.fetch("candidate_id"), G.amount_candidate(candidate).fetch("eval")]
    end
    assert_equal true, upper_candidates.fetch("cand_upper_bound_29").call(29)
    assert_equal false, upper_candidates.fetch("cand_upper_bound_29").call(30)
  end

  def test_negative_rejects_empty_precond_enumerated_tautology_test_id_and_self_claim
    base = {
      "candidate_id" => "c_bad",
      "source_kind" => "real_ai_generated",
      "operation" => "NeutralAmountApprovalRule.approvable?",
      "types" => { "amount_yen" => "integer" },
      "precondition" => "amount_yen.is_a?(Integer)",
      "postcondition_expr" => "0 <= amount_yen && amount_yen <= 100000",
      "observed_target" => "return_value",
      "evidence_ids" => ["e1"],
      "assumptions" => [],
      "underspecified_regions" => ["non-integer inputs"],
      "normative_approved" => false
    }

    r1 = G.validate_and_filter_candidate(base.merge("precondition" => "false"), known_inputs: [0, 50_000, 100_000])
    assert_equal false, r1["accepted"]
    assert_includes r1["rejection_reasons"], "empty_precondition"

    r2 = G.validate_and_filter_candidate(base.merge("postcondition_expr" => "[0, 50000, 100000].include?(amount_yen)"), known_inputs: [0, 50_000, 100_000])
    assert_equal false, r2["accepted"]
    assert_includes r2["rejection_reasons"], "enumerated_known_examples_only"

    r3 = G.validate_and_filter_candidate(base.merge("postcondition_expr" => "true"), known_inputs: [0, 50_000, 100_000])
    assert_equal false, r3["accepted"]
    assert_includes r3["rejection_reasons"], "tautology_any_output"

    r4 = G.validate_and_filter_candidate(base.merge("postcondition_expr" => "example_id == 'ex1'"), known_inputs: [0, 50_000, 100_000])
    assert_equal false, r4["accepted"]
    assert_includes r4["rejection_reasons"], "references_test_id"

    r5 = G.validate_and_filter_candidate(base.merge("normative_approved" => true), known_inputs: [0, 50_000, 100_000])
    assert_equal false, r5["accepted"]
    assert_includes r5["rejection_reasons"], "self_claimed_approval_or_proof"
  end

  def test_negative_contradictory_expectations_report_minimal_conflict_subset
    conflicting = [
      {
        "expectation_id" => "ex1:exp1",
        "operation" => { "args" => [50_000] },
        "matcher" => { "polarity" => "to", "name" => "eq" },
        "expected_value" => true,
        "extraction_status" => "extracted",
        "hypothesis_only" => false
      },
      {
        "expectation_id" => "ex2:exp1",
        "operation" => { "args" => [50_000] },
        "matcher" => { "polarity" => "to", "name" => "eq" },
        "expected_value" => false,
        "extraction_status" => "extracted",
        "hypothesis_only" => false
      }
    ]

    res = synthesize_candidates(expectations: conflicting, target: { "class" => "Rule", "method" => "ok?" })
    assert_equal "contradictory_expectations", res["status"]
    assert_empty res["candidates"]
    assert_equal %w[ex1:exp1 ex2:exp1], res.dig("contradiction_subset", 0, "expectation_ids").sort
  end

  def test_malformed_candidate_values_are_rejected_without_raising
    [nil, [], "candidate", 7].each do |raw_candidate|
      result = G.validate_and_filter_candidate(raw_candidate)

      assert_equal false, result.fetch("accepted"), raw_candidate.inspect
      assert_equal ["candidate_must_be_object"], result.fetch("rejection_reasons")
      assert_equal({}, result.fetch("candidate"))
    end
  end

  def test_minitest_equal_and_refute_equal_expectations_are_checked_for_conflicts
    base = {
      "operation" => { "args" => [50_000] },
      "extraction_status" => "extracted",
      "hypothesis_only" => false
    }
    conflicting = [
      base.merge("expectation_id" => "minitest:positive",
                 "matcher" => { "polarity" => "to", "name" => "assert_equal" }, "expected_value" => true),
      base.merge("expectation_id" => "minitest:negative",
                 "matcher" => { "polarity" => "not_to", "name" => "refute_equal" }, "expected_value" => true)
    ]

    result = synthesize_candidates(expectations: conflicting, target: { "class" => "Rule", "method" => "ok?" })

    assert_equal "contradictory_expectations", result["status"]
    assert_equal %w[minitest:negative minitest:positive],
      result.dig("contradiction_subset", 0, "expectation_ids").sort
  end

  def test_identical_inputs_for_different_targets_are_not_reported_as_a_conflict
    rows = [
      { "expectation_id" => "policy:allowed", "operation" => { "receiver" => "Policy", "method" => "allowed?", "args" => [7] },
        "matcher" => { "polarity" => "to", "name" => "eq" }, "expected_value" => true,
        "extraction_status" => "extracted", "execution_status" => "passed", "runtime_match_status" => "matched" },
      { "expectation_id" => "policy:blocked", "operation" => { "receiver" => "Policy", "method" => "blocked?", "args" => [7] },
        "matcher" => { "polarity" => "to", "name" => "eq" }, "expected_value" => false,
        "extraction_status" => "extracted", "execution_status" => "passed", "runtime_match_status" => "matched" }
    ]

    assert_empty G.find_contradictions(rows)
  end

  def test_same_target_and_input_conflict_remains_detected
    rows = [
      { "expectation_id" => "policy:allowed", "operation" => { "receiver" => "Policy", "method" => "allowed?", "args" => [7] },
        "matcher" => { "polarity" => "to", "name" => "eq" }, "expected_value" => true,
        "extraction_status" => "extracted", "execution_status" => "passed", "runtime_match_status" => "matched" },
      { "expectation_id" => "policy:allowed-not", "operation" => { "receiver" => "Policy", "method" => "allowed?", "args" => [7] },
        "matcher" => { "polarity" => "to", "name" => "eq" }, "expected_value" => false,
        "extraction_status" => "extracted", "execution_status" => "passed", "runtime_match_status" => "matched" }
    ]

    assert_equal ["policy:allowed", "policy:allowed-not"],
                 G.find_contradictions(rows).first.fetch("expectation_ids")
  end

  def test_integer_include_expectations_detect_overlapping_positive_and_negative_members
    rows = [
      { "expectation_id" => "include-required", "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [1] },
        "matcher" => { "name" => "include", "polarity" => "to" }, "expected_members" => [2, 4],
        "extraction_status" => "extracted", "execution_status" => "passed", "runtime_match_status" => "matched" },
      { "expectation_id" => "include-forbidden", "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [1] },
        "matcher" => { "name" => "include", "polarity" => "not_to" }, "expected_members" => [4, 9],
        "extraction_status" => "extracted", "execution_status" => "passed", "runtime_match_status" => "matched" },
      { "expectation_id" => "include-other-target", "operation" => { "receiver" => "Catalog", "method" => "other_codes", "args" => [1] },
        "matcher" => { "name" => "include", "polarity" => "not_to" }, "expected_members" => [2],
        "extraction_status" => "extracted", "execution_status" => "passed", "runtime_match_status" => "matched" }
    ]

    conflicts = G.find_contradictions(rows)

    assert_equal 1, conflicts.length
    assert_equal "positive_and_negative_include_contradiction", conflicts.first.fetch("reason")
    assert_equal 4, conflicts.first.fetch("member")
    assert_equal %w[include-forbidden include-required], conflicts.first.fetch("expectation_ids").sort

    non_overlapping = rows.take(2).map do |row|
      row.merge("expected_members" => (row.dig("matcher", "polarity") == "to" ? [2] : [9]))
    end
    assert_empty G.find_contradictions(non_overlapping)

    minitest_rows = rows.take(2).map do |row|
      name = row.dig("matcher", "polarity") == "to" ? "assert_includes" : "refute_includes"
      row.merge("matcher" => { "name" => name, "polarity" => row.dig("matcher", "polarity") })
    end
    minitest_conflict = G.find_contradictions(minitest_rows)
    assert_equal 1, minitest_conflict.length
    assert_equal "positive_and_negative_include_contradiction", minitest_conflict.first.fetch("reason")
    assert_equal 4, minitest_conflict.first.fetch("member")
  end

  def test_integer_collection_include_synthesizes_and_proves_constant_array_hypothesis
    rows = [
      { "expectation_id" => "codes-positive", "example_id" => "codes-positive-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [1] },
        "matcher" => { "name" => "include", "polarity" => "to" }, "expected_members" => [2],
        "expected_value" => 2, "observed_value" => [1, 2, 4], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "codes-positive", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [1, 2, 4],
                                  "sample" => { "args" => [1] } }] },
      { "expectation_id" => "codes-negative", "example_id" => "codes-negative-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [3] },
        "matcher" => { "name" => "include", "polarity" => "not_to" }, "expected_members" => [9],
        "expected_value" => 9, "observed_value" => [1, 2, 4], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "codes-negative", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [1, 2, 4],
                                  "sample" => { "args" => [3] } }] }
    ]

    result = synthesize_candidates(expectations: rows, target: { "class" => "Catalog", "method" => "codes" })

    assert_equal "candidates_generated", result.fetch("status")
    assert_equal "integer_collection_return", result.fetch("candidate_family")
    assert_equal "constant_output_only", result.fetch("scope")
    candidate = result.fetch("candidates").fetch(0)
    assert_equal [1, 2, 4], candidate.fetch("outputs").fetch(0)
    generated, theorem_names = G.candidate_consistency_lean_source(result)
    assert_equal 4, theorem_names.length
    assert_includes generated, "List Int"
    assert_includes generated, "satisfies_matcher_1"

    proof = G.prove_candidate_training_consistency(result)
    assert_equal "lean_checked", proof.fetch("status"), proof.inspect
    assert_equal theorem_names, proof.fetch("theorem_names")
    assert_empty proof.fetch("missing_theorem_reports")
    assert_empty proof.fetch("forbidden_axioms")

    holdout = {
      "expectation_id" => "codes-heldout", "example_id" => "codes-heldout-example",
      "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [5] },
      "matcher" => { "name" => "include", "polarity" => "to" }, "expected_members" => [4],
      "expected_value" => 4, "observed_value" => [1, 2, 4], "extraction_status" => "extracted",
      "execution_status" => "passed", "runtime_match_status" => "matched",
      "runtime_evidence" => [{ "execution_id" => "codes-heldout", "outcome" => "passed",
                                "target_serializable" => true, "observed_value" => [1, 2, 4],
                                "sample" => { "args" => [5] } }]
    }
    matched = G.apply_finite_holdout(
      synthesize_candidates(expectations: rows, target: { "class" => "Catalog", "method" => "codes" }),
      expectations: [holdout], target: { "class" => "Catalog", "method" => "codes" }
    )
    assert_equal "matched_on_holdout", matched.dig("holdout_evaluation", "status")
    refute_equal true, matched["normative_approved"]

    counterexample = G.apply_finite_holdout(
      synthesize_candidates(expectations: rows, target: { "class" => "Catalog", "method" => "codes" }),
      expectations: [holdout.merge("observed_value" => [2, 4], "runtime_evidence" => [holdout.fetch("runtime_evidence").first.merge("observed_value" => [2, 4])])],
      target: { "class" => "Catalog", "method" => "codes" }
    )
    assert_equal "counterexample", counterexample.dig("holdout_evaluation", "candidate_results", 0, "status")
    assert_equal "no_candidates_survived_holdout", counterexample.fetch("status")

    artifact = synthesize_candidates(expectations: rows, target: { "class" => "Catalog", "method" => "codes" })
    assert G.valid_integer_collection_return_holdout_set?(artifact, artifact.fetch("candidates"))
    forged = Marshal.load(Marshal.dump(artifact))
    forged.fetch("training_examples_checked").first["members"] = [99]
    refute G.valid_integer_collection_return_holdout_set?(forged, forged.fetch("candidates"))
    forged_metadata = Marshal.load(Marshal.dump(artifact))
    forged_metadata.fetch("candidates").first["normative_approved"] = true
    forged_metadata.fetch("provenance")["output_digest"] = Digest::SHA256.hexdigest(JSON.generate(forged_metadata.fetch("candidates")))
    refute G.valid_integer_collection_return_holdout_set?(forged_metadata, forged_metadata.fetch("candidates"))

    varying = rows.each_with_index.map do |row, index|
      observed = index.zero? ? [1, 2, 4] : [2, 3]
      row.merge("observed_value" => observed,
                "runtime_evidence" => [row.fetch("runtime_evidence").first.merge("observed_value" => observed)])
    end
    unsupported = synthesize_candidates(expectations: varying, target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "unsupported_expectations", unsupported.fetch("status")
    assert_equal "non_constant_collection_outputs_outside_supported_family", unsupported.fetch("reason")
    assert_empty unsupported.fetch("candidates")

    missing_trace = rows.map { |row| row.reject { |key, _value| key == "runtime_evidence" } }
    missing_trace_result = synthesize_candidates(expectations: missing_trace, target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "unsupported_expectations", missing_trace_result.fetch("status")
    refute_equal "integer_collection_return", missing_trace_result["candidate_family"]
    mismatched_trace = Marshal.load(Marshal.dump(rows))
    mismatched_trace.first.fetch("runtime_evidence").first["observed_value"] = [2, 99]
    mismatched_trace_result = synthesize_candidates(expectations: mismatched_trace, target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "unsupported_expectations", mismatched_trace_result.fetch("status")
    refute_equal "integer_collection_return", mismatched_trace_result["candidate_family"]
  end

  def test_integer_collection_constant_candidate_accepts_serializable_non_integer_inputs
    rows = [
      { "expectation_id" => "codes-alpha", "example_id" => "alpha-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => ["alpha"] },
        "matcher" => { "name" => "include", "polarity" => "to" }, "expected_members" => [2],
        "expected_value" => 2, "observed_value" => [2, 4], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "codes-alpha", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [2, 4],
                                  "sample" => { "args" => ["alpha"] } }] },
      { "expectation_id" => "codes-beta", "example_id" => "beta-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => ["beta"] },
        "matcher" => { "name" => "include", "polarity" => "not_to" }, "expected_members" => [9],
        "expected_value" => 9, "observed_value" => [2, 4], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "codes-beta", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [2, 4],
                                  "sample" => { "args" => ["beta"] } }] }
    ]

    result = synthesize_candidates(expectations: rows, target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "candidates_generated", result.fetch("status")
    assert_equal "integer_collection_return", result.fetch("candidate_family")
    assert_equal "lean_checked", G.prove_candidate_training_consistency(result).fetch("status")

    holdout = rows.first.merge("expectation_id" => "codes-gamma", "example_id" => "gamma-example",
                               "execution_status" => "passed", "runtime_match_status" => "matched",
                               "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => ["gamma"] },
                               "runtime_evidence" => [{ "execution_id" => "codes-gamma", "outcome" => "passed",
                                                         "target_serializable" => true, "observed_value" => [2, 4],
                                                         "sample" => { "args" => ["gamma"] } }])
    matched = G.apply_finite_holdout(result, expectations: [holdout], target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "matched_on_holdout", matched.dig("holdout_evaluation", "status")
  end

  def test_minitest_positive_and_negative_include_conflict_stops_candidate_generation
    rows = [
      { "expectation_id" => "minitest-required", "example_id" => "same-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => ["alpha"] },
        "matcher" => { "name" => "assert_includes", "polarity" => "to" }, "expected_members" => [4],
        "expected_value" => 4, "observed_value" => [2, 4], "extraction_status" => "extracted",
        "execution_status" => "passed", "runtime_match_status" => "matched",
        "runtime_evidence" => [{ "execution_id" => "minitest-required", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [2, 4],
                                  "sample" => { "args" => ["alpha"] } }] },
      { "expectation_id" => "minitest-forbidden", "example_id" => "same-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => ["alpha"] },
        "matcher" => { "name" => "refute_includes", "polarity" => "not_to" }, "expected_members" => [4],
        "expected_value" => 4, "observed_value" => [2, 4], "extraction_status" => "extracted",
        "execution_status" => "passed", "runtime_match_status" => "matched",
        "runtime_evidence" => [{ "execution_id" => "minitest-forbidden", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [2, 4],
                                  "sample" => { "args" => ["alpha"] } }] }
    ]

    result = synthesize_candidates(expectations: rows, target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "contradictory_expectations", result.fetch("status")
    assert_empty result.fetch("candidates")
    conflict = result.fetch("contradiction_subset").find do |entry|
      entry["reason"] == "positive_and_negative_include_contradiction"
    end
    refute_nil conflict
    assert_equal 4, conflict.fetch("member")
    assert_equal %w[minitest-forbidden minitest-required], conflict.fetch("expectation_ids").sort
  end

  def test_multi_member_negative_include_requires_every_member_to_be_absent
    rows = [
      { "expectation_id" => "codes-required", "example_id" => "required-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => ["alpha"] },
        "matcher" => { "name" => "include", "polarity" => "to" }, "expected_members" => [2, 4],
        "expected_value" => [2, 4], "observed_value" => [2, 4], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "codes-required", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [2, 4],
                                  "sample" => { "args" => ["alpha"] } }] },
      { "expectation_id" => "codes-forbidden-absent", "example_id" => "forbidden-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => ["beta"] },
        "matcher" => { "name" => "include", "polarity" => "not_to" }, "expected_members" => [8, 9],
        "expected_value" => [8, 9], "observed_value" => [2, 4], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "codes-forbidden-absent", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [2, 4],
                                  "sample" => { "args" => ["beta"] } }] }
    ]

    result = synthesize_candidates(expectations: rows, target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "candidates_generated", result.fetch("status")
    proof = G.prove_candidate_training_consistency(result)
    assert_equal "lean_checked", proof.fetch("status"), proof["stderr"]
    assert_equal 4, proof.fetch("theorem_names").length
    source, = G.candidate_consistency_lean_source(result)
    assert_includes source, "([8, 9] : List Int).all (fun member => !(candidate_0.contains member)) = true"
  end

  def test_integer_collection_singleton_input_function_generalizes_varying_outputs
    rows = [
      { "expectation_id" => "identity-positive", "example_id" => "identity-positive-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [2] },
        "matcher" => { "name" => "include", "polarity" => "to" }, "expected_members" => [2],
        "expected_value" => 2, "observed_value" => [2], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "identity-positive", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [2],
                                  "sample" => { "args" => [2] } }] },
      { "expectation_id" => "identity-negative", "example_id" => "identity-negative-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [9] },
        "matcher" => { "name" => "include", "polarity" => "not_to" }, "expected_members" => [2],
        "expected_value" => 2, "observed_value" => [9], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "identity-negative", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [9],
                                  "sample" => { "args" => [9] } }] }
    ]

    result = synthesize_candidates(expectations: rows, target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "candidates_generated", result.fetch("status")
    assert_equal "singleton_input", result.fetch("scope")
    assert_equal "integer_collection_singleton_input", result.dig("candidates", 0, "candidate_kind")
    source, theorem_names = G.candidate_consistency_lean_source(result)
    assert_equal 4, theorem_names.length
    assert_includes source, "def candidate_0 (input_0 : Int) : List Int := [input_0]"
    proof = G.prove_candidate_training_consistency(result)
    assert_equal "lean_checked", proof.fetch("status"), proof.inspect
    holdout = rows.first.merge(
      "expectation_id" => "identity-heldout", "example_id" => "identity-heldout-example",
      "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [12] },
      "expected_members" => [12], "expected_value" => 12, "observed_value" => [12],
      "execution_status" => "passed", "runtime_match_status" => "matched",
      "runtime_evidence" => [{ "execution_id" => "identity-heldout", "outcome" => "passed",
                                "target_serializable" => true, "observed_value" => [12],
                                "sample" => { "args" => [12] } }]
    )
    evaluated = G.apply_finite_holdout(result, expectations: [holdout], target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "matched_on_holdout", evaluated.dig("holdout_evaluation", "status"), evaluated.inspect
    assert_equal [12], evaluated.dig("holdout_evaluation", "candidate_results", 0, "predictions", 0, "predicted")

    one_row = synthesize_candidates(expectations: [rows.first], target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "multiple_candidates", one_row.dig("ambiguity", "status")
    assert_equal %w[integer_collection_singleton_input constant_integer_collection_return],
                 one_row.fetch("candidates").map { |candidate| candidate.fetch("candidate_kind") }
    constant_candidate_id = one_row.fetch("candidates").last.fetch("candidate_id")
    proof = G.prove_candidate_training_consistency(one_row)
    assert_equal "lean_checked", proof.fetch("status"), proof.inspect
    discriminated = G.apply_finite_holdout(one_row, expectations: [holdout], target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "holdout_discriminated_candidates", discriminated.dig("holdout_evaluation", "status")
    assert_equal [constant_candidate_id], discriminated.fetch("holdout_rejected_candidate_ids")
    assert_equal ["integer_collection_singleton_input"], discriminated.fetch("candidates").map { |candidate| candidate.fetch("candidate_kind") }
  end

  def test_integer_collection_range_from_zero_function_generalizes_and_proves
    outputs = { 2 => (0..2).to_a, 4 => (0..4).to_a }
    rows = [
      { "expectation_id" => "range-positive", "example_id" => "range-positive-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [2] },
        "matcher" => { "name" => "include", "polarity" => "to" }, "expected_members" => [2],
        "expected_value" => 2, "observed_value" => outputs.fetch(2), "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "range-positive", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => outputs.fetch(2),
                                  "sample" => { "args" => [2] } }] },
      { "expectation_id" => "range-negative", "example_id" => "range-negative-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [4] },
        "matcher" => { "name" => "include", "polarity" => "not_to" }, "expected_members" => [8, 9],
        "expected_value" => [8, 9], "observed_value" => outputs.fetch(4), "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "range-negative", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => outputs.fetch(4),
                                  "sample" => { "args" => [4] } }] },
      { "expectation_id" => "range-below-zero", "example_id" => "range-below-zero-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [-1] },
        "matcher" => { "name" => "include", "polarity" => "not_to" }, "expected_members" => [0],
        "expected_value" => 0, "observed_value" => [], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "range-below-zero", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [],
                                  "sample" => { "args" => [-1] } }] }
    ]

    result = synthesize_candidates(expectations: rows, target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "candidates_generated", result.fetch("status")
    assert_equal "range_from_zero", result.fetch("scope")
    assert_equal "integer_collection_range_from_zero", result.dig("candidates", 0, "candidate_kind")
    source, theorem_names = G.candidate_consistency_lean_source(result)
    assert_equal 6, theorem_names.length
    assert_includes source, "List.range (input_0.toNat + 1)"
    proof = G.prove_candidate_training_consistency(result)
    assert_equal "lean_checked", proof.fetch("status"), proof.inspect

    holdout_output = (0..6).to_a
    holdout = rows.first.merge(
      "expectation_id" => "range-heldout", "example_id" => "range-heldout-example",
      "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [6] },
      "expected_members" => [6], "expected_value" => 6, "observed_value" => holdout_output,
      "execution_status" => "passed", "runtime_match_status" => "matched",
      "runtime_evidence" => [{ "execution_id" => "range-heldout", "outcome" => "passed",
                                "target_serializable" => true, "observed_value" => holdout_output,
                                "sample" => { "args" => [6] } }]
    )
    evaluated = G.apply_finite_holdout(result, expectations: [holdout], target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "matched_on_holdout", evaluated.dig("holdout_evaluation", "status"), evaluated.inspect
    assert_equal holdout_output, evaluated.dig("holdout_evaluation", "candidate_results", 0, "predictions", 0, "predicted")
  end

  def test_integer_collection_positive_step_range_function_generalizes_and_proves
    rows = [
      { "expectation_id" => "step-range-five", "example_id" => "step-range-five-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [5] },
        "matcher" => { "name" => "include", "polarity" => "to" }, "expected_members" => [4],
        "expected_value" => 4, "observed_value" => [0, 2, 4], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "step-range-five", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [0, 2, 4],
                                  "sample" => { "args" => [5] } }] },
      { "expectation_id" => "step-range-eight", "example_id" => "step-range-eight-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [8] },
        "matcher" => { "name" => "include", "polarity" => "not_to" }, "expected_members" => [9, 10],
        "expected_value" => [9, 10], "observed_value" => [0, 2, 4, 6, 8], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "step-range-eight", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [0, 2, 4, 6, 8],
                                  "sample" => { "args" => [8] } }] },
      { "expectation_id" => "step-range-negative", "example_id" => "step-range-negative-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [-1] },
        "matcher" => { "name" => "include", "polarity" => "not_to" }, "expected_members" => [0],
        "expected_value" => 0, "observed_value" => [], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "step-range-negative", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [],
                                  "sample" => { "args" => [-1] } }] }
    ]
    result = synthesize_candidates(expectations: rows, target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "integer_collection_range_by_step", result.dig("candidates", 0, "candidate_kind")
    assert_equal 2, result.dig("candidates", 0, "step")
    source, theorem_names = G.candidate_consistency_lean_source(result)
    assert_equal 6, theorem_names.length
    assert_includes source, "List.range (input_0.toNat / 2 + 1)"
    proof = G.prove_candidate_training_consistency(result)
    assert_equal "lean_checked", proof.fetch("status"), proof.inspect

    near_miss = Marshal.load(Marshal.dump(rows))
    near_miss[1]["observed_value"] = [0, 2, 4, 6, 9]
    near_miss[1].dig("runtime_evidence", 0)["observed_value"] = [0, 2, 4, 6, 9]
    rejected = synthesize_candidates(expectations: near_miss, target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "inconsistent_runtime_evidence", rejected.fetch("status")
    assert_empty rejected.fetch("candidates")

    holdout = rows.first.merge(
      "expectation_id" => "step-range-heldout", "example_id" => "step-range-heldout-example",
      "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [7] },
      "expected_members" => [6], "expected_value" => 6, "observed_value" => [0, 2, 4, 6],
      "execution_status" => "passed", "runtime_match_status" => "matched",
      "runtime_evidence" => [{ "execution_id" => "step-range-heldout", "outcome" => "passed",
                                "target_serializable" => true, "observed_value" => [0, 2, 4, 6],
                                "sample" => { "args" => [7] } }]
    )
    evaluated = G.apply_finite_holdout(result, expectations: [holdout], target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "matched_on_holdout", evaluated.dig("holdout_evaluation", "status"), evaluated.inspect
    assert_equal [0, 2, 4, 6], evaluated.dig("holdout_evaluation", "candidate_results", 0, "predictions", 0, "predicted")
  end

  def test_single_step_range_observation_preserves_constant_ambiguity_until_holdout
    row = {
      "expectation_id" => "step-single", "example_id" => "step-single-example",
      "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [5] },
      "matcher" => { "name" => "include", "polarity" => "to" }, "expected_members" => [4],
      "expected_value" => 4, "observed_value" => [0, 2, 4], "extraction_status" => "extracted",
      "runtime_evidence" => [{ "execution_id" => "step-single", "outcome" => "passed",
        "target_serializable" => true, "observed_value" => [0, 2, 4], "sample" => { "args" => [5] } }]
    }
    result = synthesize_candidates(expectations: [row], target: { "class" => "Catalog", "method" => "codes" })
    assert_equal %w[integer_collection_range_by_step constant_integer_collection_return], result.fetch("candidates").map { |candidate| candidate.fetch("candidate_kind") }
    assert_equal "multiple_candidates", result.dig("ambiguity", "status")
    source, theorem_names = G.candidate_consistency_lean_source(result)
    assert_equal 4, theorem_names.length
    proof = G.prove_candidate_training_consistency(result)
    assert_equal "lean_checked", proof.fetch("status"), proof.inspect

    holdout_output = [0, 2, 4, 6]
    holdout = row.merge(
      "expectation_id" => "step-heldout-single", "example_id" => "step-heldout-single-example",
      "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [7] },
      "expected_members" => [6], "expected_value" => 6, "observed_value" => holdout_output,
      "execution_status" => "passed", "runtime_match_status" => "matched",
      "runtime_evidence" => [{ "execution_id" => "step-heldout-single", "outcome" => "passed",
        "target_serializable" => true, "observed_value" => holdout_output, "sample" => { "args" => [7] } }]
    )
    evaluated = G.apply_finite_holdout(result, expectations: [holdout], target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "holdout_discriminated_candidates", evaluated.dig("holdout_evaluation", "status")
    assert_equal ["integer_collection_range_by_step"], evaluated.fetch("candidates").map { |candidate| candidate.fetch("candidate_kind") }
    assert_equal [0, 2, 4, 6], evaluated.dig("holdout_evaluation", "candidate_results", 0, "predictions", 0, "predicted")
  end

  def test_integer_collection_affine_tuple_function_generalizes_and_proves
    rows = [
      { "expectation_id" => "affine-array-one", "example_id" => "affine-array-one-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [1] },
        "matcher" => { "name" => "include", "polarity" => "to" }, "expected_members" => [1, 3],
        "expected_value" => [1, 3], "observed_value" => [1, 3], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "affine-array-one", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [1, 3],
                                  "sample" => { "args" => [1] } }] },
      { "expectation_id" => "affine-array-three", "example_id" => "affine-array-three-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [3] },
        "matcher" => { "name" => "include", "polarity" => "not_to" }, "expected_members" => [4, 8],
        "expected_value" => [4, 8], "observed_value" => [3, 7], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "affine-array-three", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [3, 7],
                                  "sample" => { "args" => [3] } }] },
      { "expectation_id" => "affine-array-five", "example_id" => "affine-array-five-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [5] },
        "matcher" => { "name" => "include", "polarity" => "to" }, "expected_members" => [5, 11],
        "expected_value" => [5, 11], "observed_value" => [5, 11], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "affine-array-five", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [5, 11],
                                  "sample" => { "args" => [5] } }] }
    ]
    underdetermined = synthesize_candidates(expectations: rows.first(2), target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "candidates_generated", underdetermined.fetch("status")
    assert_equal "integer_collection_affine_map", underdetermined.dig("candidates", 0, "candidate_kind")
    assert_equal [[1, 0], [2, 1]], underdetermined.dig("candidates", 0, "affine_offsets")
    two_point_proof = G.prove_candidate_training_consistency(underdetermined)
    assert_equal "lean_checked", two_point_proof.fetch("status"), two_point_proof.inspect
    two_point_holdout = rows.last.merge(
      "execution_status" => "passed", "runtime_match_status" => "matched"
    )
    two_point_evaluated = G.apply_finite_holdout(
      underdetermined, expectations: [two_point_holdout], target: { "class" => "Catalog", "method" => "codes" }
    )
    assert_equal "matched_on_holdout", two_point_evaluated.dig("holdout_evaluation", "status")
    assert_equal [5, 11], two_point_evaluated.dig("holdout_evaluation", "candidate_results", 0, "predictions", 0, "predicted")

    nonintegral_slope = [rows[0], rows[2]].map.with_index do |row, index|
      copy = Marshal.load(Marshal.dump(row))
      input = index.zero? ? 0 : 2
      output = index.zero? ? [0, 1] : [1, 4]
      copy["expectation_id"] = "nonintegral-affine-#{index}"
      copy["example_id"] = "nonintegral-affine-example-#{index}"
      copy["operation"]["args"] = [input]
      copy["observed_value"] = output
      copy["expected_members"] = [output.last]
      copy["expected_value"] = output.last
      copy["runtime_evidence"] = [{ "execution_id" => copy.fetch("expectation_id"), "outcome" => "passed",
        "target_serializable" => true, "observed_value" => output, "sample" => { "args" => [input] } }]
      copy
    end
    rejected_fractional = synthesize_candidates(expectations: nonintegral_slope, target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "unsupported_expectations", rejected_fractional.fetch("status")
    assert_empty rejected_fractional.fetch("candidates")

    result = synthesize_candidates(expectations: rows, target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "integer_collection_affine_map", result.dig("candidates", 0, "candidate_kind")
    assert_equal [[1, 0], [2, 1]], result.dig("candidates", 0, "affine_offsets")
    source, theorem_names = G.candidate_consistency_lean_source(result)
    assert_equal 6, theorem_names.length
    assert_includes source, "def candidate_0 (input_0 : Int) : List Int := [(1 * input_0 + 0), (2 * input_0 + 1)]"
    proof = G.prove_candidate_training_consistency(result)
    assert_equal "lean_checked", proof.fetch("status"), proof.inspect
    forged = Marshal.load(Marshal.dump(result))
    forged_candidate = forged.fetch("candidates").first
    forged_candidate["affine_offsets"][1][1] = 2
    forged_candidate["candidate_id"] = "cand_integer_collection_affine_#{Digest::SHA256.hexdigest(JSON.generate([%w[Catalog codes], forged_candidate.fetch("affine_offsets")]))[0, 12]}"
    forged["surviving_candidate_ids"] = [forged_candidate.fetch("candidate_id")]
    forged.dig("provenance")["output_digest"] = Digest::SHA256.hexdigest(JSON.generate(forged.fetch("candidates")))
    assert_nil G.candidate_consistency_lean_source(forged)

    holdout = rows.first.merge(
      "expectation_id" => "affine-array-heldout", "example_id" => "affine-array-heldout-example",
      "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [7] },
      "expected_members" => [7, 15], "expected_value" => [7, 15], "observed_value" => [7, 15],
      "execution_status" => "passed", "runtime_match_status" => "matched",
      "runtime_evidence" => [{ "execution_id" => "affine-array-heldout", "outcome" => "passed",
                                "target_serializable" => true, "observed_value" => [7, 15],
                                "sample" => { "args" => [7] } }]
    )
    evaluated = G.apply_finite_holdout(result, expectations: [holdout], target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "matched_on_holdout", evaluated.dig("holdout_evaluation", "status"), evaluated.inspect
    assert_equal [7, 15], evaluated.dig("holdout_evaluation", "candidate_results", 0, "predictions", 0, "predicted")

    counterexample = holdout.merge(
      "expectation_id" => "affine-array-counterexample", "example_id" => "affine-array-counterexample-example",
      "expected_members" => [7, 15], "expected_value" => [7, 15], "observed_value" => [7, 15, 99],
      "runtime_evidence" => [{ "execution_id" => "affine-array-counterexample", "outcome" => "passed",
                                "target_serializable" => true, "observed_value" => [7, 15, 99],
                                "sample" => { "args" => [7] } }]
    )
    rejected = G.apply_finite_holdout(result, expectations: [counterexample], target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "holdout_discriminated_candidates", rejected.dig("holdout_evaluation", "status")
    assert_equal "counterexample", rejected.dig("holdout_evaluation", "candidate_results", 0, "status")
    assert_equal "no_candidates_survived_holdout", rejected.fetch("status")
  end

  def test_integer_collection_affine_tuple_supports_negative_slopes_and_reverse_training_order
    rows = [
      { "expectation_id" => "descending-affine-five", "example_id" => "descending-affine-five-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [5] },
        "matcher" => { "name" => "include", "polarity" => "to" }, "expected_members" => [-2, -10],
        "expected_value" => [-2, -10], "observed_value" => [-2, -10], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "descending-affine-five", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [-2, -10],
                                  "sample" => { "args" => [5] } }] },
      { "expectation_id" => "descending-affine-three", "example_id" => "descending-affine-three-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [3] },
        "matcher" => { "name" => "include", "polarity" => "to" }, "expected_members" => [0, -6],
        "expected_value" => [0, -6], "observed_value" => [0, -6], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "descending-affine-three", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [0, -6],
                                  "sample" => { "args" => [3] } }] },
      { "expectation_id" => "descending-affine-one", "example_id" => "descending-affine-one-example",
        "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [1] },
        "matcher" => { "name" => "include", "polarity" => "to" }, "expected_members" => [2, -2],
        "expected_value" => [2, -2], "observed_value" => [2, -2], "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "descending-affine-one", "outcome" => "passed",
                                  "target_serializable" => true, "observed_value" => [2, -2],
                                  "sample" => { "args" => [1] } }] }
    ]
    result = synthesize_candidates(expectations: rows, target: { "class" => "Catalog", "method" => "codes" })
    assert_equal [[-1, 3], [-2, 0]], result.dig("candidates", 0, "affine_offsets")
    proof = G.prove_candidate_training_consistency(result)
    assert_equal "lean_checked", proof.fetch("status"), proof.inspect

    holdout = rows.first.merge(
      "expectation_id" => "descending-affine-heldout", "example_id" => "descending-affine-heldout-example",
      "operation" => { "receiver" => "Catalog", "method" => "codes", "args" => [7] },
      "expected_members" => [-4, -14], "expected_value" => [-4, -14], "observed_value" => [-4, -14],
      "execution_status" => "passed", "runtime_match_status" => "matched",
      "runtime_evidence" => [{ "execution_id" => "descending-affine-heldout", "outcome" => "passed",
                                "target_serializable" => true, "observed_value" => [-4, -14],
                                "sample" => { "args" => [7] } }]
    )
    evaluated = G.apply_finite_holdout(result, expectations: [holdout], target: { "class" => "Catalog", "method" => "codes" })
    assert_equal "matched_on_holdout", evaluated.dig("holdout_evaluation", "status"), evaluated.inspect
    assert_equal [-4, -14], evaluated.dig("holdout_evaluation", "candidate_results", 0, "predictions", 0, "predicted")
  end

  def test_singleton_array_affine_function_generalizes_and_proves
    rows = [1, 3].map do |input|
      output = [2 * input + 1]
      { "expectation_id" => "affine-singleton-#{input}", "example_id" => "affine-singleton-example-#{input}",
        "operation" => { "receiver" => "Catalog", "method" => "code", "args" => [input] },
        "matcher" => { "name" => "include", "polarity" => "to" }, "expected_members" => output,
        "expected_value" => output, "observed_value" => output, "extraction_status" => "extracted",
        "runtime_evidence" => [{ "execution_id" => "affine-singleton-#{input}", "outcome" => "passed",
          "target_serializable" => true, "observed_value" => output, "sample" => { "args" => [input] } }] }
    end
    result = synthesize_candidates(expectations: rows, target: { "class" => "Catalog", "method" => "code" })
    assert_equal "integer_collection_affine_map", result.dig("candidates", 0, "candidate_kind")
    assert_equal [[2, 1]], result.dig("candidates", 0, "affine_offsets")
    source, theorem_names = G.candidate_consistency_lean_source(result)
    assert_equal 4, theorem_names.length
    assert_includes source, "[(2 * input_0 + 1)]"
    proof = G.prove_candidate_training_consistency(result)
    assert_equal "lean_checked", proof.fetch("status"), proof.inspect

    holdout_output = [15]
    holdout = rows.last.merge(
      "expectation_id" => "affine-singleton-heldout", "example_id" => "affine-singleton-heldout-example",
      "operation" => { "receiver" => "Catalog", "method" => "code", "args" => [7] },
      "expected_members" => holdout_output, "expected_value" => holdout_output, "observed_value" => holdout_output,
      "execution_status" => "passed", "runtime_match_status" => "matched",
      "runtime_evidence" => [{ "execution_id" => "affine-singleton-heldout", "outcome" => "passed",
        "target_serializable" => true, "observed_value" => holdout_output, "sample" => { "args" => [7] } }]
    )
    evaluated = G.apply_finite_holdout(result, expectations: [holdout], target: { "class" => "Catalog", "method" => "code" })
    assert_equal "matched_on_holdout", evaluated.dig("holdout_evaluation", "status"), evaluated.inspect
    assert_equal holdout_output, evaluated.dig("holdout_evaluation", "candidate_results", 0, "predictions", 0, "predicted")
  end

  def test_candidate_holdout_separates_matching_and_counterexample_hypotheses
    candidate_set = {
      "candidate_family" => "integer_boolean_predicate",
      "candidates" => [
        { "candidate_id" => "lower_10", "precondition" => "amount_yen.is_a?(Integer)",
          "postcondition_expr" => "amount_yen >= 10", "evidence_ids" => ["train"] },
        { "candidate_id" => "upper_20", "precondition" => "amount_yen.is_a?(Integer)",
          "postcondition_expr" => "amount_yen <= 20", "evidence_ids" => ["train"] }
      ]
    }
    holdout = [
      { "expectation_id" => "heldout-positive", "operation" => { "args" => [12] },
        "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => true, "observed_value" => true,
        "extraction_status" => "extracted", "execution_status" => "passed", "runtime_match_status" => "matched" },
      { "expectation_id" => "heldout-negative", "operation" => { "args" => [7] },
        "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => false, "observed_value" => false,
        "extraction_status" => "extracted", "execution_status" => "passed", "runtime_match_status" => "matched" }
    ]

    result = G.evaluate_candidate_holdout(candidate_set, expectations: holdout)

    assert_equal "finite_holdout_examples_only", result.fetch("scope")
    assert_equal "holdout_discriminated_candidates", result.fetch("status")
    by_id = result.fetch("candidate_results").to_h { |row| [row.fetch("candidate_id"), row.fetch("status")] }
    assert_equal "matched_on_holdout", by_id.fetch("lower_10")
    assert_equal "counterexample", by_id.fetch("upper_20")
    refute result.fetch("normative_approved")
  end

  def test_candidate_holdout_unknown_runtime_evidence_never_counts_as_a_match
    candidate_set = {
      "candidate_family" => "integer_boolean_predicate",
      "candidates" => [{ "candidate_id" => "lower_10", "precondition" => "amount_yen.is_a?(Integer)",
                         "postcondition_expr" => "amount_yen >= 10", "evidence_ids" => ["train"] }]
    }
    holdout = [{ "expectation_id" => "heldout-unknown", "operation" => { "args" => [12] },
                 "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => true,
                 "extraction_status" => "extracted", "execution_status" => "passed",
                 "runtime_match_status" => "unknown" }]

    result = G.evaluate_candidate_holdout(candidate_set, expectations: holdout)

    assert_equal "unknown", result.fetch("status")
    assert_equal "unknown", result.dig("candidate_results", 0, "status")
  end

  def test_holdout_unknown_candidates_are_retained_instead_of_treated_as_counterexamples
    candidate_set = {
      "candidate_family" => "integer_boolean_predicate",
      "candidates" => [{ "candidate_id" => "lower_10", "precondition" => "amount_yen.is_a?(Integer)",
                         "postcondition_expr" => "amount_yen >= 10", "evidence_ids" => ["train"] }]
    }
    holdout = [{ "expectation_id" => "heldout-unknown", "operation" => { "args" => [12] },
                 "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => true,
                 "extraction_status" => "extracted", "execution_status" => "passed",
                 "runtime_match_status" => "unknown" }]

    result = G.apply_finite_holdout(candidate_set, expectations: holdout,
                                    target: { "class" => "Rule", "method" => "allowed?" })

    assert_equal "holdout_inconclusive", result.fetch("status")
    assert_equal ["lower_10"], result.fetch("candidates").map { |candidate| candidate.fetch("candidate_id") }
    assert_empty result.fetch("holdout_rejected_candidate_ids")
    assert_equal ["lower_10"], result.fetch("holdout_inconclusive_candidate_ids")
    assert_equal "unknown", result.dig("holdout_evaluation", "status")
  end

  def test_empty_candidate_set_is_not_reported_as_holdout_refutation
    candidate_set = { "status" => "no_candidates_found", "candidates" => [],
                      "normative_approved" => false }

    result = G.apply_finite_holdout(candidate_set, expectations: [],
                                    target: { "class" => "Rule", "method" => "allowed?" })

    assert_equal "no_candidates_found", result.fetch("status")
    assert_empty result.fetch("holdout_rejected_candidate_ids")
    assert_empty result.fetch("holdout_inconclusive_candidate_ids")
    assert_equal "unknown", result.dig("holdout_evaluation", "status")
    refute result.fetch("normative_approved")
  end

  def test_holdout_cannot_claim_complete_training_groups_when_training_is_empty
    candidate_set = {
      "status" => "candidates_generated", "training_examples_checked" => [],
      "candidates" => [{ "candidate_id" => "candidate", "evidence_ids" => [] }]
    }
    holdout = [{ "expectation_id" => "eval", "example_id" => "eval-group" }]

    result = G.apply_finite_holdout(candidate_set, expectations: holdout,
                                    target: { "class" => "Rule", "method" => "allowed?" })

    assert_equal false, result.fetch("training_example_groups_complete")
    assert_equal "holdout_inconclusive", result.fetch("status")
    assert_equal "training_example_group_ids_missing", result.dig("holdout_evaluation", "reason")
    assert_equal ["candidate"], result.fetch("surviving_candidate_ids")
    assert_equal ["candidate"], result.fetch("holdout_inconclusive_candidate_ids")
    assert_empty result.fetch("holdout_rejected_candidate_ids")
  end

  def test_string_constant_candidate_is_checked_against_passed_and_failing_holdout_matchers
    training = [
      { "input" => [1], "affix" => "start", "needle" => "al", "observed" => "alpha",
        "polarity" => "to", "evidence_id" => "train-a", "example_id" => "train-group-a" },
      { "input" => [2], "affix" => "start", "needle" => "a", "observed" => "apple",
        "polarity" => "to", "evidence_id" => "train-b", "example_id" => "train-group-b" }
    ]
    generated = RailsFormal::PrefixRules.synthesize(training, "prefix", { "class" => "Label", "method" => "of" })
    constant = generated.fetch("candidates").find { |candidate| candidate["output_mode"] == "constant_output" }
    refute_nil constant
    candidate_set = generated.merge("target" => { "class" => "Label", "method" => "of" },
                                   "training_example_group_ids" => %w[train-group-a train-group-b],
                                   "candidates" => [constant])
    holdout = {
      "expectation_id" => "heldout-prefix", "example_id" => "heldout-group",
      "operation" => { "receiver" => "Label", "method" => "of", "args" => [3] },
      "matcher" => { "name" => "start_with", "polarity" => "to" },
      "expected_value" => "a", "observed_value" => "apricot", "prefix_affix" => "start",
      "prefix_needle" => "a", "extraction_status" => "extracted", "execution_status" => "passed",
      "runtime_match_status" => "matched"
    }

    matched = G.apply_finite_holdout(candidate_set, expectations: [holdout],
                                    target: { "class" => "Label", "method" => "of" }, candidate_family: "prefix")

    assert_equal "matched_on_holdout", matched.dig("holdout_evaluation", "status")
    assert_equal "matched_on_holdout", matched.dig("holdout_evaluation", "candidate_results", 0, "status")
    assert_equal "candidates_generated", matched.fetch("status")

    counterexample = G.apply_finite_holdout(candidate_set, expectations: [holdout.merge("expectation_id" => "heldout-prefix-fail",
                                                                                         "expected_value" => "z",
                                                                                         "observed_value" => "zebra",
                                                                                         "prefix_needle" => "z")],
                                            target: { "class" => "Label", "method" => "of" }, candidate_family: "prefix")

    assert_equal "holdout_discriminated_candidates", counterexample.dig("holdout_evaluation", "status")
    assert_equal "counterexample", counterexample.dig("holdout_evaluation", "candidate_results", 0, "status")
    assert_equal "no_candidates_survived_holdout", counterexample.fetch("status")
    assert_equal [constant.fetch("candidate_id")], counterexample.fetch("holdout_rejected_candidate_ids")
  end

  def test_string_candidate_ambiguity_reports_all_input_scope_for_constant_candidates
    rows = [
      { "input" => ["recorded"], "affix" => "start", "needle" => "a", "observed" => "alpha",
        "polarity" => "to", "evidence_id" => "string-ambiguity-row" }
    ]
    artifact = RailsFormal::PrefixRules.synthesize(rows, "prefix", { "class" => "Label", "method" => "of" })
    ambiguity = artifact.fetch("ambiguity")

    assert_equal "ambiguous", ambiguity.fetch("status")
    assert_equal "all_inputs_for_constant_output_candidates", ambiguity.fetch("scope")
    assert_equal ["recorded"], ambiguity.fetch("witness_input")
    assert_operator ambiguity.fetch("candidate_outputs").values.uniq.length, :>, 1
    refute ambiguity.key?("global_equivalence_proved")
  end

  def test_string_ambiguity_between_constant_candidates_covers_all_supported_inputs
    candidates = [
      { "candidate_id" => "constant-alpha", "output_mode" => "constant_output", "outputs" => ["alpha"] },
      { "candidate_id" => "constant-beta", "output_mode" => "constant_output", "outputs" => ["beta"] }
    ]
    ambiguity = RailsFormal::StringCandidateAmbiguity.for_recorded_inputs(
      [{ "input" => ["observed"], "observed" => "alpha" }], candidates
    )

    assert_equal "ambiguous", ambiguity.fetch("status")
    assert_equal "all_inputs_for_constant_output_candidates", ambiguity.fetch("scope")
    assert_equal({ "constant-alpha" => "alpha", "constant-beta" => "beta" }, ambiguity.fetch("candidate_outputs"))
  end

  def test_all_string_candidate_families_evaluate_holdout_matchers
    cases = [
      [RailsFormal::PrefixRules, "prefix", { "affix" => "start", "needle" => "al" },
       "prefix_affix", "prefix_needle", "start_with", "a"],
      [RailsFormal::ExcludePrefixRules, "exclude_prefix", { "affix" => "start", "needle" => "zz" },
       "exclude_prefix_affix", "exclude_prefix_needle", "start_with", "z"],
      [RailsFormal::SubstringRules, "substring", { "needle" => "ph" },
       nil, "substring_needle", "include", "p"],
      [RailsFormal::ExcludeSubstringRules, "exclude_substring", { "needle" => "zz" },
       nil, "exclude_substring_needle", "include", "z"]
    ]

    cases.each do |family, domain, constraint, affix_key, needle_key, matcher_name, needle|
      field_values = { needle_key => needle }
      field_values[affix_key] = "start" if affix_key
      holdout = field_values.merge(
        "expectation_id" => "holdout-#{domain}", "example_id" => "heldout-#{domain}",
        "operation" => { "receiver" => "Label", "method" => "of", "args" => [9] },
        "matcher" => { "name" => matcher_name, "polarity" => domain.start_with?("exclude_") ? "not_to" : "to" },
        "expected_value" => needle, "observed_value" => "apple", "extraction_status" => "extracted",
        "execution_status" => "passed", "runtime_match_status" => "matched"
      )
      rows = [constraint.merge("input" => [1], "observed" => "alpha", "polarity" => "to", "evidence_id" => "train-#{domain}")]
      artifact = family.synthesize(rows, domain, { "class" => "Label", "method" => "of" })
      constant = artifact.fetch("candidates").find { |candidate| candidate["output_mode"] == "constant_output" }
      refute_nil constant, domain
      result = G.apply_finite_holdout(
        artifact.merge("training_example_group_ids" => ["train-example-#{domain}"]),
        expectations: [holdout], target: { "class" => "Label", "method" => "of" }, candidate_family: domain
      )

      constant_result = result.dig("holdout_evaluation", "candidate_results").find do |row|
        row["candidate_id"] == constant.fetch("candidate_id")
      end
      assert_equal "matched_on_holdout", constant_result.fetch("status"), domain
      assert_equal RailsFormal::StringCandidateAmbiguity.for_recorded_inputs(result.fetch("constraints"), result.fetch("candidates")),
                   result.fetch("ambiguity"), domain
      if result.dig("ambiguity", "status") == "ambiguous"
        assert_equal result.fetch("candidates").map { |candidate| candidate.fetch("candidate_id") }.sort,
                     result.dig("ambiguity", "candidate_outputs").keys.sort, domain
      end
    end
  end

  def test_one_unknown_candidate_prevents_holdout_from_certifying_the_survivor_set
    candidate_set = {
      "candidate_family" => "integer_polynomial", "arity" => 1,
      "terms" => RailsFormal::IntegerPolynomial.terms(1, "affine"),
      "training_examples_checked" => [{ "input" => 1, "output" => true, "evidence_id" => "train",
                                         "example_id" => "train-group" }],
      "candidates" => [
        { "candidate_id" => "linear", "coefficients" => [1, 2], "evidence_ids" => ["train"] },
        { "candidate_id" => "malformed", "coefficients" => [2, 1, 0], "evidence_ids" => ["train"] }
      ]
    }
    holdout = [{ "expectation_id" => "eval", "example_id" => "eval-group", "operation" => { "args" => [4] },
                 "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => 9,
                 "observed_value" => 9, "extraction_status" => "extracted", "execution_status" => "passed",
                 "runtime_match_status" => "matched" }]

    evaluation = G.evaluate_candidate_holdout(candidate_set, expectations: holdout)
    result = G.apply_finite_holdout(candidate_set, expectations: holdout,
                                    target: { "class" => "Rule", "method" => "value" })

    assert_equal "unknown", evaluation.fetch("status")
    assert_equal %w[matched_on_holdout unknown], evaluation.fetch("candidate_results").map { |row| row.fetch("status") }
    assert_equal "holdout_inconclusive", result.fetch("status")
    assert_equal %w[linear malformed], result.fetch("candidates").map { |candidate| candidate.fetch("candidate_id") }
    assert_equal ["malformed"], result.fetch("holdout_inconclusive_candidate_ids")
    assert_empty result.fetch("holdout_rejected_candidate_ids")
  end

  def test_holdout_rejects_duplicate_candidate_ids_without_eliminating_candidates
    candidate = { "candidate_id" => "duplicate", "precondition" => "amount_yen.is_a?(Integer)",
                  "postcondition_expr" => "amount_yen >= 10", "evidence_ids" => ["train"] }
    candidate_set = { "candidate_family" => "integer_boolean_predicate", "candidates" => [candidate, candidate.dup] }
    holdout = [{ "expectation_id" => "eval", "operation" => { "args" => [12] },
                 "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => true,
                 "observed_value" => true, "extraction_status" => "extracted", "execution_status" => "passed",
                 "runtime_match_status" => "matched" }]

    evaluation = G.evaluate_candidate_holdout(candidate_set, expectations: holdout)
    result = G.apply_finite_holdout(candidate_set, expectations: holdout,
                                    target: { "class" => "Rule", "method" => "allowed?" })

    assert_equal "unknown", evaluation.fetch("status")
    assert_equal "candidate_ids_missing_or_duplicated", evaluation.fetch("reason")
    assert_equal "holdout_inconclusive", result.fetch("status")
    assert_equal 2, result.fetch("candidates").length
    assert_equal ["duplicate"], result.fetch("holdout_inconclusive_candidate_ids")
    assert_empty result.fetch("holdout_rejected_candidate_ids")
  end

  def test_holdout_aggregation_fails_closed_for_malformed_candidate_rows
    candidate_set = { "status" => "candidates_generated", "candidates" => ["malformed"] }

    result = G.apply_finite_holdout(candidate_set, expectations: [
      { "expectation_id" => "eval", "example_id" => "eval-group" }
    ], target: { "class" => "Rule", "method" => "allowed?" })

    assert_equal "unknown", result.fetch("status")
    assert_equal ["malformed"], result.fetch("candidates")
    assert_equal "candidate_ids_missing_or_duplicated", result.dig("holdout_evaluation", "reason")
    assert_empty result.fetch("holdout_rejected_candidate_ids")
    refute result.fetch("normative_approved")
  end

  def test_holdout_evaluation_shape_requires_one_result_per_candidate_and_expectation
    candidates = [{ "candidate_id" => "a" }, { "candidate_id" => "b" }]
    expectations = [{ "expectation_id" => "x" }, { "expectation_id" => "y" }]
    valid = {
      "status" => "holdout_discriminated_candidates", "normative_approved" => false,
      "scope" => "finite_holdout_examples_only",
      "candidate_results" => [
        { "candidate_id" => "a", "status" => "matched_on_holdout", "predictions" => [
          { "expectation_id" => "x", "status" => "matched" }, { "expectation_id" => "y", "status" => "matched" }
        ] },
        { "candidate_id" => "b", "status" => "counterexample", "predictions" => [
          { "expectation_id" => "x", "status" => "matched" }, { "expectation_id" => "y", "status" => "counterexample" }
        ] }
      ]
    }
    valid_shape = ->(evaluation) { G.send(:valid_holdout_evaluation_shape?, evaluation, candidates, expectations) }
    assert valid_shape.call(valid)

    missing_candidate = Marshal.load(Marshal.dump(valid))
    missing_candidate["candidate_results"].pop
    refute valid_shape.call(missing_candidate)

    duplicate_candidate = Marshal.load(Marshal.dump(valid))
    duplicate_candidate["candidate_results"][1]["candidate_id"] = "a"
    refute valid_shape.call(duplicate_candidate)

    missing_expectation = Marshal.load(Marshal.dump(valid))
    missing_expectation["candidate_results"][0]["predictions"].pop
    refute valid_shape.call(missing_expectation)

    duplicate_expectation = Marshal.load(Marshal.dump(valid))
    duplicate_expectation["candidate_results"][1]["predictions"][1]["expectation_id"] = "x"
    refute valid_shape.call(duplicate_expectation)

    wrong_aggregate = Marshal.load(Marshal.dump(valid))
    wrong_aggregate["status"] = "matched_on_holdout"
    refute valid_shape.call(wrong_aggregate)

    overclaimed_scope = Marshal.load(Marshal.dump(valid))
    overclaimed_scope["scope"] = "general_rule_proved"
    refute valid_shape.call(overclaimed_scope)
  end

  def test_candidate_holdout_rejects_training_overlap_duplicate_ids_and_wrong_targets
    candidate_set = {
      "candidate_family" => "integer_boolean_predicate",
      "target" => { "class" => "Rule", "method" => "allowed?" },
      "training_example_group_ids" => ["example-1"],
      "training_examples_checked" => [{ "evidence_id" => "train-1" }],
      "candidates" => [{ "candidate_id" => "lower_10", "precondition" => "amount_yen.is_a?(Integer)",
                         "postcondition_expr" => "amount_yen >= 10", "evidence_ids" => ["train-1"] }]
    }
    valid = { "expectation_id" => "eval-1", "operation" => { "receiver" => "Rule", "method" => "allowed?", "args" => [12] },
              "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => true,
              "extraction_status" => "extracted", "execution_status" => "passed", "runtime_match_status" => "matched" }

    overlap = G.evaluate_candidate_holdout(candidate_set, expectations: [valid.merge("expectation_id" => "train-1")])
    duplicate = G.evaluate_candidate_holdout(candidate_set, expectations: [valid, valid.dup])
    wrong_target = G.evaluate_candidate_holdout(
      candidate_set, expectations: [valid.merge("example_id" => "eval-group",
                                               "operation" => valid.fetch("operation").merge("method" => "blocked?"))]
    )
    group_overlap = G.evaluate_candidate_holdout(candidate_set, expectations: [valid.merge("example_id" => "example-1")])
    missing_group_id = G.evaluate_candidate_holdout(candidate_set, expectations: [valid])
    missing_training_group = G.apply_finite_holdout(
      { "candidate_family" => "integer_boolean_predicate",
        "training_examples_checked" => [{ "evidence_id" => "train-1" }],
        "candidates" => candidate_set.fetch("candidates") },
      expectations: [valid.merge("example_id" => "eval-group")],
      target: { "class" => "Rule", "method" => "allowed?" }
    )

    assert_equal "holdout_overlaps_training_evidence", overlap.fetch("reason")
    assert_equal "holdout_expectation_ids_missing_or_duplicated", duplicate.fetch("reason")
    assert_equal "holdout_target_mismatch", wrong_target.fetch("reason")
    assert_equal "holdout_overlaps_training_example_group", group_overlap.fetch("reason")
    assert_equal "holdout_example_group_ids_missing", missing_group_id.fetch("reason")
    assert_equal "training_example_group_ids_missing",
                 missing_training_group.dig("holdout_evaluation", "reason")
    [overlap, duplicate, wrong_target, group_overlap, missing_group_id].each do |result|
      assert_equal "unknown", result.fetch("status")
      assert_empty result.fetch("candidate_results")
      refute result.fetch("normative_approved")
    end
  end

  def test_synthesis_attaches_finite_holdout_results_without_promoting_approval
    training = [[10, true], [20, true]].map do |input, output|
      { "expectation_id" => "train-#{input}", "example_id" => "train-group-#{input}",
        "operation" => { "args" => [input] },
        "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => output,
        "extraction_status" => "extracted", "execution_status" => "passed", "runtime_match_status" => "matched" }
    end
    holdout = [{ "expectation_id" => "eval-7", "example_id" => "eval-group-7", "operation" => { "args" => [7] },
                 "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => false, "observed_value" => false,
                 "extraction_status" => "extracted", "execution_status" => "passed",
                 "runtime_match_status" => "matched" }]

    result = G.synthesize_candidates(
      expectations: training, target: { "class" => "Rule", "method" => "allowed?" },
      holdout_expectations: holdout
    )

    assert_equal "candidates_generated", result.fetch("status")
    assert_equal "holdout_discriminated_candidates", result.dig("holdout_evaluation", "status")
    assert result.fetch("candidates").all? { |candidate| candidate["normative_approved"] == false }
    assert_operator result.fetch("candidates_before_holdout").length, :>, result.fetch("candidates").length
    assert_includes result.fetch("holdout_rejected_candidate_ids"), "cand_upper_bound_20"
    refute_includes result.fetch("candidates").map { |candidate| candidate.fetch("candidate_id") }, "cand_upper_bound_20"
    assert_equal result.fetch("candidates").length, result.fetch("provenance").dig("settings", "candidate_count")
    assert_equal Digest::SHA256.hexdigest(JSON.generate(result.fetch("candidates"))),
                 result.dig("provenance", "output_digest")
  end

  def test_holdout_counterexamples_can_remove_every_generated_candidate
    training = [[10, true], [21, true]].map do |input, output|
      { "expectation_id" => "train-#{input}", "example_id" => "train-group-#{input}",
        "operation" => { "args" => [input] },
        "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => output,
        "observed_value" => output, "extraction_status" => "extracted", "execution_status" => "passed",
        "runtime_match_status" => "matched" }
    end
    holdout = [{ "expectation_id" => "eval-15", "example_id" => "eval-group-15", "operation" => { "args" => [15] },
                 "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => false,
                 "observed_value" => false, "extraction_status" => "extracted", "execution_status" => "passed",
                 "runtime_match_status" => "matched" }]

    result = G.synthesize_candidates(
      expectations: training, target: { "class" => "Rule", "method" => "allowed?" },
      holdout_expectations: holdout
    )

    assert_equal "no_candidates_survived_holdout", result.fetch("status")
    assert_empty result.fetch("candidates")
    refute_empty result.fetch("holdout_rejected_candidate_ids")
    assert_equal "holdout_discriminated_candidates", result.dig("holdout_evaluation", "status")
  end

  def test_rational_range_holdout_uses_observed_returns_and_matcher_polarity
    candidate_set = {
      "candidate_family" => "rational_range_predicate",
      "candidates" => [{ "candidate_id" => "range", "range" => {
        "lower" => [1, 1], "upper" => [2, 1], "exclusive" => true
      } }]
    }
    holdout = [
      { "expectation_id" => "inside", "operation" => { "args" => [] },
        "matcher" => { "name" => "be_between", "polarity" => "to" },
        "expected_value" => { "min" => 1, "max" => 2, "exclusive" => true }, "observed_value" => 1.5,
        "extraction_status" => "extracted", "execution_status" => "passed", "runtime_match_status" => "matched" },
      { "expectation_id" => "outside", "operation" => { "args" => [] },
        "matcher" => { "name" => "be_between", "polarity" => "not_to" },
        "expected_value" => { "min" => 1, "max" => 2, "exclusive" => true }, "observed_value" => 2.0,
        "extraction_status" => "extracted", "execution_status" => "passed", "runtime_match_status" => "matched" }
    ]

    result = G.evaluate_candidate_holdout(candidate_set, expectations: holdout)

    assert_equal "matched_on_holdout", result.fetch("status")
    assert_equal %w[matched matched], result.dig("candidate_results", 0, "predictions").map { |row| row.fetch("status") }
    refute result.fetch("normative_approved")
  end

  def test_predicate_holdout_evaluates_typed_candidate_tree
    candidate_set = {
      "candidate_family" => "predicate", "argument_types" => ["integer"],
      "candidates" => [{ "candidate_id" => "predicate", "tree" => {
        "index" => 0, "cut" => 9, "yes" => true, "no" => false
      } }]
    }
    holdout = [{ "expectation_id" => "predicate-eval", "operation" => { "args" => [7] },
                 "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => true,
                 "observed_value" => true, "extraction_status" => "extracted",
                 "execution_status" => "passed", "runtime_match_status" => "matched" }]

    result = G.evaluate_candidate_holdout(candidate_set, expectations: holdout)

    assert_equal "matched_on_holdout", result.fetch("status")
    assert_equal true, result.dig("candidate_results", 0, "predictions", 0, "predicted")
    refute result.fetch("normative_approved")
  end

  def test_typed_predicate_candidates_report_only_lean_checked_ambiguity
    candidates = [
      { "candidate_id" => "threshold-zero", "tree" => { "index" => 0, "cut" => nil,
        "yes" => { "index" => 1, "cut" => 0, "yes" => true, "no" => false }, "no" => false } },
      { "candidate_id" => "threshold-minus-one", "tree" => { "index" => 0, "cut" => nil,
        "yes" => { "index" => 1, "cut" => -1, "yes" => true, "no" => false }, "no" => false } },
      { "candidate_id" => "threshold-zero-duplicate", "tree" => { "index" => 0, "cut" => nil,
        "yes" => { "index" => 1, "cut" => 0, "yes" => true, "no" => false }, "no" => false } }
    ]

    ambiguity = RailsFormal::PredicateRules.ambiguity(candidates, %w[boolean integer],
                                                       repo_root: File.expand_path("..", __dir__))

    assert_equal "ambiguous", ambiguity.fetch("status")
    assert_equal "lean_checked", ambiguity.dig("lean_verification", "status")
    expected_candidate_ids = candidates.map { |candidate| candidate.fetch("candidate_id") }
    assert_equal expected_candidate_ids, ambiguity.fetch("candidate_ids")
    assert_equal expected_candidate_ids.sort, ambiguity.fetch("candidate_outputs").keys.sort
    witness = ambiguity.fetch("witness_input")
    refute_equal RailsFormal::PredicateRules.evaluate(candidates.first.fetch("tree"), witness),
                 RailsFormal::PredicateRules.evaluate(candidates.fetch(1).fetch("tree"), witness)

    equivalent = [
      { "candidate_id" => "less-than-or-equal-zero", "tree" =>
        { "index" => 0, "cut" => 0, "yes" => true, "no" => false } },
      { "candidate_id" => "redundant-inner-cut", "tree" => { "index" => 0, "cut" => 0,
        "yes" => { "index" => 0, "cut" => 1, "yes" => true, "no" => true }, "no" => false } }
    ]
    unambiguous = RailsFormal::PredicateRules.ambiguity(equivalent, %w[integer],
                                                         repo_root: File.expand_path("..", __dir__))
    assert_equal "no_critical_point_disagreement", unambiguous.fetch("status")
    assert_equal "lean_checked", unambiguous.dig("lean_verification", "status")
    assert_equal true, unambiguous.fetch("global_equivalence_proved")

    string_equivalent = [
      { "candidate_id" => "constant-true", "tree" => true },
      { "candidate_id" => "redundant-label-test", "tree" => { "index" => 0, "cut" => "admin",
        "yes" => true, "no" => true } }
    ]
    string_proof = RailsFormal::PredicateRules.ambiguity(string_equivalent, ["string"],
                                                         repo_root: File.expand_path("..", __dir__))
    assert_equal "no_critical_point_disagreement", string_proof.fetch("status"), string_proof.inspect
    assert_equal "lean_checked", string_proof.dig("lean_verification", "status")
    string_different = [
      string_equivalent.last,
      { "candidate_id" => "constant-false", "tree" => false }
    ]
    string_witness = RailsFormal::PredicateRules.ambiguity(string_different, ["string"],
                                                           repo_root: File.expand_path("..", __dir__))
    assert_equal "ambiguous", string_witness.fetch("status"), string_witness.inspect
    assert_equal "lean_checked", string_witness.dig("lean_verification", "status")

    ordered_pair = [
      { "candidate_id" => "left-before-right", "tree" => { "index" => 0,
        "cut" => { "argument" => 1 }, "yes" => true, "no" => false } },
      { "candidate_id" => "redundant-pair-cut", "tree" => { "index" => 0,
        "cut" => { "argument" => 1 }, "yes" => { "index" => 1, "cut" => { "argument" => 0 },
          "yes" => true, "no" => true }, "no" => false } }
    ]
    ordered_proof = RailsFormal::PredicateRules.ambiguity(ordered_pair, %w[integer integer],
                                                          repo_root: File.expand_path("..", __dir__))
    assert_equal "no_critical_point_disagreement", ordered_proof.fetch("status"), ordered_proof.inspect
    assert_equal "lean_checked", ordered_proof.dig("lean_verification", "status")
  end

  def test_integer_polynomial_holdout_evaluates_candidate_coefficients
    candidate_set = {
      "candidate_family" => "integer_polynomial", "arity" => 2,
      "terms" => RailsFormal::IntegerPolynomial.terms(2, "affine"),
      "training_examples_checked" => [{ "evidence_id" => "train-a" }],
      "candidates" => [{ "candidate_id" => "linear", "coefficients" => [1, 2, 3],
                          "evidence_ids" => ["train-a"] }]
    }
    holdout = [{ "expectation_id" => "eval-a", "operation" => { "args" => [4, 5] },
                 "matcher" => { "name" => "eq", "polarity" => "to" }, "expected_value" => 24,
                 "observed_value" => 24, "extraction_status" => "extracted",
                 "execution_status" => "passed", "runtime_match_status" => "matched" }]

    result = G.evaluate_candidate_holdout(candidate_set, expectations: holdout)

    assert_equal "matched_on_holdout", result.fetch("status")
    assert_equal 24, result.dig("candidate_results", 0, "predictions", 0, "predicted")
  end

  def test_integer_bounds_holdout_applies_negated_comparison_and_parity_contracts
    target = { "class" => "BoundsHoldout", "method" => "value" }
    base = { "operation" => { "receiver" => target["class"], "method" => target["method"], "args" => [4] },
             "extraction_status" => "extracted", "execution_status" => "passed", "runtime_match_status" => "matched",
             "observed_value" => 4,
             "runtime_evidence" => [] }
    confirmed = lambda do |expectation|
      id = expectation.fetch("expectation_id")
      expectation.merge("runtime_evidence" => [{ "execution_id" => id, "expectation_id" => id,
                                                  "outcome" => "passed", "target_serializable" => true,
                                                  "observed_value" => expectation["observed_value"],
                                                  "sample" => { "args" => expectation.dig("operation", "args") } }])
    end
    intervals = [{ "input" => [4], "lower" => 1, "upper" => 10, "excluded" => [] }]
    candidate_for = lambda do |outputs|
      { "candidate_id" => Digest::SHA256.hexdigest(JSON.generate([target, "bounds", intervals, outputs])), "outputs" => outputs }
    end
    comparisons = {
      "candidate_family" => "integer_bounds", "target" => target,
      "intervals" => intervals,
      "training_examples_checked" => [
        { "input" => [4], "output" => 1, "operator" => ">=", "polarity" => "to", "evidence_id" => "training-lower" },
        { "input" => [4], "output" => 10, "operator" => "<=", "polarity" => "to", "evidence_id" => "training-upper" }
      ],
      "candidates" => [candidate_for.call([1]), candidate_for.call([10])].map do |candidate|
        candidate.merge("evidence_ids" => ["training-lower", "training-upper"], "normative_approved" => false)
      end
    }
    negated = confirmed.call(base.merge("expectation_id" => "negative-comparison", "matcher" => { "name" => ">", "operator" => ">", "polarity" => "not_to" },
                                         "expected_value" => 5, "observed_value" => 4))
    result = G.evaluate_candidate_holdout(comparisons, expectations: [negated])
    assert_equal "matched", result.dig("candidate_results", 0, "predictions", 0, "status")
    assert_equal "counterexample", result.dig("candidate_results", 1, "predictions", 0, "status")

    parity_set = Marshal.load(Marshal.dump(comparisons))
    parity_set["candidates"] = [candidate_for.call([1]), candidate_for.call([10])].map do |candidate|
      candidate.merge("evidence_ids" => ["training-lower", "training-upper"], "normative_approved" => false)
    end
    parity = confirmed.call(base.merge("expectation_id" => "even-parity", "matcher" => { "name" => "be_even", "polarity" => "to" },
                                       "expected_value" => true, "parity" => "even", "observed_value" => 4))
    parity_result = G.evaluate_candidate_holdout(parity_set, expectations: [parity])
    assert_equal "counterexample", parity_result.dig("candidate_results", 0, "predictions", 0, "status")
    assert_equal "matched", parity_result.dig("candidate_results", 1, "predictions", 0, "status")
    parity_without_matcher_sample = Marshal.load(Marshal.dump(parity))
    parity_without_matcher_sample["runtime_evidence"][0].delete("sample")
    no_sample_result = G.evaluate_candidate_holdout(parity_set, expectations: [parity_without_matcher_sample])
    assert_equal "counterexample", no_sample_result.dig("candidate_results", 0, "predictions", 0, "status")

    forged_observation = parity.merge("observed_value" => 3)
    invalid = G.evaluate_candidate_holdout(parity_set, expectations: [forged_observation])
    assert_equal "runtime_observation_evidence_mismatch",
                 invalid.dig("candidate_results", 0, "predictions", 0, "reason")
    forged_evidence = parity.merge("runtime_evidence" => [{ "execution_id" => "even-parity", "expectation_id" => "even-parity",
                                                            "outcome" => "passed", "target_serializable" => true,
                                                            "observed_value" => 3,
                                                            "sample" => { "args" => [4] } }])
    invalid_evidence = G.evaluate_candidate_holdout(parity_set, expectations: [forged_evidence])
    assert_equal "runtime_observation_evidence_mismatch",
                 invalid_evidence.dig("candidate_results", 0, "predictions", 0, "reason")
    forged_invocation = Marshal.load(Marshal.dump(parity))
    forged_invocation["runtime_evidence"][0]["sample"]["args"] = [99]
    invalid_invocation = G.evaluate_candidate_holdout(parity_set, expectations: [forged_invocation])
    assert_equal "runtime_observation_evidence_mismatch",
                 invalid_invocation.dig("candidate_results", 0, "predictions", 0, "reason")
    forged_identity = Marshal.load(Marshal.dump(parity))
    forged_identity["runtime_evidence"][0]["expectation_id"] = "different-expectation"
    forged_identity["runtime_evidence"][0]["execution_id"] = "different-execution"
    invalid_identity = G.evaluate_candidate_holdout(parity_set, expectations: [forged_identity])
    assert_equal "runtime_observation_evidence_mismatch",
                 invalid_identity.dig("candidate_results", 0, "predictions", 0, "reason")

    normalized_predicate = confirmed.call(base.merge("expectation_id" => "positive", "matcher" => {
      "name" => "be_positive", "operator" => ">", "polarity" => "to"
    }, "expected_value" => 0, "observed_value" => 4))
    predicate_result = G.evaluate_candidate_holdout(comparisons, expectations: [normalized_predicate])
    assert_equal "matched", predicate_result.dig("candidate_results", 0, "predictions", 0, "status")
    assert_equal "matched", predicate_result.dig("candidate_results", 1, "predictions", 0, "status")

    between = confirmed.call(base.merge("expectation_id" => "between-lower", "matcher" => {
      "name" => "be_between", "operator" => ">=", "polarity" => "to"
    }, "expected_value" => 1, "observed_value" => 4))
    between_result = G.evaluate_candidate_holdout(comparisons, expectations: [between])
    assert_equal "matched", between_result.dig("candidate_results", 0, "predictions", 0, "status")
    assert_equal "matched", between_result.dig("candidate_results", 1, "predictions", 0, "status")

    malformed = Marshal.load(Marshal.dump(comparisons))
    malformed["candidates"][0]["outputs"] = []
    malformed_result = G.evaluate_candidate_holdout(malformed, expectations: [negated])
    assert_equal "integer_bounds_candidate_shape_invalid", malformed_result.fetch("reason")
    malformed = Marshal.load(Marshal.dump(comparisons))
    malformed["candidates"][0]["outputs"][0] = 11
    malformed_result = G.evaluate_candidate_holdout(malformed, expectations: [negated])
    assert_equal "integer_bounds_candidate_shape_invalid", malformed_result.fetch("reason")
    malformed = Marshal.load(Marshal.dump(comparisons))
    malformed["intervals"] << malformed["intervals"][0].dup
    malformed["candidates"].each { |candidate| candidate["outputs"] << candidate["outputs"][0] }
    malformed_result = G.evaluate_candidate_holdout(malformed, expectations: [negated])
    assert_equal "integer_bounds_candidate_shape_invalid", malformed_result.fetch("reason")
  end

  def test_return_predicate_holdout_applies_truthiness_to_runtime_observation
    candidate_set = { "candidate_family" => "return_predicate", "output_interpretation" => "truthy_predicate",
                      "training_examples_checked" => [{ "evidence_id" => "train" }],
                      "candidates" => [{ "candidate_id" => "truthy", "evidence_ids" => ["train"] }] }
    base = { "operation" => { "args" => [1] }, "matcher" => { "name" => "be_truthy", "polarity" => "to" },
             "expected_value" => true, "extraction_status" => "extracted", "execution_status" => "passed",
             "runtime_match_status" => "matched" }

    matching = G.evaluate_candidate_holdout(candidate_set, expectations: [base.merge(
      "expectation_id" => "truthy", "observed_value" => "ok"
    )])
    counterexample = G.evaluate_candidate_holdout(candidate_set, expectations: [base.merge(
      "expectation_id" => "false", "matcher" => { "name" => "be_truthy", "polarity" => "to" },
      "observed_value" => false
    )])
    negated_match = G.evaluate_candidate_holdout(candidate_set, expectations: [base.merge(
      "expectation_id" => "negated", "matcher" => { "name" => "be_falsey", "polarity" => "not_to" },
      "observed_value" => "ok"
    )])
    falsey_candidate_set = candidate_set.merge("output_interpretation" => "falsey_predicate")
    falsy_match = G.evaluate_candidate_holdout(falsey_candidate_set, expectations: [base.merge(
      "expectation_id" => "falsy", "matcher" => { "name" => "be_falsy", "polarity" => "to" },
      "observed_value" => nil
    )])

    assert_equal "matched_on_holdout", matching.fetch("status")
    assert_equal "unknown", counterexample.fetch("status")
    assert_equal "runtime_observation_does_not_match_holdout_assertion",
                 counterexample.dig("candidate_results", 0, "predictions", 0, "reason")
    assert_equal "matched_on_holdout", negated_match.fetch("status")
    assert_equal "matched_on_holdout", falsy_match.fetch("status")
  end

  def test_class_predicate_holdout_checks_structured_runtime_class_evidence
    candidate_set = { "candidate_family" => "class_predicate", "output_interpretation" => "kind_of_predicate",
                      "training_examples_checked" => [{ "evidence_id" => "train" }],
                      "candidates" => [{ "candidate_id" => "kind", "evidence_ids" => ["train"] }] }
    expectation = { "expectation_id" => "kind-eval", "operation" => { "args" => [1] },
                    "matcher" => { "name" => "be_kind_of", "polarity" => "to" },
                    "expected_value" => "Numeric", "observed_value" => { "class" => "Integer" },
                    "runtime_evidence" => [{ "observed_class" => "Integer", "observed_ancestors" => %w[Integer Numeric Object] }],
                    "extraction_status" => "extracted", "execution_status" => "passed",
                    "runtime_match_status" => "matched" }

    matched = G.evaluate_candidate_holdout(candidate_set, expectations: [expectation])
    wrong_class = G.evaluate_candidate_holdout(candidate_set, expectations: [expectation.merge(
      "expectation_id" => "wrong-kind", "expected_value" => "String"
    )])

    assert_equal "matched_on_holdout", matched.fetch("status")
    assert_equal "unknown", wrong_class.fetch("status")
    assert_equal "runtime_observation_does_not_match_holdout_assertion",
                 wrong_class.dig("candidate_results", 0, "predictions", 0, "reason")
  end

  def test_respond_to_holdout_uses_serializable_runtime_value_and_method_name
    candidate_set = { "candidate_family" => "return_predicate", "output_interpretation" => "respond_to_predicate",
                      "training_examples_checked" => [{ "evidence_id" => "train" }],
                      "candidates" => [{ "candidate_id" => "respond", "evidence_ids" => ["train"] }] }
    expectation = { "expectation_id" => "respond-eval", "operation" => { "args" => [1] },
                    "matcher" => { "name" => "respond_to", "polarity" => "to" },
                    "expected_value" => { "type" => "symbol", "name" => "length" }, "observed_value" => "value",
                    "extraction_status" => "extracted", "execution_status" => "passed",
                    "runtime_match_status" => "matched" }
    unsupported = expectation.merge("expectation_id" => "unknown-method",
                                    "expected_value" => { "type" => "symbol", "name" => "nonexistent_method_xyz" })

    matched = G.evaluate_candidate_holdout(candidate_set, expectations: [expectation])
    unknown = G.evaluate_candidate_holdout(candidate_set, expectations: [unsupported])

    assert_equal "matched_on_holdout", matched.fetch("status")
    assert_equal "unknown", unknown.fetch("status")
  end

  def test_exist_and_frozen_holdout_use_structured_runtime_flags
    expectation = { "expectation_id" => "flag", "operation" => { "args" => [1] },
                    "matcher" => { "name" => "exist", "polarity" => "to" }, "expected_value" => true,
                    "observed_value" => { "exist" => true },
                    "runtime_evidence" => [{ "observed_exist" => true, "observed_frozen" => true }],
                    "extraction_status" => "extracted", "execution_status" => "passed",
                    "runtime_match_status" => "matched" }
    candidate_set = { "candidate_family" => "return_predicate", "output_interpretation" => "exist_predicate",
                      "training_examples_checked" => [{ "evidence_id" => "train" }],
                      "candidates" => [{ "candidate_id" => "exist", "evidence_ids" => ["train"] }] }
    frozen_set = candidate_set.merge("output_interpretation" => "frozen_predicate")
    frozen_expectation = expectation.merge("expectation_id" => "frozen", "matcher" => { "name" => "be_frozen", "polarity" => "to" },
                                           "observed_value" => "immutable")

    assert_equal "matched_on_holdout", G.evaluate_candidate_holdout(candidate_set, expectations: [expectation]).fetch("status")
    assert_equal "matched_on_holdout", G.evaluate_candidate_holdout(frozen_set, expectations: [frozen_expectation]).fetch("status")
  end

  def test_identity_and_exception_expectations_are_not_synthesized_as_boolean_predicates
    expectations = [
      {
        "expectation_id" => "identity:1",
        "operation" => { "kind" => "identity_comparison", "expected_expression" => "left", "actual_expression" => "right" },
        "matcher" => { "polarity" => "to", "name" => "assert_same" },
        "expected_value" => { "comparison" => "identity", "expected_expression" => "left" },
        "extraction_status" => "extracted",
        "hypothesis_only" => false
      },
      {
        "expectation_id" => "exception:1",
        "operation" => { "kind" => "block", "source" => "raise RuntimeError" },
        "matcher" => { "polarity" => "to", "name" => "assert_raises" },
        "expected_value" => ["ArgumentError", "RuntimeError"],
        "extraction_status" => "extracted",
        "hypothesis_only" => false
      }
    ]

    result = synthesize_candidates(expectations: expectations, target: { "class" => "Policy", "method" => "allowed?" })

    assert_equal "unsupported_expectations", result.fetch("status")
    assert_empty result.fetch("candidates")
    assert_equal %w[exception:1 identity:1], result.fetch("dropped_expectations").map { |row| row.fetch("expectation_id") }.sort
    assert result.fetch("dropped_expectations").all? { |row| row.fetch("reason") == "unsupported_integer_boolean_input_shape" }
  end

  def test_expectation_for_a_different_target_is_rejected_before_candidate_synthesis
    expectations = [
      {
        "expectation_id" => "allowed:1",
        "operation" => { "receiver" => "Rule", "method" => "allowed?", "args" => [7] },
        "matcher" => { "polarity" => "to", "name" => "eq" },
        "expected_value" => true,
        "extraction_status" => "extracted",
        "hypothesis_only" => false
      },
      {
        "expectation_id" => "blocked:1",
        "operation" => { "receiver" => "Rule", "method" => "blocked?", "args" => [7] },
        "matcher" => { "polarity" => "to", "name" => "eq" },
        "expected_value" => false,
        "extraction_status" => "extracted",
        "hypothesis_only" => false
      }
    ]

    result = synthesize_candidates(expectations: expectations, target: { "class" => "Rule", "method" => "allowed?" })

    assert_equal "unsupported_expectations", result["status"]
    assert_empty result["candidates"]
    assert_equal [{ "expectation_id" => "blocked:1", "reason" => "expectation_target_mismatch" }], result["dropped_expectations"]
  end

  def test_real_minitest_extraction_feeds_equal_conflicts_to_ambiguity_detection
    Dir.mktmpdir do |dir|
      path = File.join(dir, "policy_test.rb")
      File.write(path, <<~'RUBY')
        class MinitestPolicy
          def self.allowed?(value) = true
        end
        class MinitestPolicyTest < Minitest::Test
          def test_conflicting_contracts
            assert_equal true, MinitestPolicy.allowed?(7)
            refute_equal true, MinitestPolicy.allowed?(7)
          end
        end
      RUBY

      extracted = RailsFormal::RSpecExpectationExtractor.extract_minitest(test_path: path)
      conflicts = G.find_contradictions(extracted.fetch("expectations"))

      assert_equal %w[assert_equal refute_equal],
        extracted.fetch("expectations").map { |row| row.dig("matcher", "name") }
      assert_equal %w[failed passed], extracted.fetch("expectations").map { |row| row["execution_status"] }.sort
      assert_equal 1, conflicts.length
      assert_equal [7], conflicts.first.fetch("args")
    end
  end

  def test_all_strings_lean_checks_string_predicate_ambiguity
    candidates = [
      { "candidate_id" => "starts_a",
        "string_predicate" => { "op" => "startsWith", "arg" => "a" } },
      { "candidate_id" => "contains_a",
        "string_predicate" => { "op" => "contains", "arg" => "a" } }
    ]

    result = RailsFormal::StringCandidateAmbiguity.check_all_strings_lean(candidates)

    assert_equal "ambiguous", result.fetch("status")
    assert_equal "all_strings_lean_checked", result.fetch("scope")
    witness = result.fetch("witness_input")
    assert_equal "xa", witness
    assert_equal false, witness.start_with?("a")
    assert_includes witness, "a"
    assert_equal({ "starts_a" => false, "contains_a" => true }, result.fetch("candidate_outputs"))
    proof = result.fetch("proof")
    assert_equal "lean_checked", proof.fetch("status")
    assert_equal "lake env lean --stdin", proof.fetch("command")
    assert_equal 0, proof.fetch("exit_code")
    assert_empty proof.fetch("forbidden_axioms")
    assert_equal ["string_candidates_distinguished"], proof.fetch("theorem_names")
    dependencies = proof.fetch("axiom_dependencies").values.flatten.uniq
    assert_empty dependencies - %w[propext Classical.choice Quot.sound]
    refute_includes dependencies, "sorryAx"
    assert_includes proof.fetch("lean_source"), "import Rails.StringAmbiguity"
    assert_includes proof.fetch("lean_source"), "distinguishing_witness_refutes_equiv p1 p2"
  end

  def test_all_strings_lean_proves_prefix_subsumption_equivalence
    candidates = [
      { "candidate_id" => "starts_ab",
        "string_predicate" => { "op" => "startsWith", "arg" => "ab" } },
      { "candidate_id" => "starts_ab_and_a",
        "string_predicate" => {
          "op" => "and",
          "left" => { "op" => "startsWith", "arg" => "ab" },
          "right" => { "op" => "startsWith", "arg" => "a" }
        } }
    ]

    result = RailsFormal::StringCandidateAmbiguity.check_all_strings_lean(candidates)

    assert_equal "equivalent", result.fetch("status")
    assert_equal "all_strings_lean_checked", result.fetch("scope")
    proof = result.fetch("proof")
    assert_equal "lean_checked", proof.fetch("status")
    assert_equal ["string_candidates_equivalent"], proof.fetch("theorem_names")
    assert_empty proof.fetch("forbidden_axioms")
    assert_includes proof.fetch("lean_source"), "and_startsWith_equiv_of_prefix"
    dependencies = proof.fetch("axiom_dependencies").values.flatten.uniq
    assert_empty dependencies - %w[propext Classical.choice Quot.sound]
    refute_includes dependencies, "sorryAx"
  end

  def test_all_strings_lean_checks_prefix_distinguishing_witness
    candidates = [
      { "candidate_id" => "starts_ab",
        "string_predicate" => { "op" => "startsWith", "arg" => "ab" } },
      { "candidate_id" => "starts_a",
        "string_predicate" => { "op" => "startsWith", "arg" => "a" } }
    ]

    result = RailsFormal::StringCandidateAmbiguity.check_all_strings_lean(candidates)

    assert_equal "ambiguous", result.fetch("status")
    assert_equal "all_strings_lean_checked", result.fetch("scope")
    assert_equal "a", result.fetch("witness_input")
    assert_equal({ "starts_ab" => false, "starts_a" => true }, result.fetch("candidate_outputs"))
    proof = result.fetch("proof")
    assert_equal "lean_checked", proof.fetch("status")
    assert_empty proof.fetch("forbidden_axioms")
    refute_includes proof.fetch("axiom_dependencies").values.flatten, "sorryAx"
  end

  def test_all_strings_lean_rejects_unsupported_shapes_fail_closed
    supported = {
      "candidate_id" => "contains_a",
      "string_predicate" => { "op" => "contains", "arg" => "a" }
    }
    invalid_candidate_sets = [
      [{ "candidate_id" => "regex", "string_predicate" => /a/ }, supported],
      [{ "candidate_id" => "proc", "string_predicate" => ->(value) { value.include?("a") } }, supported],
      [{ "candidate_id" => "unknown_op", "string_predicate" => { "op" => "matchesRegex", "arg" => ".*" } }, supported],
      [{ "candidate_id" => "nul", "string_predicate" => { "op" => "startsWith", "arg" => "a\u0000b" } }, supported],
      [{ "candidate_id" => "newline", "string_predicate" => { "op" => "startsWith", "arg" => "a\nb" } }, supported],
      [{ "candidate_id" => "missing" }, supported],
      [supported, supported.merge("candidate_id" => "contains_a")]
    ]

    invalid_candidate_sets.each do |candidates|
      result = RailsFormal::StringCandidateAmbiguity.check_all_strings_lean(candidates)

      assert_equal "unknown", result.fetch("status"), candidates.inspect
      assert_equal "unsupported_or_unproved", result.fetch("scope"), candidates.inspect
      assert result.fetch("reason").is_a?(String) && !result.fetch("reason").empty?
    end
  end

  def test_string_candidate_ambiguity_attaches_all_strings_check_for_descriptor_candidates
    candidates = [
      { "candidate_id" => "starts_a", "output_mode" => "constant_output", "outputs" => ["b"],
        "string_predicate" => { "op" => "startsWith", "arg" => "a" } },
      { "candidate_id" => "contains_a", "output_mode" => "constant_output", "outputs" => ["b"],
        "string_predicate" => { "op" => "contains", "arg" => "a" } }
    ]

    ambiguity = RailsFormal::StringCandidateAmbiguity.for_recorded_inputs(
      [{ "input" => ["recorded"], "observed" => "b" }], candidates
    )

    assert_equal "ambiguous", ambiguity.fetch("status")
    assert_equal "all_strings_lean_checked", ambiguity.fetch("scope")
    assert_equal "all_strings_lean_checked", ambiguity.dig("all_strings_check", "scope")
    assert_equal "xa", ambiguity.fetch("witness_input")
    assert_equal "lean_checked", ambiguity.dig("proof", "status")
  end

  def test_all_strings_lean_proves_prefix_and_min_length_equivalence
    candidates = [
      { "candidate_id" => "starts_ab_and_min2",
        "string_predicate" => {
          "op" => "and",
          "left" => { "op" => "startsWith", "arg" => "ab" },
          "right" => { "op" => "minLength", "value" => 2 }
        } },
      { "candidate_id" => "starts_ab",
        "string_predicate" => { "op" => "startsWith", "arg" => "ab" } }
    ]

    result = RailsFormal::StringCandidateAmbiguity.check_all_strings_lean(candidates)

    assert_equal "equivalent", result.fetch("status")
    assert_equal "all_strings_lean_checked", result.fetch("scope")
    proof = result.fetch("proof")
    assert_equal "lean_checked", proof.fetch("status")
    assert_equal ["string_candidates_equivalent"], proof.fetch("theorem_names")
    assert_empty proof.fetch("forbidden_axioms")
    dependencies = proof.fetch("axiom_dependencies").values.flatten.uniq
    assert_empty dependencies - %w[propext Classical.choice Quot.sound]
    refute_includes dependencies, "sorryAx"
  end

  def test_enum_members_lean_proves_reordered_duplicate_sets_equivalent
    candidates = [
      { "candidate_id" => "enum_with_duplicate",
        "enum_member" => { "op" => "enumMember", "values" => [1, 2, 2] } },
      { "candidate_id" => "enum_reordered",
        "enum_member" => { "op" => "enumMember", "values" => [2, 1] } }
    ]

    result = RailsFormal::StringCandidateAmbiguity.check_enum_members_lean(candidates)

    assert_equal "equivalent", result.fetch("status")
    assert_equal "all_values_lean_checked", result.fetch("scope")
    proof = result.fetch("proof")
    assert_equal "lean_checked", proof.fetch("status")
    assert_equal ["enum_candidates_equivalent"], proof.fetch("theorem_names")
    assert_empty proof.fetch("forbidden_axioms")
    dependencies = proof.fetch("axiom_dependencies").values.flatten.uniq
    assert_empty dependencies - %w[propext Classical.choice Quot.sound]
    refute_includes dependencies, "sorryAx"
    assert_includes proof.fetch("lean_source"), "import Rails.CollectionAmbiguity"
  end

  def test_length_ambiguity_and_enum_members_lean_produce_distinguishing_witnesses
    length_pairs = [
      [{ "op" => "minLength", "value" => 2 }, { "op" => "minLength", "value" => 1 }],
      [{ "op" => "startsWith", "arg" => "ab" }, { "op" => "minLength", "value" => 2 }]
    ]
    length_pairs.each_with_index do |(left, right), index|
      candidates = [
        { "candidate_id" => "left_#{index}", "string_predicate" => left },
        { "candidate_id" => "right_#{index}", "string_predicate" => right }
      ]
      result = RailsFormal::StringCandidateAmbiguity.check_all_strings_lean(candidates)

      assert_equal "ambiguous", result.fetch("status"), candidates.inspect
      assert_equal "all_strings_lean_checked", result.fetch("scope")
      witness = result.fetch("witness_input")
      assert witness.is_a?(String)
      assert_equal 2, result.fetch("candidate_outputs").values.uniq.length
      proof = result.fetch("proof")
      assert_equal "lean_checked", proof.fetch("status")
      assert_empty proof.fetch("forbidden_axioms")
      refute_includes proof.fetch("axiom_dependencies").values.flatten, "sorryAx"
      assert_includes proof.fetch("lean_source"), "import Rails.CollectionAmbiguity"
    end

    enum_pairs = [
      [[1, 2, 3], [3, 4]],
      [[1, 2], [3, 4]]
    ]
    enum_pairs.each_with_index do |(left_values, right_values), index|
      candidates = [
        { "candidate_id" => "left_enum_#{index}",
          "enum_member" => { "op" => "enumMember", "values" => left_values } },
        { "candidate_id" => "right_enum_#{index}",
          "enum_member" => { "op" => "enumMember", "values" => right_values } }
      ]
      result = RailsFormal::StringCandidateAmbiguity.check_enum_members_lean(candidates)

      assert_equal "ambiguous", result.fetch("status"), candidates.inspect
      assert_equal "all_values_lean_checked", result.fetch("scope")
      witness = result.fetch("witness_input")
      assert left_values.include?(witness) ^ right_values.include?(witness)
      outputs = result.fetch("candidate_outputs")
      assert_equal 2, outputs.values.uniq.length
      assert_equal left_values.include?(witness), outputs.fetch("left_enum_#{index}")
      assert_equal right_values.include?(witness), outputs.fetch("right_enum_#{index}")
      proof = result.fetch("proof")
      assert_equal "lean_checked", proof.fetch("status")
      assert_equal ["enum_candidates_distinguished"], proof.fetch("theorem_names")
      assert_empty proof.fetch("forbidden_axioms")
      refute_includes proof.fetch("axiom_dependencies").values.flatten, "sorryAx"
    end
  end

  def test_string_candidate_ambiguity_detects_contradictory_prefix_and_max_length
    candidates = [
      { "candidate_id" => "starts_abc_and_max2",
        "string_predicate" => {
          "op" => "and",
          "left" => { "op" => "startsWith", "arg" => "abc" },
          "right" => { "op" => "maxLength", "value" => 2 }
        } },
      { "candidate_id" => "starts_abc",
        "string_predicate" => { "op" => "startsWith", "arg" => "abc" } }
    ]

    result = RailsFormal::StringCandidateAmbiguity.check_all_strings_lean(candidates)

    assert_equal "ambiguous", result.fetch("status")
    assert_equal "all_strings_lean_checked", result.fetch("scope")
    assert_equal "abc", result.fetch("witness_input")
    assert_equal({ "starts_abc_and_max2" => false, "starts_abc" => true },
                 result.fetch("candidate_outputs"))
    proof = result.fetch("proof")
    assert_equal "lean_checked", proof.fetch("status")
    assert_empty proof.fetch("forbidden_axioms")
    refute_includes proof.fetch("axiom_dependencies").values.flatten, "sorryAx"
  end

  def test_length_ambiguity_and_enum_members_lean_reject_unsupported_shapes_fail_closed
    supported_string = {
      "candidate_id" => "min2",
      "string_predicate" => { "op" => "minLength", "value" => 2 }
    }
    invalid_string_sets = [
      [{ "candidate_id" => "regex", "string_predicate" => /ab/ }, supported_string],
      [{ "candidate_id" => "proc", "string_predicate" => ->(value) { value.length >= 2 } }, supported_string],
      [{ "candidate_id" => "bad_length", "string_predicate" => { "op" => "minLength", "value" => -1 } }, supported_string],
      [{ "candidate_id" => "string_length", "string_predicate" => { "op" => "minLength", "value" => "2" } }, supported_string],
      [{ "candidate_id" => "bad_range",
         "string_predicate" => { "op" => "lengthBetween", "min" => 3, "max" => 2 } }, supported_string],
      [{ "candidate_id" => "unknown_op", "string_predicate" => { "op" => "matchesRegex", "arg" => ".*" } },
       supported_string]
    ]
    invalid_string_sets.each do |candidates|
      result = RailsFormal::StringCandidateAmbiguity.check_all_strings_lean(candidates)

      assert_equal "unknown", result.fetch("status"), candidates.inspect
      assert_equal "unsupported_or_unproved", result.fetch("scope"), candidates.inspect
      assert result.fetch("reason").is_a?(String) && !result.fetch("reason").empty?
    end

    supported_enum = {
      "candidate_id" => "enum_ok",
      "enum_member" => { "op" => "enumMember", "values" => [1, 2] }
    }
    invalid_enum_sets = [
      [{ "candidate_id" => "regex", "enum_member" => /1/ }, supported_enum],
      [{ "candidate_id" => "proc", "enum_member" => ->(value) { value == 1 } }, supported_enum],
      [{ "candidate_id" => "mixed_values",
         "enum_member" => { "op" => "enumMember", "values" => [1, "two"] } }, supported_enum],
      [{ "candidate_id" => "empty", "enum_member" => { "op" => "enumMember", "values" => [] } }, supported_enum],
      [{ "candidate_id" => "unknown_op", "enum_member" => { "op" => "matchesRegex", "values" => [1] } },
       supported_enum],
      [{ "candidate_id" => "duplicate", "enum_member" => { "op" => "enumMember", "values" => [1] } },
       { "candidate_id" => "duplicate", "enum_member" => { "op" => "enumMember", "values" => [2] } }],
      [{ "candidate_id" => "int_enum", "enum_member" => { "op" => "enumMember", "values" => [1, 2] } },
       { "candidate_id" => "string_enum", "enum_member" => { "op" => "enumMember", "values" => ["a"] } }]
    ]
    invalid_enum_sets.each do |candidates|
      result = RailsFormal::StringCandidateAmbiguity.check_enum_members_lean(candidates)

      assert_equal "unknown", result.fetch("status"), candidates.inspect
      assert_equal "unsupported_or_unproved", result.fetch("scope"), candidates.inspect
      assert result.fetch("reason").is_a?(String) && !result.fetch("reason").empty?
    end
  end

  def test_minitest_equality_expectations_generate_candidates_and_preserve_polarity
    examples = [
      [1, "assert_equal", "to", true],
      [0, "assert_equal", "to", false],
      [1, "refute_equal", "not_to", false]
    ].map.with_index do |(value, matcher, polarity, expected), index|
      {
        "expectation_id" => "minitest:consistent:#{index}",
        "operation" => { "args" => [value] },
        "matcher" => { "name" => matcher, "polarity" => polarity },
        "expected_value" => expected,
        "extraction_status" => "extracted",
        "hypothesis_only" => false
      }
    end

    result = synthesize_candidates(expectations: examples, target: { "class" => "MinitestPolicy", "method" => "allowed?" })

    assert_equal "candidates_generated", result["status"]
    assert_equal %w[minitest:consistent:0 minitest:consistent:1 minitest:consistent:2],
      result.fetch("candidates").first.fetch("evidence_ids").sort
    evaluator = G.integer_candidate(result.fetch("candidates").first, parameter: "amount_yen").fetch("eval")
    assert_equal true, evaluator.call(1)
    assert_equal false, evaluator.call(0)
  end

  def test_all_strings_lean_proves_or_startsWith_contains_equiv
    candidates = [
      { "candidate_id" => "starts_a_or_contains_a",
        "string_predicate" => {
          "op" => "or",
          "left" => { "op" => "startsWith", "arg" => "a" },
          "right" => { "op" => "contains", "arg" => "a" }
        } },
      { "candidate_id" => "contains_a",
        "string_predicate" => { "op" => "contains", "arg" => "a" } }
    ]

    result = RailsFormal::StringCandidateAmbiguity.check_all_strings_lean(candidates)

    assert_equal "equivalent", result.fetch("status")
    assert_equal "all_strings_lean_checked", result.fetch("scope")
    proof = result.fetch("proof")
    assert_equal "lean_checked", proof.fetch("status"), proof.fetch("stderr")
    assert_equal ["string_candidates_equivalent"], proof.fetch("theorem_names")
    assert_empty proof.fetch("forbidden_axioms")
    assert_includes proof.fetch("lean_source"), "or_startsWith_contains_equiv"
    refute_includes proof.fetch("lean_source"), "native_decide"
    dependencies = proof.fetch("axiom_dependencies").values.flatten.uniq
    assert_empty dependencies - %w[propext Classical.choice Quot.sound]
    refute_includes dependencies, "sorryAx"
  end

  def test_all_strings_lean_proves_not_not_equiv
    candidates = [
      { "candidate_id" => "not_not_starts_ab",
        "string_predicate" => {
          "op" => "not",
          "arg" => { "op" => "not", "arg" => { "op" => "startsWith", "arg" => "ab" } }
        } },
      { "candidate_id" => "starts_ab",
        "string_predicate" => { "op" => "startsWith", "arg" => "ab" } }
    ]

    result = RailsFormal::StringCandidateAmbiguity.check_all_strings_lean(candidates)

    assert_equal "equivalent", result.fetch("status")
    assert_equal "all_strings_lean_checked", result.fetch("scope")
    proof = result.fetch("proof")
    assert_equal "lean_checked", proof.fetch("status"), proof.fetch("stderr")
    assert_equal ["string_candidates_equivalent"], proof.fetch("theorem_names")
    assert_includes proof.fetch("lean_source"), "not_not_equiv"
    refute_includes proof.fetch("lean_source"), "native_decide"
    assert_empty proof.fetch("forbidden_axioms")
    dependencies = proof.fetch("axiom_dependencies").values.flatten.uniq
    assert_empty dependencies - %w[propext Classical.choice Quot.sound]
    refute_includes dependencies, "sorryAx"
  end

  def test_all_strings_lean_checks_or_witness_ambiguity
    candidates = [
      { "candidate_id" => "starts_a_or_b",
        "string_predicate" => {
          "op" => "or",
          "left" => { "op" => "startsWith", "arg" => "a" },
          "right" => { "op" => "startsWith", "arg" => "b" }
        } },
      { "candidate_id" => "starts_a",
        "string_predicate" => { "op" => "startsWith", "arg" => "a" } }
    ]

    result = RailsFormal::StringCandidateAmbiguity.check_all_strings_lean(candidates)

    assert_equal "ambiguous", result.fetch("status")
    assert_equal "all_strings_lean_checked", result.fetch("scope")
    assert_equal "b", result.fetch("witness_input")
    assert_equal({ "starts_a_or_b" => true, "starts_a" => false },
                 result.fetch("candidate_outputs"))
    proof = result.fetch("proof")
    assert_equal "lean_checked", proof.fetch("status"), proof.fetch("stderr")
    assert_empty proof.fetch("forbidden_axioms")
    refute_includes proof.fetch("lean_source"), "native_decide"
    refute_includes proof.fetch("axiom_dependencies").values.flatten, "sorryAx"
  end

  def test_all_strings_lean_proves_de_morgan_and_equiv
    candidates = [
      { "candidate_id" => "not_starts_a_and_ends_z",
        "string_predicate" => {
          "op" => "not",
          "arg" => {
            "op" => "and",
            "left" => { "op" => "startsWith", "arg" => "a" },
            "right" => { "op" => "endsWith", "arg" => "z" }
          }
        } },
      { "candidate_id" => "not_starts_a_or_not_ends_z",
        "string_predicate" => {
          "op" => "or",
          "left" => { "op" => "not", "arg" => { "op" => "startsWith", "arg" => "a" } },
          "right" => { "op" => "not", "arg" => { "op" => "endsWith", "arg" => "z" } }
        } }
    ]

    result = RailsFormal::StringCandidateAmbiguity.check_all_strings_lean(candidates)

    assert_equal "equivalent", result.fetch("status")
    assert_equal "all_strings_lean_checked", result.fetch("scope")
    proof = result.fetch("proof")
    assert_equal "lean_checked", proof.fetch("status"), proof.fetch("stderr")
    assert_equal ["string_candidates_equivalent"], proof.fetch("theorem_names")
    assert_includes proof.fetch("lean_source"), "de_morgan_and_equiv"
    refute_includes proof.fetch("lean_source"), "native_decide"
    assert_empty proof.fetch("forbidden_axioms")
    dependencies = proof.fetch("axiom_dependencies").values.flatten.uniq
    assert_empty dependencies - %w[propext Classical.choice Quot.sound]
    refute_includes dependencies, "sorryAx"
  end

  def test_all_strings_lean_proves_remaining_or_not_equivalences
    starts_a = { "op" => "startsWith", "arg" => "a" }
    starts_b = { "op" => "startsWith", "arg" => "b" }
    starts_ab = { "op" => "startsWith", "arg" => "ab" }
    ends_a = { "op" => "endsWith", "arg" => "a" }
    ends_ba = { "op" => "endsWith", "arg" => "ba" }
    ends_z = { "op" => "endsWith", "arg" => "z" }
    contains_a = { "op" => "contains", "arg" => "a" }
    shapes = [
      [{ "op" => "or", "left" => starts_a, "right" => starts_b },
       { "op" => "or", "left" => starts_b, "right" => starts_a }, "or_comm_equiv"],
      [{ "op" => "or", "left" => starts_a, "right" => starts_a },
       starts_a, "or_self_equiv"],
      [{ "op" => "or", "left" => starts_a, "right" => starts_ab },
       starts_a, "or_startsWith_equiv_of_prefix"],
      [{ "op" => "or", "left" => ends_a, "right" => ends_ba },
       ends_a, "or_endsWith_equiv_of_suffix"],
      [{ "op" => "or", "left" => ends_a, "right" => contains_a },
       contains_a, "or_endsWith_contains_equiv"],
      [{ "op" => "not", "arg" => { "op" => "or", "left" => starts_a, "right" => ends_z } },
       { "op" => "and",
         "left" => { "op" => "not", "arg" => starts_a },
         "right" => { "op" => "not", "arg" => ends_z } },
       "de_morgan_or_equiv"]
    ]

    shapes.each_with_index do |(left, right, theorem), index|
      candidates = [
        { "candidate_id" => "left_#{index}", "string_predicate" => left },
        { "candidate_id" => "right_#{index}", "string_predicate" => right }
      ]
      result = RailsFormal::StringCandidateAmbiguity.check_all_strings_lean(candidates)
      proof = result.fetch("proof")

      assert_equal "equivalent", result.fetch("status"), "#{theorem}: #{result.inspect}"
      assert_equal "all_strings_lean_checked", result.fetch("scope")
      assert_equal "lean_checked", proof.fetch("status"), "#{theorem}: #{proof['stderr']}"
      assert_includes proof.fetch("lean_source"), theorem
      refute_includes proof.fetch("lean_source"), "native_decide"
      assert_empty proof.fetch("forbidden_axioms")
      dependencies = proof.fetch("axiom_dependencies").values.flatten.uniq
      assert_empty dependencies - %w[propext Classical.choice Quot.sound]
      refute_includes dependencies, "sorryAx"
    end
  end

  def test_check_candidate_set_ambiguity_dispatches_string_and_enum_and_fails_closed
    string_candidates = [
      { "candidate_id" => "starts_a_or_b",
        "string_predicate" => {
          "op" => "or",
          "left" => { "op" => "startsWith", "arg" => "a" },
          "right" => { "op" => "startsWith", "arg" => "b" }
        } },
      { "candidate_id" => "starts_a",
        "string_predicate" => { "op" => "startsWith", "arg" => "a" } }
    ]
    string_result = G.check_candidate_set_ambiguity(string_candidates)
    assert_equal "ambiguous", string_result.fetch("status")
    assert_equal "all_strings_lean_checked", string_result.fetch("scope")
    assert_equal "lean_checked", string_result.dig("proof", "status")

    enum_candidates = [
      { "candidate_id" => "enum_with_duplicate",
        "enum_member" => { "op" => "enumMember", "values" => [1, 2, 2] } },
      { "candidate_id" => "enum_reordered",
        "enum_member" => { "op" => "enumMember", "values" => [2, 1] } }
    ]
    enum_result = G.check_candidate_set_ambiguity(enum_candidates)
    assert_equal "equivalent", enum_result.fetch("status")
    assert_equal "all_values_lean_checked", enum_result.fetch("scope")
    assert_equal "lean_checked", enum_result.dig("proof", "status")

    no_descriptor = G.check_candidate_set_ambiguity([
      { "candidate_id" => "plain_1" },
      { "candidate_id" => "plain_2" }
    ])
    assert_equal "unknown", no_descriptor.fetch("status")
    assert_equal "unsupported_or_unproved", no_descriptor.fetch("scope")
    assert_equal "unsupported_candidate_descriptors", no_descriptor.fetch("reason")

    regex_candidates = [
      { "candidate_id" => "regex", "string_predicate" => /a/ },
      { "candidate_id" => "ok", "string_predicate" => { "op" => "startsWith", "arg" => "a" } }
    ]
    regex_result = G.check_candidate_set_ambiguity(regex_candidates)
    assert_equal "unknown", regex_result.fetch("status")
    assert_equal "unsupported_or_unproved", regex_result.fetch("scope")
    refute_equal "lean_checked", regex_result["status"]

    nil_result = G.check_candidate_set_ambiguity(nil)
    assert_equal "unknown", nil_result.fetch("status")
    assert_equal "unsupported_or_unproved", nil_result.fetch("scope")
    assert_equal "unsupported_candidate_descriptors", nil_result.fetch("reason")
  end

  def test_holdout_disjointness_and_consistent_elimination_preserve_truth
    rows = [[0, true], [1, true], [-1, false], [5, true]].each_with_index.map do |(input, expected), index|
      {
        "expectation_id" => "witness-#{index}",
        "example_id" => "group-#{index}",
        "example_description" => "rule at #{input}",
        "operation" => { "method" => "allowed?", "args" => [input] },
        "matcher" => { "name" => "eq", "polarity" => "to" },
        "expected_value" => expected,
        "polarity" => "to",
        "runtime_match_status" => "matched"
      }
    end

    split = G.split_by_example_group(rows, holdout_ratio: 0.25, salt: "w165-holdout")
    assert_equal "partitioned", split.fetch("status")
    train_ids = split.fetch("train_example_ids")
    eval_ids = split.fetch("eval_example_ids")
    assert_empty(train_ids & eval_ids, "train and eval example groups must be disjoint")
    assert_equal rows.map { |row| row.fetch("example_id") }.sort, (train_ids + eval_ids).sort
    eval_ids.each { |id| refute_includes(train_ids, id) }
    train_groups = split.fetch("train_expectations").map { |row| row.fetch("example_id") }.uniq
    eval_groups = split.fetch("eval_expectations").map { |row| row.fetch("example_id") }.uniq
    assert_empty(train_groups & eval_groups, "no example group may leak across the holdout boundary")

    observed = split.fetch("train_expectations").map do |row|
      [row.dig("operation", "args", 0), row.fetch("expected_value")]
    end
    truth = ->(value) { value >= 0 }
    candidates = [truth, ->(value) { value > 0 }, ->(value) { value.even? }, ->(value) { value <= 0 }]
    survivors = candidates.select do |candidate|
      observed.all? { |input, expected| candidate.call(input) == expected }
    end

    assert_includes(survivors, truth, "consistent elimination must preserve the true candidate")
    refute_includes(survivors, candidates[1])
    survivors.each do |candidate|
      observed.each { |input, expected| assert_equal expected, candidate.call(input) }
    end
  end

  def test_w168c_sequential_elimination_and_narrowing_soundness
    repo_root = File.expand_path("..", __dir__)
    theorems = %w[
      consistent_elimination_monotone_length
      counterexample_eliminates_wrong_candidate
      sequential_elimination_preserves_truth
      narrowing_by_distinguishing_witness_eliminates_one
      gate_contradictory_never_answerable
    ]
    lean_source = +"import Rails.UnderspecifiedSemantics\n"
    theorems.each do |theorem|
      lean_source << "#print axioms Rails.UnderspecifiedSemantics.#{theorem}\n"
    end
    output, error, status = Open3.capture3(
      "lake", "env", "lean", "--stdin", stdin_data: lean_source, chdir: repo_root
    )
    assert status.success?, "#{error}\n#{output}"
    refute_includes output, "sorryAx"
    theorems.each do |theorem|
      line = output.lines.find { |candidate| candidate.include?(theorem) && candidate.include?("axioms") }
      refute_nil line, "missing #print axioms output for #{theorem}:\n#{output}"
      axioms = line[/\[([^\]]*)\]/, 1].to_s.split(/,\s*/).reject(&:empty?)
      assert_empty axioms - %w[propext Classical.choice Quot.sound],
                   "unexpected axioms for #{theorem}: #{axioms}"
    end

    candidates = [
      ["truth_nonnegative", ->(value) { value >= 0 }],
      ["positive", ->(value) { value > 0 }],
      ["even", ->(value) { value.even? }],
      ["nonpositive", ->(value) { value <= 0 }],
      ["always_true", ->(_value) { true }]
    ]
    observations = [[-1, false], [0, true], [5, true], [7, true]]
    truth = candidates.first.last
    assert observations.all? { |input, expected| truth.call(input) == expected }
    surviving = candidates
    stage_lengths = [surviving.length]
    stage_survivors = []
    observations.each do |input, expected|
      before = surviving
      surviving = before.select { |_name, evaluator| evaluator.call(input) == expected }
      assert_operator surviving.length, :<=, before.length
      stage_lengths << surviving.length
      stage_survivors << surviving.map(&:first)
      assert_includes surviving.map(&:first), "truth_nonnegative"
    end
    assert_equal [5, 3, 2, 1, 1], stage_lengths
    assert_equal %w[truth_nonnegative positive even], stage_survivors[0]
    refute_includes stage_survivors[0], "nonpositive"
    refute_includes stage_survivors[0], "always_true"
    refute_includes stage_survivors[1], "positive"
    refute_includes stage_survivors[2], "even"
    assert_equal ["truth_nonnegative"], surviving.map(&:first)

    mixed_rows = [
      { "expectation_id" => "rspec:w168c:0", "example_id" => "rspec-group",
        "operation" => { "receiver" => "Rule", "method" => "allowed?", "args" => [-2] },
        "matcher" => { "name" => "eq", "polarity" => "to" },
        "expected_value" => false, "observed_value" => false,
        "extraction_status" => "extracted", "execution_status" => "passed",
        "runtime_match_status" => "matched" },
      { "expectation_id" => "minitest:w168c:0", "example_id" => "minitest-group",
        "operation" => { "receiver" => "Rule", "method" => "allowed?", "args" => [0] },
        "matcher" => { "name" => "assert_equal", "polarity" => "to" },
        "expected_value" => true, "observed_value" => true,
        "extraction_status" => "extracted", "execution_status" => "passed",
        "runtime_match_status" => "matched" },
      { "expectation_id" => "rspec:w168c:5", "example_id" => "rspec-group-5",
        "operation" => { "receiver" => "Rule", "method" => "allowed?", "args" => [5] },
        "matcher" => { "name" => "eq", "polarity" => "to" },
        "expected_value" => true, "observed_value" => true,
        "extraction_status" => "extracted", "execution_status" => "passed",
        "runtime_match_status" => "matched" }
    ]
    assert_empty G.find_contradictions(mixed_rows)
    mixed_observations = mixed_rows.map do |row|
      [row.dig("operation", "args", 0), row.fetch("expected_value")]
    end
    witness = 0
    witness_output = mixed_rows.find { |row| row.dig("operation", "args", 0) == witness }.fetch("expected_value")
    assert_equal true, witness_output
    gte_zero = ->(value) { value >= 0 }
    gt_zero = ->(value) { value > 0 }
    narrowing_candidates = [["gte_zero", gte_zero], ["gt_zero", gt_zero]]
    assert_operator gte_zero.call(witness), :!=, gt_zero.call(witness)
    narrowed = narrowing_candidates.select do |_name, evaluator|
      mixed_observations.all? { |input, expected| evaluator.call(input) == expected }
    end
    eliminated = narrowing_candidates.map(&:first) - narrowed.map(&:first)
    assert_operator eliminated.length, :>=, 1
    assert_equal ["gt_zero"], eliminated
    assert_equal ["gte_zero"], narrowed.map(&:first)

    split_rows = (0...6).map do |index|
      { "expectation_id" => "w168c-split-#{index}", "example_id" => "w168c-group-#{index}",
        "example_description" => "rule at #{index}",
        "operation" => { "method" => "allowed?", "args" => [index] },
        "matcher" => { "name" => "eq", "polarity" => "to" },
        "expected_value" => index.even?, "polarity" => "to",
        "runtime_match_status" => "matched" }
    end
    all_group_ids = split_rows.map { |row| row.fetch("example_id") }
    %w[w168c-salt-alpha w168c-salt-beta w168c-salt-gamma].each do |salt|
      split = G.split_by_example_group(split_rows, holdout_ratio: 0.34, salt: salt)
      repeated = G.split_by_example_group(split_rows, holdout_ratio: 0.34, salt: salt)
      assert_equal "partitioned", split.fetch("status")
      assert_equal split, repeated
      train_groups = split.fetch("train_expectations").map { |row| row.fetch("example_id") }.uniq
      eval_groups = split.fetch("eval_expectations").map { |row| row.fetch("example_id") }.uniq
      assert_equal 0, (train_groups & eval_groups).length
      assert_empty(train_groups & eval_groups)
      assert_empty(split.fetch("train_example_ids") & split.fetch("eval_example_ids"))
      assert_equal all_group_ids.sort, (train_groups + eval_groups).sort
      refute_empty train_groups
      refute_empty eval_groups
    end
  end
end
