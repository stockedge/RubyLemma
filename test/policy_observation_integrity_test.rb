# frozen_string_literal: true

require_relative "policy_intervention_observations_test"
require_relative "policy_witness_concretizer_test"

class PolicyInterventionObservationsTest
  def test_exactly_one_record_per_executed_scenario
    rows = [record(good_observations)]
    assert_raises(Observations::Error) { measure(rows * 2) }
    data = execution
    data["scenarios"] *= 2
    assert_raises(Observations::Error) { measure(rows, data) }
    data["scenarios"][1] = execution["scenarios"].first.merge("id" => "sc-f00")
    assert_raises(Observations::Error) { measure(rows, data) }
  end

  def test_jointly_truncated_log_and_execution_order
    data = execution
    data["scenarios"].first["evaluation_order"].pop
    assert_raises(Observations::Error) { measure([record(good_observations.take(3))], data) }
  end

  def test_conversion_preserves_all_tags_and_results
    mutations = [
      ->(rows) { rows.pop },
      ->(rows) { rows.last["values"]["tag_variable"] = JSON.generate("sc-000|base") },
      ->(rows) { rows.last["values"] = rows.first["values"] },
      ->(rows) { rows.first["result"] = !rows.first["result"] }
    ]
    original = fake_facts_builder
    mutations.each do |mutate|
      builder = lambda do |path, **options|
        original.call(path, **options).tap { |facts| mutate.call(facts["rows"]) }
      end
      assert_raises(Observations::Error) { measure([record(good_observations)], builder: builder) }
    end
  end
end

class PolicyWitnessConcretizerTest
  def test_an_unobserved_variable_prevents_exact_reproduction
    pair = pair_of("a", "b", { "a" => true, "b" => false })
    attempt = attempt_with(distinguishes: true, actual: false, left: true, right: false)
    comparison = attempt.fetch("judgement").fetch("witness_comparison")
    comparison.merge!("matched" => ["a"], "not_comparable" => ["b"])
    result = Concretizer.conclude(pair, planning_notes: [], attempts: [attempt])
    assert_equal "real_counterexample", result.fetch("classification")
    refute result.fetch("witness_reproduced_exactly")
    comparison["not_comparable"].clear
    refute Concretizer.exact_witness?(pair.fetch("witness"), comparison)
    comparison["matched"] << "b"
    assert Concretizer.exact_witness?(pair.fetch("witness"), comparison)
  end
end
