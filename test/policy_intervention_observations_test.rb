# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/policy_intervention_observations"

class PolicyInterventionObservationsTest < Minitest::Test
  Observations = RailsFormal::PolicyInterventionObservations

  def observation(predicate:, result:, extra_arguments: [])
    { "policy" => "SamplePolicy", "predicate" => predicate, "result" => result, "inputs" => { "tenant_user" => {}, "record" => {}, "arguments" => extra_arguments } }
  end

  def execution
    { "scenarios" => [{
      "id" => "sc-0123456789", "base_results" => { "SamplePolicy#edit?" => true, "SamplePolicy#show?" => false },
      "interventions" => [{ "id" => "sc-0123456789:level=low", "results" => { "SamplePolicy#edit?" => false, "SamplePolicy#show?" => false } }],
      "evaluation_order" => [["base", "SamplePolicy#edit?"], ["base", "SamplePolicy#show?"], ["sc-0123456789:level=low", "SamplePolicy#edit?"], ["sc-0123456789:level=low", "SamplePolicy#show?"]]
    }] }
  end

  def record(observations, description: "Policy interventions scenario sc-0123456789 {}", status: "passed")
    { "example" => { "location" => "spec.rb:1", "description" => description, "status" => status }, "observations" => observations }
  end

  def good_observations
    [observation(predicate: "edit?", result: true), observation(predicate: "show?", result: false), observation(predicate: "edit?", result: false), observation(predicate: "show?", result: false)]
  end

  # 本物の facts_builder の代わり。観測 1 件を 1 行にし、引数のタグを変数 argument0_observation_tag にする。
  def fake_facts_builder
    lambda do |path, policy:, predicate:|
      rows = File.readlines(path).flat_map { JSON.parse(_1).fetch("observations") }.map do |obs|
        { "example" => "row", "result" => obs.fetch("result"), "values" => { "tag_variable" => JSON.generate(obs.dig("inputs", "arguments", 0, "observation_tag")), "level" => obs.fetch("result").to_s } }
      end
      { "policy" => policy, "predicate" => predicate, "variables" => [{ "name" => "tag_variable", "source" => "argument0_observation_tag" }, { "name" => "level", "source" => "level" }], "rows" => rows }
    end
  end

  def measure(records, execution_result = execution, builder: fake_facts_builder)
    Dir.mktmpdir do |directory|
      path = File.join(directory, "observations.jsonl")
      File.write(path, records.map { JSON.generate(_1) }.join("\n") << "\n")
      work = File.join(directory, "work").tap { Dir.mkdir(_1) }
      Observations.measured_rows(observations_path: path, execution: execution_result, work_directory: work, facts_builder: builder)
    end
  end

  def test_each_call_is_tagged_with_its_scenario_and_label_and_found_again_through_the_facts
    measured = measure([record(good_observations)])
    assert_equal ["SamplePolicy#edit?", "SamplePolicy#show?"], measured.keys.sort
    edit = measured.fetch("SamplePolicy#edit?")
    assert_equal ["sc-0123456789|base", "sc-0123456789|sc-0123456789:level=low"], edit.fetch(:rows_by_tag).keys.sort
    assert_equal({ "level" => "true" }, edit.fetch(:rows_by_tag).fetch("sc-0123456789|base"))
    assert_equal ["level"], edit.fetch(:variables)
  end

  def test_a_call_count_that_differs_from_the_execution_log_stops
    error = assert_raises(Observations::Error) { measure([record(good_observations.first(3))]) }
    assert_match(/3 observations but 4 evaluations/, error.message)
  end

  def test_a_predicate_that_differs_from_the_execution_log_stops
    swapped = good_observations.tap { |list| list[0], list[1] = list[1], list[0] }
    assert_raises(Observations::Error) { measure([record(swapped)]) }
  end

  def test_a_result_that_differs_from_the_executed_result_stops
    changed = good_observations.tap { _1[2]["result"] = true }
    error = assert_raises(Observations::Error) { measure([record(changed)]) }
    assert_match(/differs from the executed/, error.message)
  end

  def test_a_failed_example_or_an_unknown_scenario_stops
    assert_raises(Observations::Error) { measure([record(good_observations, status: "failed")]) }
    assert_raises(Observations::Error) { measure([record(good_observations, description: "scenario sc-ffffffffff")]) }
    assert_raises(Observations::Error) { measure([record(good_observations, description: "no id here")]) }
  end

  def test_a_policy_call_that_already_has_arguments_stops_because_the_tag_would_clobber_them
    with_argument = good_observations.tap { _1[0]["inputs"]["arguments"] = [{ "x" => 1 }] }
    assert_raises(Observations::Error) { measure([record(with_argument)]) }
  end
end
