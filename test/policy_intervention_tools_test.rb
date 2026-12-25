# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "tmpdir"
require_relative "../tools/plan_policy_interventions"
require_relative "../tools/analyze_policy_interventions"

class PolicyInterventionToolsTest < Minitest::Test
  def test_predicate_keys_are_read_from_facts_file_names_and_facts_contents
    assert_equal "SamplePolicy#edit?", AnalyzePolicyInterventions.predicate_key_from_file_name("SamplePolicy__edit")
    assert_raises(AnalyzePolicyInterventions::Error) { AnalyzePolicyInterventions.predicate_key_from_file_name("no_separator") }
  end

  def test_tiered_json_gives_plain_and_tiered_expressions_per_predicate
    Dir.mktmpdir do |directory|
      path = File.join(directory, "tiered.json")
      File.write(path, JSON.generate([{ "file" => "SamplePolicy__edit", "plain" => "a", "tiered" => "b" }]))
      assert_equal({ "plain" => { "SamplePolicy#edit?" => "a" }, "tiered" => { "SamplePolicy#edit?" => "b" } }, AnalyzePolicyInterventions.load_tiered_json(path))
    end
  end

  def test_expression_directory_skips_only_the_summary_file
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "summary.json"), "[]")
      File.write(File.join(directory, "SamplePolicy__edit.json"), JSON.generate({ "policy" => "SamplePolicy", "predicate" => "edit?", "accepted_expression" => "a" }))
      assert_equal({ "SamplePolicy#edit?" => "a" }, AnalyzePolicyInterventions.load_expression_directory(directory))
      File.write(File.join(directory, "Broken.json"), JSON.generate({ "policy" => "SamplePolicy" }))
      assert_raises(KeyError) { AnalyzePolicyInterventions.load_expression_directory(directory) }
    end
  end

  def test_planning_from_an_empty_facts_directory_fails
    Dir.mktmpdir do |directory|
      assert_raises(ArgumentError) { PlanPolicyInterventions.load_facts_directory(directory) }
    end
  end
end
