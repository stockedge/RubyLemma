# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"

class ProposePolicyAtomsToolTest < Minitest::Test
  TOOL = File.expand_path("../tools/propose_policy_atoms.rb", __dir__)

  def run_tool(*arguments) = Open3.capture3(RbConfig.ruby, TOOL, *arguments)

  def test_print_request_shows_exactly_what_would_be_sent_without_calling_the_llm
    Dir.mktmpdir do |directory|
      path = File.join(directory, "facts.json")
      File.write(path, JSON.generate({ "policy" => "SecretPolicy", "predicate" => "run?", "insufficient_observation_groups" => [],
                                       "variables" => [{ "name" => "role", "type" => "Set[int]" }, { "name" => "role_is_nil", "type" => "bool" }],
                                       "rows" => [{ "example" => "spec.rb:1", "result" => true, "values" => { "role" => "Set(0)", "role_is_nil" => "false" } }] }))

      stdout, _stderr, status = run_tool("--facts", path, "--print-request")

      assert status.success?
      request = JSON.parse(stdout)
      assert_equal [{ "name" => "role", "type" => "Set[int]", "tier" => "domain_state", "observed_values" => ["0"] }], request.fetch("user_content").fetch("variables")
      refute_includes stdout, "SecretPolicy"
      refute_includes stdout, "spec.rb"
    end
  end

  def test_missing_facts_option_stops_with_a_usage_error
    _stdout, stderr, status = run_tool

    assert_equal 2, status.exitstatus
    assert_includes stderr, "propose_policy_atoms"
  end
end
