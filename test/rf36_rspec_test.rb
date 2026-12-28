# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "tmpdir"
require "json"
require "fileutils"

class Rf36RspecTest < Minitest::Test
  FIXTURE = File.join(__dir__, "fixtures/rf36")

  def test_exact_boundary_mutation_is_reported_even_with_duplicate_inputs
    Dir.mktmpdir do |dir|
      FileUtils.cp(File.join(FIXTURE, "run_rspec.rb"), dir)
      source = File.read(File.join(FIXTURE, "neutral_policy.rb"))
      File.write(File.join(dir, "neutral_policy.rb"), source.sub("requested <=", "requested <"))
      call = JSON.parse(File.read(File.join(FIXTURE, "independent_expectation.json")))
                 .fetch("expectation").fetch("policy_cases").fetch("manager_same_tenant_exact_balance").fetch("call")
      calls = [call, call.merge("requested" => 7), call]
      out, err, status = Open3.capture3(RbConfig.ruby, "run_rspec.rb", chdir: dir, stdin_data: JSON.generate(calls))
      result = JSON.parse(out)
      assert_equal 1, status.exitstatus, err
      assert_equal 3, result.fetch("example_count")
      assert_equal 2, result.fetch("failure_count")
      assert_equal [0, 2], result.fetch("failed_indices")
      assert_equal [false, false, false], result.fetch("decisions")
    end
  end
end
