# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require_relative "../tools/rspec_to_quint"

class ApprovalWorldDifferentialTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  ORACLE = File.join(ROOT, "test/approval_world_oracle.lean")
  SPEC_FILES = %w[
    rails_example/spec/leave_approval_spec.rb
    rails_example/spec/rails_leave_approval_spec.rb
  ].freeze

  def test_supported_rails_request_expectations_match_the_lean_application_transition
    stdout, stderr, status = Open3.capture3("lake", "env", "lean", ORACLE, chdir: ROOT)
    assert status.success?, stderr
    oracle = JSON.parse(stdout.lines.last).to_h { |scenario| [scenario.fetch("name"), scenario] }
    extracted = SPEC_FILES.flat_map do |path|
      RSpecToQuint.parse(File.join(ROOT, path)).fetch("scenarios")
    end
    selected = extracted.select { |scenario| oracle.key?(scenario.fetch("name")) }

    assert_equal oracle.keys.sort, selected.map { |scenario| scenario.fetch("name") }.sort,
                 "the Lean oracle and source RSpec examples should cover the same approval cases"
    selected.each do |scenario|
      expected = oracle.fetch(scenario.fetch("name"))
      assert_equal expected.fetch("total"), scenario.fetch("total"), scenario.fetch("name")
      assert_equal expected.fetch("requestDays"), scenario.fetch("request_days"), scenario.fetch("name")
      expected_operations = expected.fetch("operations").map do |op|
        [op.fetch("type"), op.fetch("actorId"), op.fetch("requestId"), op.fetch("key")]
      end
      source_operations = scenario.fetch("actions")
        .select { |action| %w[approve create_request].include?(action.fetch("type")) }
        .map do |op|
          [op.fetch("type"), op.fetch("actor_id"), op.fetch("request_id"), op.fetch("idempotency_key", "")]
        end
      assert_equal expected_operations, source_operations, scenario.fetch("name")
      expected.fetch("expected").zip(source_expectations(scenario)).each_with_index do |(lean_step, source_step), index|
        assert_equal lean_step.fetch("status"), source_step.fetch("status"),
                     "#{scenario.fetch('name')} step #{index + 1} status"
        next if source_step.fetch("used").nil?

        assert_equal lean_step.fetch("used"), source_step.fetch("used"),
                     "#{scenario.fetch('name')} step #{index + 1} used balance"
      end
    end
  end

  private

  def source_expectations(scenario)
    observations = []
    scenario.fetch("actions").each do |action|
      case action.fetch("type")
      when "approve", "create_request"
        observations << { "status" => nil, "used" => nil }
      when "expect_status"
        observations.last.fetch("status")
        observations.last["status"] = action.fetch("value")
      when "expect_used"
        observations.last.fetch("used")
        observations.last["used"] = action.fetch("value")
      end
    end
    observations
  end
end
