# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/app_rule_recovery"

class GeneratedRSpecObservationsTest < Minitest::Test
  Extractor = RailsFormal::RSpecExpectationExtractor
  ROOT = File.expand_path("..", __dir__)

  def test_generated_request_examples_keep_distinct_calls_and_expected_arguments
    report = Extractor.extract_extended_rspec(
      spec_path: File.join(ROOT, "rails_example/spec/request_idempotency_property_spec.rb"), repo_root: ROOT,
      receiver_state: true, target_targets: %w[LeaveRequestRecord LeaveAuditRecord].map { |name| { "class" => name, "method" => "pluck" } }
    )
    assert_equal 32, report.dig("runtime_probe", "rspec_summary", "example_count")
    assert_equal true, report.dig("runtime_probe", "passed")
    rows = report.fetch("expectations")
    assert_equal 6, report.dig("counts", "static_candidates")
    assert_equal 32 * 6, rows.size
    assert_equal rows.size, rows.map { |row| row.fetch("expectation_id") }.uniq.size
    groups = rows.group_by { |row| row.fetch("runtime_example_id") }
    assert_equal 32, groups.size
    groups.each do |id, group|
      refute_empty id
      assert_equal [1, 2, 2, 4, 4, 4], group.map { |row| row.fetch("runtime_evidence").size }
      group.each do |row|
        assert_nil RailsFormal::AppRuleRecovery.inventory_diagnostic(row)
        row.fetch("runtime_evidence").each do |event|
          assert_equal id, event.fetch("runtime_example_id")
          assert_equal event.fetch("observed_value"), event.fetch("expected_argument")
        end
      end
    end
    %w[LeaveRequestRecord LeaveAuditRecord].each do |klass|
      targets = rows.select { |row| row.dig("operation", "receiver") == klass }
      reads = RailsFormal::LeaveReadObservations.rows(report, klass, targets)
      assert_equal 128, reads.size
      assert_equal 128, reads.map { |read| read["evidence_id"] }.uniq.size
      assert_equal({ 200 => 64, 409 => 64 }, reads.map { |read| read.dig("input", 2, "status") }.tally)
      assert_equal [1, 2, 3, 4] * 32, reads.map { |read| read["request_index"] }
      assert_empty RailsFormal::LeaveReadObservations.rows(report, klass, targets.drop(1))
      assert_empty RailsFormal::LeaveReadObservations.rows(report, klass, targets + [targets.first])

      event = targets.first.fetch("runtime_evidence").first
      example = report.dig("runtime_probe", "trace_payload", "examples").find { |ex| ex["id"] == event["runtime_example_id"] }
      original = example.fetch("calls").find { |call| call["target_class"] == klass }
      read = original.fetch("leave_read")
      [read.except("rows"), read.merge("request_index" => 0), read.merge("request" => example.fetch("leave_requests").first),
       read.merge("rows" => []), read.merge("expectation_ordinal" => 1)].each do |bad|
        altered = original.merge("leave_read" => bad)
        changed = example.merge("calls" => example.fetch("calls").map { |call| call.equal?(original) ? altered : call })
        assert_nil RailsFormal::LeaveReadObservations.bind(changed, klass, event, event.fetch("runtime_call_ordinal"))
      end
    end
  end

  def test_incomplete_second_example_cannot_borrow_the_first_observation
    path = File.join(ROOT, "rails_example/spec/request_idempotency_property_spec.rb")
    first = { "id" => "spec/a.rb[1:1]", "line_number" => 43, "status" => "passed",
              "observation_complete" => true, "expectation_calls" => [
                { "iteration" => 1, "outcome" => "passed", "verb" => "to",
                  "matcher_class" => "RSpec::Matchers::BuiltIn::Eq", "call_site" => { "file" => path, "line" => 47 } }
              ] }
    other = first.merge("id" => "spec/a.rb[1:2]", "observation_complete" => false)
    [[first, other], [other, first], [first, first]].each do |examples|
      runtime = { "examples" => examples, "rspec_json_present" => true, "observer_complete" => true, "exit_code" => 0 }
      extractor = Extractor.dup
      extractor.define_singleton_method(:observe_isolated_rspec) { |**| runtime }
      report = extractor.extract_extended_rspec(spec_path: path, repo_root: ROOT)
      assert_equal 6, report.dig("counts", "unknown")
      assert_equal 0, report.dig("counts", "runtime_confirmed")
      assert_empty report.fetch("expectations").flat_map { |row| row.fetch("runtime_evidence") }
    end
  end

  def test_generated_examples_require_a_bijection_and_complete_ordered_calls
    site = { "file" => "spec/a.rb", "line" => 10 }
    call = { "call_site" => site, "verb" => "to", "matcher_class" => "RSpec::Matchers::BuiltIn::Eq" }
    examples = %w[a b].map do |id|
      { "id" => id, "line_number" => 9, "file_path" => "spec/a.rb", "observation_complete" => true,
        "expectation_calls" => [1, 2].map { |n| call.merge("iteration" => n, "outcome" => "passed") },
        "expectation_count" => 2 }
    end
    results = examples.map { |e| e.slice("id", "line_number", "file_path") }
    assert Extractor.generated_observations_complete?(results, examples.reverse)
    refute Extractor.generated_observations_complete?(results, examples.take(1))
    refute Extractor.generated_observations_complete?(results, [examples.first] * 2)
    refute Extractor.generated_observations_complete?([results.first] * 2, examples)
    %w[id line_number file_path observation_complete expectation_count].each do |key|
      refute Extractor.generated_observations_complete?(results, [examples.first.except(key), examples.last]), key
    end
    calls = examples.first.fetch("expectation_calls")
    refute Extractor.generated_observations_complete?(results, [nil, examples.last])
    %w[call_site matcher_class verb].each do |key|
      bad = [calls.first, calls.last.except(key)]
      refute Extractor.generated_observations_complete?(results, [examples.first.merge("expectation_calls" => bad), examples.last])
    end
    [calls.take(1), calls.reverse, [calls.first] * 2, [calls.first, calls.last.except("outcome")]].each do |bad|
      refute Extractor.generated_observations_complete?(results, [examples.first.merge("expectation_calls" => bad), examples.last])
    end
  end
end
