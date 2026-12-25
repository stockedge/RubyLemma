# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/stateful_harness"

class CounterexampleShrinkingRF37W1Test < Minitest::Test
  H = RailsFormal::StatefulHarness
  ROOT = File.expand_path("..", __dir__)
  RUBY_BIN = RbConfig.ruby
  REPLAYER = File.expand_path("../tools/replay_quint_trace.rb", __dir__)

  OPS = {
    "noise" => {},
    "approve" => {
      "arguments" => { "days" => { "type" => "integer", "min" => 1, "max" => 9 } }
    }
  }.freeze

  class ThresholdAdapter
    attr_reader :state

    def reset
      @state = { "used" => 0 }
    end

    def apply(action)
      @state["used"] += action["days"] if action["type"] == "approve"
      copy_state
    end

    private

    def copy_state
      { "status" => "ok", "state" => Marshal.load(Marshal.dump(@state)),
        "result" => { "used" => @state["used"] } }
    end
  end

  class ThresholdModel < ThresholdAdapter
    def apply(action)
      if action["type"] == "approve"
        @state["used"] += [action["days"], 1].min
      end
      copy_state
    end
  end

  class FakeRailsAdapter < ThresholdAdapter
    def initialize(provenance)
      @provenance = provenance
    end

    def runtime_provenance
      @provenance
    end
  end

  class SignatureSwitchAdapter
    attr_reader :state

    def reset
      @state = { "used" => 1 }
    end

    def apply(action)
      if action["n"].zero?
        { "status" => "ok", "state" => { "used" => 2 }, "result" => 1 }
      else
        { "status" => "ok", "state" => { "used" => 1 }, "result" => 2 }
      end
    end
  end

  class SignatureSwitchModel
    attr_reader :state

    def reset
      @state = { "used" => 1 }
    end

    def apply(_action)
      { "status" => "ok", "state" => { "used" => 1 }, "result" => 1 }
    end
  end

  def trace
    [
      { "type" => "noise" },
      { "type" => "approve", "days" => 9 },
      { "type" => "noise" }
    ]
  end

  def test_action_sequence_and_input_value_shrinking_are_separate_phases
    actions_only = H.shrink_actions(
      trace, adapter: ThresholdAdapter.new, model: ThresholdModel.new, operations: OPS, seed: 37
    )
    assert_equal "reduced", actions_only.fetch("status")
    assert_equal true, actions_only.fetch("reproduced")
    assert_equal [{ "type" => "approve", "days" => 9 }], actions_only.fetch("sequence")
    assert_empty actions_only.fetch("value_attempts")
    refute_empty actions_only.fetch("attempts")
    assert_equal %w[actions], actions_only.dig("phases", "order")
    assert_equal "reduced", actions_only.dig("phases", "actions", "status")
    assert_equal "not_requested", actions_only.dig("phases", "values", "status")
    assert_equal [], actions_only.dig("phases", "values", "attempts")
    assert_equal "disagree", actions_only.dig("replay", "status")
    assert_equal actions_only.fetch("failure_signature"), actions_only.dig("replay", "failure_signature")

    values_only = H.shrink_values(
      trace, adapter: ThresholdAdapter.new, model: ThresholdModel.new, operations: OPS, seed: 37
    )
    assert_equal "reduced", values_only.fetch("status")
    assert_equal %w[noise approve noise], values_only.fetch("sequence").map { |action| action["type"] }
    assert_equal 2, values_only.dig("sequence", 1, "days")
    assert_empty values_only.fetch("attempts")
    refute_empty values_only.fetch("value_attempts")
    assert_equal %w[values], values_only.dig("phases", "order")
    assert_equal "not_requested", values_only.dig("phases", "actions", "status")
    assert_equal "reduced", values_only.dig("phases", "values", "status")
    assert_equal 3, values_only.dig("sequence").length

    composed = H.shrink(
      trace, adapter: ThresholdAdapter.new, model: ThresholdModel.new, operations: OPS, seed: 37
    )
    assert_equal "reduced", composed.fetch("status")
    assert_equal [{ "type" => "approve", "days" => 2 }], composed.fetch("sequence")
    assert_equal %w[actions values], composed.dig("phases", "order")
    assert_equal "reduced", composed.dig("phases", "actions", "status")
    assert_equal "reduced", composed.dig("phases", "values", "status")
    refute_empty composed.fetch("attempts")
    refute_empty composed.fetch("value_attempts")
    assert_equal composed.fetch("failure_signature"), composed.dig("replay", "failure_signature")
    assert_equal true, composed.dig("measure", "strictly_decreasing")
    assert_equal true, H.verify_regression_artifact(
      H.regression_artifact(composed), adapter: ThresholdAdapter.new, model: ThresholdModel.new, operations: OPS
    ).fetch("matched")
  end

  def test_value_phase_rejects_a_candidate_that_changes_the_failure_signature
    operations = {
      "check" => { "arguments" => { "n" => { "type" => "integer", "min" => 0, "max" => 2 } } }
    }
    report = H.shrink_values(
      [{ "type" => "check", "n" => 1 }], adapter: SignatureSwitchAdapter.new,
      model: SignatureSwitchModel.new, operations: operations, seed: 5
    )
    assert_equal [{ "type" => "check", "n" => 1 }], report.fetch("sequence")
    assert_equal 0, report.fetch("values_reduced")
    assert_equal %w[results_agree], report.dig("failure_signature", "differences")
    assert_equal %w[states_agree], report.dig("value_attempts", 0, "signature", "differences")
    assert_equal "disagree", report.dig("replay", "status")
  end

  def test_live_rails_replay_is_required_and_provenance_is_recorded
    no_provenance = ThresholdAdapter.new
    assert_raises(H::InvalidAdapter) do
      H.run([{ "type" => "approve", "days" => 2 }], adapter: no_provenance,
            model: ThresholdModel.new, require_live_rails_replay: true)
    end
    wrong = FakeRailsAdapter.new({ "live_rails" => false, "provenance" => "live_rails_sqlite" })
    assert_raises(H::InvalidAdapter) do
      H.shrink([{ "type" => "approve", "days" => 2 }], adapter: wrong,
               model: ThresholdModel.new, require_live_rails_replay: true)
    end
    valid = FakeRailsAdapter.new({ "live_rails" => true, "provenance" => "live_rails_sqlite" })
    report = H.shrink([{ "type" => "approve", "days" => 2 }], adapter: valid,
                      model: ThresholdModel.new, require_live_rails_replay: true)
    assert_equal true, report.dig("runtime_replay", "required")
    assert_equal true, report.dig("runtime_replay", "verified")
    assert_equal "live_rails_sqlite", report.dig("runtime_replay", "provenance", "provenance")
  end

  def test_replay_tool_supports_action_sequences_with_live_rails_report_only
    actions = [{
      "type" => "create_request", "actor_id" => 1, "employee_id" => 1,
      "request_id" => 1, "days" => 1, "idempotency_key" => "rf37-w1"
    }]
    Dir.mktmpdir("rf37-live-actions-") do |directory|
      actions_path = File.join(directory, "actions.json")
      report_path = File.join(directory, "report.json")
      File.write(actions_path, JSON.generate(actions))
      stdout, stderr, status = Open3.capture3(
        rails_bundle_environment, RUBY_BIN, REPLAYER,
        "--actions", actions_path, "--total", "4", "--report", report_path, chdir: ROOT
      )
      assert status.success?, "#{stdout}\n#{stderr}"
      report = JSON.parse(File.read(report_path))
      assert_equal "live_rails_sqlite", report.fetch("provenance")
      assert_equal "live_execution", report.fetch("evidence_kind")
      assert_equal "actions", report.fetch("input_kind")
      assert_equal "executed", report.fetch("status")
      assert_equal Digest::SHA256.hexdigest(JSON.generate(actions)), report.fetch("actions_sha256")
      assert_equal true, report.dig("live_rails_replay", "executed")
      assert_equal "rails_example/test/replay_rails_scenario.rb", report.dig("live_rails_replay", "runner")
      runner = File.join(ROOT, "rails_example/test/replay_rails_scenario.rb")
      assert_equal Digest::SHA256.hexdigest(File.binread(runner).gsub("\r\n", "\n")),
                   report.dig("live_rails_replay", "runner_sha256")
      assert_equal 1, report.fetch("step_count")
      assert_equal "rails_replayed", report.dig("result", "result")
      assert_operator report.fetch("observations").length, :>=, 1

      plan_report = File.join(directory, "plan.json")
      _out, error, plan_status = Open3.capture3(
        rails_bundle_environment, RUBY_BIN, REPLAYER,
        "--actions", actions_path, "--total", "4", "--plan-only", "--report", plan_report, chdir: ROOT
      )
      refute plan_status.success?
      refute File.exist?(plan_report)
      assert_includes error, "--plan-only cannot write a live Rails replay report"
    end
  end

  private

  def rails_bundle_environment
    environment = ENV.to_h
    %w[BUNDLE_PATH BUNDLE_APP_CONFIG BUNDLE_FROZEN BUNDLE_FORCE_RUBY_PLATFORM].each do |name|
      environment.delete(name)
    end
    environment["BUNDLE_GEMFILE"] = File.join(ROOT, "rails_example/Gemfile")
    environment
  end
end
