# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/stateful_harness"
require_relative "../lib/rails_formal/verification_portfolio"
require_relative "fixtures/rf37_w2/app_oracle"
require_relative "fixtures/rf37_w2/model_oracle"
require_relative "fixtures/rf37_w2/validator"

# RF37.W2 positive/negative verification for neutral counterexamples:
# two-tenant authorization, double approval, TOCTOU; independent expected
# values and independent model/app oracles; rejection of candidates that swap
# an exception or invalid state/property; explicit search bounds and unexplored.
class CounterexampleVerificationRF37W2Test < Minitest::Test
  H = RailsFormal::StatefulHarness
  P = RailsFormal::VerificationPortfolio
  ROOT = File.expand_path("..", __dir__)
  RUBY_BIN = RbConfig.ruby
  EXPECTED = JSON.parse(File.read(File.join(ROOT, "test/fixtures/rf37_w2/expected.json"), encoding: "utf-8"))
  CLI = File.join(ROOT, "test/fixtures/rf37_w2/replay_cli.rb")

  class ExceptionSwapAdapter
    attr_reader :state

    def reset
      @state = { "used" => 0 }
    end

    def apply(action)
      case action.fetch("n")
      when 3
        raise RuntimeError, "original failure"
      when 0, 1
        raise ArgumentError, "different exception"
      end
      { "status" => "ok", "state" => { "used" => 0 }, "result" => "ok" }
    end
  end

  class ZeroModel
    attr_reader :state

    def reset
      @state = { "used" => 0, "approved" => 0 }
    end

    def apply(_action)
      { "status" => "ok", "state" => { "used" => 0, "approved" => 0 }, "result" => "ok" }
    end
  end

  class StateSwapAdapter
    attr_reader :state

    def reset
      @state = { "used" => 0, "approved" => 0 }
    end

    def apply(action)
      @state = case action.fetch("n")
               when 3 then { "used" => 2, "approved" => 0 }
               when 1 then { "used" => 0, "approved" => 2 }
               else { "used" => 0, "approved" => 0 }
               end
      { "status" => "ok", "state" => Marshal.load(Marshal.dump(@state)), "result" => "ok" }
    end
  end

  class DriftAdapter
    attr_reader :state

    def reset
      @state = { "used" => 0 }
    end

    def apply(action)
      @state = { "used" => @state.fetch("used") + action.fetch("days") }
      { "status" => "ok", "state" => Marshal.load(Marshal.dump(@state)), "result" => { "used" => @state.fetch("used") } }
    end
  end

  class DriftModel < DriftAdapter
    def apply(action)
      @state = { "used" => @state.fetch("used") + 1 }
      { "status" => "ok", "state" => Marshal.load(Marshal.dump(@state)), "result" => { "used" => @state.fetch("used") } }
    end
  end

  def test_positive_violations_shrink_and_reproduce_the_same_property_on_independent_oracles
    EXPECTED.fetch("scenarios").each do |scenario, spec|
      property_sha = Digest::SHA256.hexdigest(spec.fetch("property_text"))
      valid = lambda do |actions:, values:|
        RF37Validator.valid_candidate?(scenario: scenario, actions: actions, values: values)
      end
      model_replay = lambda do |actions:, values:|
        RF37ModelOracle.replay(scenario: scenario, actions: actions, values: values, mode: "buggy")
      end
      app_oracle = lambda do |actions:, values:|
        RF37AppOracle.replay(scenario: scenario, actions: actions, values: values, mode: "buggy")
      end

      original_model = model_replay.call(actions: spec.fetch("initial_actions"), values: spec.fetch("values"))
      original_app = app_oracle.call(actions: spec.fetch("initial_actions"), values: spec.fetch("values"))
      original_fixed = RF37AppOracle.replay(
        scenario: scenario, actions: spec.fetch("initial_actions"), values: spec.fetch("values"), mode: "fixed"
      )
      assert_equal "violation", original_model.fetch("status"), scenario
      assert_equal spec.fetch("expected_violation_signature"), original_model.fetch("violation_signature"), scenario
      assert_equal "violation", original_app.fetch("status"), scenario
      assert_equal spec.fetch("expected_violation_signature"), original_app.fetch("violation_signature"), scenario
      assert_equal "safe", original_fixed.fetch("status"), "#{scenario}: fixed implementation must be safe"
      assert_nil original_fixed.fetch("violation_signature"), scenario

      report = P.minimize_counterexample(
        actions: spec.fetch("initial_actions"), values: spec.fetch("values"),
        replay: model_replay, oracle_replay: app_oracle, seed: 37,
        domain: spec.fetch("domain"), initial_state: { "used" => 0, "total" => spec.fetch("values").fetch("total") },
        property_sha256: property_sha, valid_candidate: valid,
        preconditions: ["initial used == 0", "all actions satisfy the neutral leave contract"],
        max_attempts: 500
      )
      assert_equal "minimized", report.fetch("status"), "#{scenario}: #{report.inspect}"
      assert_equal true, report.fetch("minimized"), scenario
      assert_equal spec.fetch("expected_violation_signature"), report.dig("minimization", "signature"), scenario
      assert_equal spec.fetch("expected_minimized_actions"), report.fetch("actions"), scenario
      assert_equal spec.fetch("expected_minimized_values"), report.fetch("values"), scenario
      assert_equal property_sha, report.fetch("property_sha256"), scenario
      assert_equal true, report.dig("minimization", "reverified"), scenario
      assert_equal true, report.dig("minimization", "oracle_reverified"), scenario
      assert_equal "reproduced", report.dig("replay", "status"), scenario
      assert_equal "violation", report.dig("replay", "observed_status"), scenario
      assert_equal spec.fetch("expected_violation_signature"), report.dig("replay", "violation_signature"), scenario

      assert_equal 500, report.dig("search", "bounds", "max_attempts"), scenario
      assert_equal "local_minimum", report.dig("search", "termination"), scenario
      assert_equal true, report.dig("search", "exhausted_within_defined_search"), scenario
      refute_empty report.dig("search", "unexplored"), scenario
      assert_includes report.dig("search", "unexplored").join(" "), "no exhaustive state-space search", scenario
      assert_equal false, report.dig("search", "claims", "proof_of_all_states"), scenario
      assert_operator report.dig("search", "executed_attempts"), :>, 0, scenario
      assert(report.fetch("attempts").any? { |attempt| attempt["in_domain"] == false && attempt["accepted"] == false },
             "#{scenario}: invalid/out-of-domain candidates must be recorded as rejected")

      minimized_app = RF37AppOracle.replay(
        scenario: scenario, actions: report.fetch("actions"), values: report.fetch("values"), mode: "buggy"
      )
      minimized_model = RF37ModelOracle.replay(
        scenario: scenario, actions: report.fetch("actions"), values: report.fetch("values"), mode: "buggy"
      )
      minimized_fixed = RF37AppOracle.replay(
        scenario: scenario, actions: report.fetch("actions"), values: report.fetch("values"), mode: "fixed"
      )
      assert_equal "violation", minimized_app.fetch("status"), scenario
      assert_equal spec.fetch("expected_violation_signature"), minimized_app.fetch("violation_signature"), scenario
      assert_equal spec.fetch("expected_buggy_state"), minimized_app.fetch("state"), scenario
      assert_equal spec.fetch("expected_violation_signature"), minimized_model.fetch("violation_signature"), scenario
      assert_equal minimized_app.fetch("state"), minimized_model.fetch("state"), scenario
      assert_equal "safe", minimized_fixed.fetch("status"), scenario

      Dir.mktmpdir("rf37-w2-independent-") do |directory|
        candidate = File.join(directory, "minimized.json")
        File.write(candidate, JSON.generate(
          "scenario" => scenario, "mode" => "buggy",
          "actions" => report.fetch("actions"), "values" => report.fetch("values")
        ))
        stdout, stderr, status = Open3.capture3(RUBY_BIN, CLI, candidate)
        assert status.success?, "#{scenario}: #{stderr}"
        independent = JSON.parse(stdout)
        assert_equal "violation", independent.fetch("status"), scenario
        assert_equal spec.fetch("expected_violation_signature"), independent.fetch("violation_signature"), scenario
        assert_equal spec.fetch("expected_buggy_state"), independent.fetch("state"), scenario

        File.write(candidate, JSON.generate(
          "scenario" => scenario, "mode" => "fixed",
          "actions" => report.fetch("actions"), "values" => report.fetch("values")
        ))
        fixed_stdout, fixed_stderr, fixed_status = Open3.capture3(RUBY_BIN, CLI, candidate)
        assert fixed_status.success?, "#{scenario}: #{fixed_stderr}"
        assert_equal "safe", JSON.parse(fixed_stdout).fetch("status"), scenario
      end
    end
  end

  def test_stateful_shrink_rejects_a_candidate_that_swaps_the_exception_class
    operations = { "check" => { "arguments" => { "n" => { "type" => "integer", "min" => 0, "max" => 3 } } } }
    trace = [{ "type" => "check", "n" => 3 }]
    report = H.shrink(trace, adapter: ExceptionSwapAdapter.new, model: ZeroModel.new,
                             operations: operations, seed: 37)
    assert_equal "reduced", report.fetch("status")
    assert_equal trace, report.fetch("sequence")
    assert_equal "RuntimeError", report.dig("failure_signature", "error_class")
    assert_equal "RuntimeError", report.dig("final_failure_signature", "error_class")
    assert_equal report.fetch("failure_signature"), report.dig("final_failure_signature")
    assert_equal "RuntimeError", report.dig("replay", "failure_signature", "error_class")
    signatures = report.fetch("value_attempts").map { |attempt| attempt.dig("signature", "error_class") }
    assert_includes signatures, "ArgumentError"
    refute report.fetch("value_attempts").any? { |attempt| attempt["signature"] == report.fetch("failure_signature") }
  end

  def test_stateful_shrink_rejects_a_candidate_that_swaps_the_invalid_state_property
    operations = { "check" => { "arguments" => { "n" => { "type" => "integer", "min" => 0, "max" => 3 } } } }
    trace = [{ "type" => "check", "n" => 3 }]
    report = H.shrink(trace, adapter: StateSwapAdapter.new, model: ZeroModel.new,
                             operations: operations, seed: 37)
    assert_equal "reduced", report.fetch("status")
    assert_equal trace, report.fetch("sequence")
    assert_equal ["/used"], report.dig("failure_signature", "state_difference_paths")
    assert_equal ["/used"], report.dig("final_failure_signature", "state_difference_paths")
    assert_equal ["/used"], report.dig("replay", "failure_signature", "state_difference_paths")
    attempt_paths = report.fetch("value_attempts").filter_map { |attempt| attempt.dig("signature", "state_difference_paths") }
    assert_includes attempt_paths, ["/approved"]
    refute attempt_paths.include?(["/used"])
  end

  def test_minimize_counterexample_rejects_exception_swap_invalid_state_and_property_hash_change
    property_sha = Digest::SHA256.hexdigest("original neutral property")
    other_property_sha = Digest::SHA256.hexdigest("different neutral property")
    replay = lambda do |actions:, values:|
      n = values.fetch("n")
      case n
      when 4
        { "status" => "violation", "violation_signature" => "property:original",
          "property_sha256" => property_sha, "state" => { "invalid" => "used" } }
      when 0
        { "status" => "violation", "violation_signature" => "property:other_invalid_state",
          "property_sha256" => property_sha, "state" => { "invalid" => "approved" } }
      when 2
        raise ArgumentError, "different exception during minimization"
      when 3
        { "status" => "violation", "violation_signature" => "property:original",
          "property_sha256" => other_property_sha, "state" => { "invalid" => "used" } }
      else
        { "status" => "safe", "violation_signature" => nil }
      end
    end
    report = P.minimize_counterexample(
      actions: [{ "type" => "check" }], values: { "n" => 4 },
      replay: replay, seed: 37,
      domain: { "n" => { "min" => 0, "max" => 4 } },
      property_sha256: property_sha,
      valid_candidate: lambda { |actions:, values:|
        actions.length == 1 && actions.first == { "type" => "check" } &&
          values.keys == ["n"] && values["n"].is_a?(Integer) && values["n"].between?(0, 4)
      }
    )
    assert_equal "minimized", report.fetch("status")
    assert_equal false, report.dig("minimization", "reduced")
    assert_equal [{ "type" => "check" }], report.fetch("actions")
    assert_equal({ "n" => 4 }, report.fetch("values"))
    assert_equal "property:original", report.dig("minimization", "signature")
    refute report.fetch("attempts").any? { |attempt| attempt["accepted"] }
    signatures = report.fetch("attempts").map { |attempt| attempt["signature"] }
    assert_includes signatures, "property:other_invalid_state"
    assert(signatures.any? { |signature| signature.start_with?("exception:ArgumentError:") })
    assert_includes signatures, "property:original"
  end

  def test_shrink_and_minimize_report_search_bounds_and_unexplored_regions
    operations = { "approve" => { "arguments" => { "days" => { "type" => "integer", "min" => 1, "max" => 4 } } } }
    trace = [{ "type" => "approve", "days" => 4 }]

    limited = H.shrink(trace, adapter: DriftAdapter.new, model: DriftModel.new,
                               operations: operations, seed: 37, budget: 1)
    assert_equal "incomplete", limited.fetch("status")
    assert_equal "candidate_budget_exhausted", limited.fetch("stop_reason")
    assert_equal 1, limited.dig("exploration", "search_bounds", "candidate_executions")
    assert_equal "candidate_budget_exhausted", limited.dig("exploration", "termination")
    assert_equal false, limited.dig("exploration", "exhausted_within_defined_search")
    assert_includes limited.dig("exploration", "unexplored").join(" "), "budget of 1 was exhausted"
    assert_equal false, limited.dig("exploration", "claims", "proof_of_all_states")

    local = H.shrink(trace, adapter: DriftAdapter.new, model: DriftModel.new,
                             operations: operations, seed: 37, budget: 500)
    assert_equal "reduced", local.fetch("status")
    assert_equal "local_minimum", local.fetch("stop_reason")
    assert_equal true, local.dig("exploration", "exhausted_within_defined_search")
    assert_includes local.dig("exploration", "unexplored").join(" "), "no exhaustive state-space search"
    assert_equal false, local.dig("exploration", "claims", "exhaustive_state_space")

    actions_only = H.shrink(trace, adapter: DriftAdapter.new, model: DriftModel.new,
                                    operations: operations, seed: 37, phases: [:actions])
    assert_equal ["actions"], actions_only.dig("exploration", "search_bounds", "phases")
    assert_includes actions_only.dig("exploration", "unexplored").join(" "), "unrequested shrink phase(s): values"

    scenario = EXPECTED.fetch("scenarios").fetch("double_approval")
    property_sha = Digest::SHA256.hexdigest(scenario.fetch("property_text"))
    bounded = P.minimize_counterexample(
      actions: scenario.fetch("initial_actions"), values: scenario.fetch("values"),
      replay: lambda { |actions:, values:|
        RF37ModelOracle.replay(scenario: "double_approval", actions: actions, values: values, mode: "buggy")
      },
      oracle_replay: lambda { |actions:, values:|
        RF37AppOracle.replay(scenario: "double_approval", actions: actions, values: values, mode: "buggy")
      },
      seed: 37, domain: scenario.fetch("domain"), property_sha256: property_sha,
      valid_candidate: lambda { |actions:, values:|
        RF37Validator.valid_candidate?(scenario: "double_approval", actions: actions, values: values)
      },
      max_attempts: 1
    )
    assert_equal "incomplete", bounded.fetch("status")
    assert_equal false, bounded.fetch("minimized")
    assert_equal true, bounded.dig("minimization", "budget_exhausted")
    assert_equal 1, bounded.dig("search", "bounds", "max_attempts")
    assert_equal "attempt_budget_exhausted", bounded.dig("search", "termination")
    assert_equal false, bounded.dig("search", "exhausted_within_defined_search")
    assert_includes bounded.dig("search", "unexplored").join(" "), "max_attempts=1"
    assert_equal false, bounded.dig("search", "claims", "proof_of_all_states")
  end

  def test_exploration_report_exposes_bounds_and_unexplored_scope_for_violation
    counterexample = {
      "minimized" => true, "replay_status" => "reproduced",
      "actions" => [{ "type" => "noop" }], "values" => { "total" => 1 },
      "replay" => { "status" => "reproduced", "property_sha256" => "a" * 64 },
      "minimization" => { "actions_removed" => 1, "values_rewritten" => 0, "reverified" => true }
    }
    report = P.exploration_report({
      "method" => "bounded", "result" => "violation", "bounds" => { "depth" => 2 },
      "unmodeled" => ["Rails ActiveRecord refinement"], "counterexample" => counterexample
    })
    assert_equal "violation", report.fetch("status")
    assert_equal({ "depth" => 2 }, report.dig("search", "bounds"))
    assert_includes report.fetch("unexplored").join(" "), "beyond the recorded bounds"
    assert_includes report.fetch("unexplored").join(" "), "Rails ActiveRecord refinement"
  end
end
