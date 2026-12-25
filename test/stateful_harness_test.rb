# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/stateful_harness"

class StatefulHarnessTest < Minitest::Test
  H = RailsFormal::StatefulHarness

  class BalanceAdapter
    attr_reader :state

    def reset
      @state = { "used" => 0, "total" => 10, "approved" => [] }
    end

    def apply(action)
      case action.fetch("type")
      when "approve"
        request = action.fetch("request")
        days = action.fetch("days")
        unless state.fetch("approved").include?(request) || state.fetch("used") + days > state.fetch("total")
          state["used"] += days
          state["approved"] << request
        end
      when "reject"
        state["approved"] << action.fetch("request")
      else
        raise ArgumentError, "unknown action #{action.fetch('type')}"
      end
      Marshal.load(Marshal.dump(state))
    end
  end

  class BalanceModel < BalanceAdapter
    def apply(action)
      case action.fetch("type")
      when "approve"
        request = action.fetch("request")
        days = action.fetch("days")
        allowed = !state.fetch("approved").include?(request) && state.fetch("used") + days <= state.fetch("total")
        state["used"] += days if allowed
        state["approved"] << request if allowed
      when "reject"
        state["approved"] << action.fetch("request")
      else
        raise ArgumentError, "unknown action #{action.fetch('type')}"
      end
      Marshal.load(Marshal.dump(state))
    end
  end

  class DriftingAdapter < BalanceAdapter
    def apply(action)
      super
      state["used"] += 1 if action.fetch("type") == "reject"
      Marshal.load(Marshal.dump(state))
    end
  end

  class ValueDriftAdapter < BalanceAdapter
    def apply(action)
      super
      state["used"] += 2 if action.fetch("type") == "approve"
      Marshal.load(Marshal.dump(state))
    end
  end

  def sequence
    [
      { "type" => "approve", "request" => 1, "days" => 4 },
      { "type" => "approve", "request" => 2, "days" => 4 },
      { "type" => "reject", "request" => 3 },
      { "type" => "approve", "request" => 4, "days" => 4 }
    ]
  end

  def test_agreeing_adapter_and_model
    report = H.run(sequence, adapter: BalanceAdapter.new, model: BalanceModel.new)
    assert_equal "agree", report.fetch("status")
    assert_equal 4, report.fetch("step_count")
    assert_nil report.fetch("failure_signature")
  end

  def test_disagreement_is_not_silently_ignored
    report = H.run(sequence, adapter: DriftingAdapter.new, model: BalanceModel.new)
    assert_equal "disagree", report.fetch("status")
    assert_equal "disagree", report.fetch("failure_signature").fetch("status")
    assert_equal 2, report.fetch("failure_signature").fetch("index")
  end

  def test_error_is_distinct_from_disagreement
    bad = sequence.map(&:dup)
    bad << { "type" => "unknown", "request" => 9 }
    report = H.run(bad, adapter: BalanceAdapter.new, model: BalanceModel.new)
    assert_equal "error", report.fetch("status")
    assert_equal "error", report.fetch("failure_signature").fetch("status")
  end

  def test_shrinking_replays_and_preserves_the_failure
    report = H.shrink(sequence, adapter: DriftingAdapter.new, model: BalanceModel.new)
    assert_equal "reduced", report.fetch("status")
    assert_operator report.fetch("retained_step_count"), :<=, sequence.length
    assert_equal "disagree", report.dig("replay", "status")
    assert_equal report.fetch("failure_signature"), report.dig("replay", "failure_signature")
    refute_empty report.fetch("attempts")
  end

  def test_sequence_loader_accepts_quint_trace_actions_and_rejects_empty
    require "tmpdir"
    Dir.mktmpdir do |directory|
      path = File.join(directory, "trace.json")
      File.write(path, JSON.generate("trace" => { "actions" => sequence }))
      assert_equal sequence, H.load_sequence(path)
      File.write(path, JSON.generate("trace" => { "actions" => [] }))
      assert_raises(H::InvalidSequence) { H.load_sequence(path) }
      File.write(path, JSON.generate("no_actions" => true))
      assert_raises(H::InvalidSequence) { H.load_sequence(path) }
    end
  end

  # -------------------------------------------------------------------
  # TEST-03 / #35: common operation contract, rejection, nondeterminism,
  # abnormal termination, reset, PBT sequences, hashes
  # -------------------------------------------------------------------

  class EnvelopeBalance
    attr_reader :state, :resets

    def initialize
      @resets = 0
    end

    def reset
      @resets += 1
      @state = { "used" => 0, "total" => 10, "approved" => [] }
    end

    def apply(action)
      case action.fetch("type")
      when "approve"
        request = action.fetch("request")
        days = action.fetch("days")
        if state.fetch("approved").include?(request)
          { "status" => "rejected", "state" => state, "result" => :duplicate }
        elsif state.fetch("used") + days > state.fetch("total")
          { "status" => "rejected", "state" => state, "result" => :over_balance }
        else
          state["used"] += days
          state["approved"] << request
          { "status" => "ok", "state" => state, "result" => :approved }
        end
      when "reject"
        state["approved"] << action.fetch("request")
        { "status" => "ok", "state" => state, "result" => :rejected }
      else
        raise ArgumentError, "unknown action #{action.fetch('type')}"
      end
    end
  end

  class EnvelopeModel < EnvelopeBalance
  end

  class NondeterministicAdapter < EnvelopeBalance
    def apply(action)
      result = super
      result.merge("state" => result.fetch("state").merge("used" => result.fetch("state").fetch("used") + 1))
    end
  end

  class RaisingAdapter < EnvelopeBalance
    def apply(action)
      raise RuntimeError, "database connection lost" if action.fetch("type") == "explode"

      super
    end
  end

  class GeneratedOperationsAdapter
    attr_reader :state

    def reset
      @state = { "used" => 0, "approved" => [] }
    end

    def apply(action)
      if action["type"] == "approve"
        state["used"] += action.fetch("days")
      else
        state["approved"] << action.fetch("request")
      end
      state
    end
  end

  def envelope_sequence
    [
      { "type" => "approve", "request" => 1, "days" => 8 },
      { "type" => "approve", "request" => 2, "days" => 8 },
      { "type" => "reject", "request" => 3 }
    ]
  end

  def test_rejection_is_a_normal_outcome_and_is_compared
    adapter = EnvelopeBalance.new
    report = H.run(envelope_sequence, adapter: adapter, model: EnvelopeModel.new, seed: 11)
    assert_equal "agree", report.fetch("status")
    assert_equal [1], report.fetch("rejected_steps")
    assert_equal "rejected", report.dig("steps", 1, "implementation_status")
    assert_equal "rejected", report.dig("steps", 1, "model_status")
    assert_equal "over_balance", report.dig("steps", 1, "implementation_result")
    assert_equal 11, report.fetch("seed")
    assert_match(/\A[0-9a-f]{64}\z/, report.fetch("implementation_sha256"))
    assert_match(/\A[0-9a-f]{64}\z/, report.fetch("model_sha256"))
  end

  def test_nondeterministic_transition_is_not_reported_as_agreement
    report = H.run([{ "type" => "approve", "request" => 1, "days" => 2, "nondeterministic" => true }],
                   adapter: NondeterministicAdapter.new, model: EnvelopeModel.new)
    assert_equal "nondeterministic", report.fetch("status")
    assert_equal [0], report.fetch("nondeterministic_steps")
    assert_equal "nondeterministic", report.dig("steps", 0, "status")
    refute_equal "agree", report.fetch("status")
  end

  def test_abnormal_termination_records_the_stage_and_remaining_actions
    report = H.run([
      { "type" => "approve", "request" => 1, "days" => 2 },
      { "type" => "explode" },
      { "type" => "reject", "request" => 2 }
    ], adapter: RaisingAdapter.new, model: EnvelopeModel.new)
    assert_equal "error", report.fetch("status")
    assert_equal true, report.fetch("abnormal_termination")
    assert_equal 2, report.fetch("step_count")
    assert_equal "adapter", report.dig("steps", 1, "detail", "stage")
    assert_equal "RuntimeError", report.dig("steps", 1, "detail", "error_class")
    assert_equal [{ "type" => "reject", "request" => 2 }], report.fetch("remaining_actions")
  end

  def test_reset_runs_before_every_trace_and_reset_failure_is_reported
    adapter = EnvelopeBalance.new
    first = H.run(envelope_sequence, adapter: adapter, model: EnvelopeModel.new)
    second = H.run(envelope_sequence, adapter: adapter, model: EnvelopeModel.new)
    assert_equal "agree", first.fetch("status")
    assert_equal "agree", second.fetch("status")
    assert_equal 2, adapter.resets
    assert_equal 8, second.dig("steps", 0, "implementation", "used")
  end

  def test_stateful_pbt_sequence_generation_and_execution_use_the_same_harness
    operations = {
      "approve" => {
        "arguments" => { "days" => { "type" => "integer", "min" => 1, "max" => 3 } },
        "enabled" => ->(state) { state.fetch("used") < 10 },
        "transition" => ->(state, action) { state.merge("used" => state.fetch("used") + action.fetch("days")) }
      },
      "reject" => {
        "arguments" => { "request" => { "type" => "integer", "min" => 1, "max" => 3 } }
      }
    }
    generated = H.generate_sequence(operations: operations, seed: 17, length: 6, initial_state: { "used" => 0 })
    assert_equal 17, generated.fetch("seed")
    assert_equal 6, generated.fetch("actions").length
    assert_equal "length_limit", generated.fetch("stopped")

    report = H.run(generated.fetch("actions"), adapter: GeneratedOperationsAdapter.new,
                   model: GeneratedOperationsAdapter.new, operations: operations, seed: generated.fetch("seed"))
    assert_equal "agree", report.fetch("status")
    assert_equal generated.fetch("actions"), report.fetch("steps").map { |step| step.fetch("action") }
  end

  def test_quint_itf_trace_is_accepted_by_the_same_loader
    path = File.join(__dir__, "fixtures/stateful/quint_trace.itf.json")
    actions = H.load_sequence(path)
    assert_equal %w[approve reject], actions.map { |action| action.fetch("type") }
    report = H.run(actions, adapter: BalanceAdapter.new, model: BalanceModel.new, seed: 5)
    assert_equal "agree", report.fetch("status")
    assert_equal 2, report.fetch("step_count")
    assert_equal 5, report.fetch("seed")
  end

  def test_shrink_retains_seed_and_hashes_and_produces_a_regression_asset
    report = H.shrink(sequence, adapter: DriftingAdapter.new, model: BalanceModel.new,
                      seed: 42, implementation_sha256: "a" * 64, model_sha256: "b" * 64)
    assert_equal 42, report.fetch("seed")
    assert_equal "a" * 64, report.fetch("implementation_sha256")
    assert_equal "b" * 64, report.fetch("model_sha256")
    assert_equal 42, report.dig("replay", "seed")
    assert_equal "disagree", report.dig("replay", "status")
    artifact = H.regression_artifact(report)
    assert_equal report.fetch("sequence"), artifact.fetch("sequence")
    assert_equal report.fetch("failure_signature"), artifact.fetch("failure_signature")
    assert_equal 42, artifact.fetch("seed")
    assert_match(/\A[0-9a-f]{64}\z/, artifact.fetch("implementation_sha256"))
    assert_match(/\A[0-9a-f]{64}\z/, artifact.fetch("model_sha256"))
    Dir.mktmpdir do |directory|
      path = File.join(directory, "regression.json")
      H.write_regression_artifact(report, path)
      assert_equal artifact, JSON.parse(File.read(path))
    end
  end

  def test_operation_contract_rejects_unknown_enabledness_shapes
    assert_raises(H::InvalidOperationContract) do
      H.generate_sequence(operations: { "x" => { "enabled" => true } }, seed: 1, length: 1)
    end
    assert_raises(H::InvalidOperationContract) do
      H.generate_sequence(operations: { "x" => { "arguments" => { "n" => { "type" => "unknown" } } } }, seed: 1, length: 1)
    end
  end

  def test_shrink_reduces_integer_action_values_within_the_operation_domain
    operations = {
      "approve" => { "arguments" => { "request" => { "type" => "integer", "min" => 1, "max" => 3 },
                                      "days" => { "type" => "integer", "min" => 1, "max" => 4 } } },
      "reject" => { "arguments" => { "request" => { "type" => "integer", "min" => 1, "max" => 3 } } }
    }
    report = H.shrink([{ "type" => "approve", "request" => 2, "days" => 4 }],
                      adapter: ValueDriftAdapter.new, model: BalanceModel.new,
                      operations: operations, seed: 8)
    assert_operator report.fetch("values_reduced"), :>=, 1
    assert_equal 1, report.dig("sequence", 0, "days")
    assert_equal "disagree", report.dig("replay", "status")
    assert_equal report.fetch("failure_signature"), report.dig("replay", "failure_signature")
    assert_equal true, report.dig("measure", "strictly_decreasing")
    assert_operator report.dig("visited_inputs"), :>, 0
    assert_operator report.dig("budget", "executed"), :>, 0
    assert_equal "local_minimum", report.fetch("stop_reason")
  end

  # -------------------------------------------------------------------
  # #35 R1-R4: final replay signature gate, artifact binding, budget,
  # deterministic flake/reset/nondeterminism classes.
  # -------------------------------------------------------------------

  class FinalAgreeAdapter
    attr_reader :resets

    def initialize
      @resets = 0
    end

    def reset
      @resets += 1
      @state = { "used" => 0 }
    end

    def apply(_action)
      { "status" => "ok", "state" => { "used" => @resets >= 2 ? 1 : 0 }, "result" => :ok }
    end
  end

  class AlwaysOneModel
    attr_reader :state

    def reset
      @state = { "used" => 1 }
    end

    def apply(_action)
      { "status" => "ok", "state" => { "used" => 1 }, "result" => :ok }
    end
  end

  class ChangingErrorAdapter
    def initialize
      @calls = 0
    end

    def reset
      @calls = 0 if @calls.nil?
    end

    def apply(_action)
      @calls += 1
      raise ArgumentError, "first failure" if @calls == 1

      raise RuntimeError, "second failure"
    end
  end

  class FinalResetFailureAdapter
    def initialize
      @resets = 0
    end

    def reset
      @resets += 1
      raise "reset broken" if @resets >= 2

      @state = { "used" => 0 }
    end

    def apply(_action)
      { "status" => "ok", "state" => { "used" => 0 }, "result" => :ok }
    end
  end

  def one_action
    [{ "type" => "noop" }]
  end

  def test_final_replay_agree_is_nondeterministic_not_a_reduced_counterexample
    report = H.shrink(one_action, adapter: FinalAgreeAdapter.new, model: AlwaysOneModel.new)
    assert_equal "non_reproducible", report.fetch("status")
    assert_equal false, report.fetch("reproduced")
    assert_equal "final_replay_signature_mismatch", report.fetch("reason")
    refute_equal report.fetch("failure_signature"), report.fetch("final_failure_signature")
    assert_raises(H::InvalidSequence) { H.regression_artifact(report) }
    diagnostic = H.diagnostic_artifact(report)
    assert_equal "rails_formal_stateful_diagnostic", diagnostic.fetch("kind")
    assert_equal false, diagnostic.fetch("reproduced")
  end

  def test_final_replay_with_a_different_exception_is_non_reproducible
    report = H.shrink(one_action, adapter: ChangingErrorAdapter.new, model: AlwaysOneModel.new)
    assert_equal "non_reproducible", report.fetch("status")
    assert_equal "ArgumentError", report.dig("failure_signature", "error_class")
    assert_equal "RuntimeError", report.dig("final_failure_signature", "error_class")
    assert_equal "final_replay_signature_mismatch", report.fetch("reason")
  end

  class ErrorSiteAdapter < AlwaysOneModel
    def apply(action)
      raise ArgumentError, "original" if action.fetch("days") == 1

      raise ArgumentError, "original"
    end
  end

  class ErrorMessageAdapter < AlwaysOneModel
    def apply(action)
      raise ArgumentError, (action.fetch("days") == 1 ? "other" : "original")
    end
  end

  def test_shrink_distinguishes_same_class_errors_by_call_site_and_message
    ops = { "approve" => { "arguments" => { "days" => { "type" => "integer", "min" => 1, "max" => 4 } } } }
    [ErrorSiteAdapter, ErrorMessageAdapter].each do |component|
      %w[adapter model].each do |stage|
        pair = { adapter: AlwaysOneModel.new, model: AlwaysOneModel.new }
        pair[stage.to_sym] = component.new
        report = H.shrink([{ "type" => "approve", "days" => 4 }], operations: ops, **pair)
        assert_equal "reduced", report.fetch("status")
        assert_equal 2, report.dig("sequence", 0, "days")
        detail = report.dig("failure_signature", "detail")
        assert_equal stage, detail.fetch("stage")
        assert_equal "ArgumentError: original", detail.fetch("error")
        assert_match(/\A[0-9a-f]{64}\z/, detail.fetch("error_origin"))
        assert_equal detail, report.dig("replay", "steps", 0, "detail")
      end
    end
  end

  def test_initial_state_read_failure_cannot_be_reported_as_agreement
    adapter = AlwaysOneModel.new
    def adapter.state
      raise IOError, "initial state unavailable"
    end
    report = H.run(one_action, adapter: adapter, model: AlwaysOneModel.new)
    assert_equal "error", report.fetch("status")
    assert_equal "IOError", report.dig("reset", "error_class")
    assert_empty report.fetch("steps")
  end

  def test_final_reset_failure_is_non_reproducible
    report = H.shrink(one_action, adapter: FinalResetFailureAdapter.new, model: AlwaysOneModel.new)
    assert_equal "non_reproducible", report.fetch("status")
    assert_equal "reset_failed_on_final_replay", report.fetch("reason")
    assert_equal "error", report.dig("replay", "reset", "status")
  end

  def test_nondeterministic_original_is_incomplete_not_reduced
    report = H.shrink([{ "type" => "approve", "request" => 1, "days" => 2, "nondeterministic" => true }],
                      adapter: NondeterministicAdapter.new, model: EnvelopeModel.new)
    assert_equal "incomplete", report.fetch("status")
    assert_equal "nondeterministic_original", report.fetch("reason")
    assert_equal false, report.fetch("reproduced")
    assert_raises(H::InvalidSequence) { H.regression_artifact(report) }
  end

  def test_budget_exhaustion_is_incomplete_not_reduced
    report = H.shrink(sequence, adapter: DriftingAdapter.new, model: BalanceModel.new,
                      seed: 3, budget: 1)
    assert_equal "incomplete", report.fetch("status")
    assert_equal "shrink_budget_exhausted", report.fetch("reason")
    assert_equal true, report.dig("budget", "exhausted")
    assert_operator report.dig("budget", "executed"), :>=, 1
    assert_equal true, report.fetch("reproduced")
    assert_raises(H::InvalidSequence) { H.regression_artifact(report) }
  end

  class SameSignatureDrift < FinalAgreeAdapter
    def apply(_action)
      { "status" => "ok", "state" => { "used" => -resets }, "result" => resets }
    end
  end

  def test_same_signature_with_different_state_and_result_is_not_reproduction
    report = H.shrink(one_action, adapter: SameSignatureDrift.new, model: AlwaysOneModel.new, seed: 5)
    assert_equal report.fetch("original_failure_signature"), report.fetch("final_failure_signature")
    assert_equal "non_reproducible", report.fetch("status")
    assert_equal "final_replay_observation_mismatch", report.fetch("reason")
    assert_raises(H::InvalidSequence) { H.regression_artifact(report) }
  end

  def test_regression_rejects_changed_metadata_and_recomputed_observations
    bindings = { implementation_sha256: "a" * 64, model_sha256: "b" * 64 }
    report = H.shrink(sequence, adapter: DriftingAdapter.new, model: BalanceModel.new, seed: 42, **bindings)
    assert_raises(H::InvalidSequence) { H.regression_artifact(report.merge("original_failure_signature" => {})) }
    assert_raises(H::InvalidSequence) { H.regression_artifact(report.merge("sequence" => [])) }
    asset = JSON.parse(JSON.generate(H.regression_artifact(report)))
    verify = ->(data) { H.verify_regression_artifact(data, adapter: DriftingAdapter.new, model: BalanceModel.new, **bindings) }
    assert verify.call(asset).fetch("matched")
    { "seed" => 99, "original_failure_signature" => {}, "final_failure_signature" => {},
      "reset" => { "required" => false }, "expected_status" => nil }.each do |key, value|
      invalid = verify.call(asset.merge(key => value))
      refute invalid.fetch("matched")
      assert_includes invalid.fetch("mismatches"), key
    end
    asset.fetch("replay").fetch("steps").last["implementation_result"] = "changed"
    asset["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(asset.except("artifact_sha256")))
    assert_equal "non_reproducible", verify.call(asset).fetch("status")
  end

  def test_rehashed_inconsistent_reduction_history_is_rejected
    bindings = { implementation_sha256: "a" * 64, model_sha256: "b" * 64 }
    report = H.shrink(sequence, adapter: DriftingAdapter.new, model: BalanceModel.new, seed: 42, **bindings)
    asset = H.regression_artifact(report)
    changes = [
      ->(r) { r["stop_reason"] = "candidate_budget_exhausted" },
      ->(r) { r["budget"]["exhausted"] = true },
      ->(r) { r["budget"]["executed"] = r["budget"]["candidate_executions"] + 1 },
      ->(r) { r["measure"]["trace"] << r["measure"]["final"] },
      ->(r) { r["measure"]["final"] = [1, 9] },
      ->(r) { r["replay"]["seed"] = 42.0 }
    ]
    changes.each do |change|
      changed = JSON.parse(JSON.generate(report))
      change.call(changed)
      assert_raises(H::InvalidSequence) { H.regression_artifact(changed) }
      tampered = JSON.parse(JSON.generate(asset))
      change.call(tampered)
      tampered["artifact_sha256"] = Digest::SHA256.hexdigest(JSON.generate(tampered.except("artifact_sha256")))
      result = H.verify_regression_artifact(tampered, adapter: DriftingAdapter.new, model: BalanceModel.new, **bindings)
      refute result.fetch("matched")
    end
    fake = H.shrink(sequence, adapter: DriftingAdapter.new, model: BalanceModel.new, seed: 42,
                    implementation_sha256: "unknown")
    assert_raises(H::InvalidSequence) { H.regression_artifact(fake) }
  end

  def test_regression_artifact_is_bound_to_hashes_and_sequence_digest
    report = H.shrink(sequence, adapter: DriftingAdapter.new, model: BalanceModel.new,
                      seed: 42, implementation_sha256: "a" * 64, model_sha256: "b" * 64)
    artifact = H.regression_artifact(report)
    assert_equal 2, artifact.fetch("schema_version")
    assert_match(/\A[0-9a-f]{64}\z/, artifact.fetch("sequence_sha256"))
    assert_match(/\A[0-9a-f]{64}\z/, artifact.fetch("operation_contract_sha256"))
    assert_match(/\A[0-9a-f]{64}\z/, artifact.fetch("projection_sha256"))
    assert_equal artifact.fetch("failure_signature"), artifact.fetch("original_failure_signature")
    assert_equal artifact.fetch("failure_signature"), artifact.fetch("final_failure_signature")
    assert_equal({ "required" => true, "status" => "ok" }, artifact.fetch("reset"))

    verified = H.verify_regression_artifact(
      artifact, adapter: DriftingAdapter.new, model: BalanceModel.new,
      implementation_sha256: "a" * 64, model_sha256: "b" * 64
    )
    assert_equal "reproduced", verified.fetch("status"), verified.inspect
    assert_equal true, verified.fetch("matched")

    tampered = artifact.merge("sequence_sha256" => "c" * 64)
    rejected = H.verify_regression_artifact(
      tampered, adapter: DriftingAdapter.new, model: BalanceModel.new,
      implementation_sha256: "a" * 64, model_sha256: "b" * 64
    )
    assert_equal "hash_mismatch", rejected.fetch("status")
    assert_includes rejected.fetch("mismatches"), "sequence_sha256"

    changed_impl = artifact.merge("sequence" => artifact.fetch("sequence") + [{ "type" => "reject", "request" => 9 }])
    rejected = H.verify_regression_artifact(
      changed_impl, adapter: DriftingAdapter.new, model: BalanceModel.new,
      implementation_sha256: "a" * 64, model_sha256: "b" * 64
    )
    assert_equal "hash_mismatch", rejected.fetch("status")
    assert_includes rejected.fetch("mismatches"), "sequence_sha256"

    changed_projection = H.verify_regression_artifact(
      artifact, adapter: DriftingAdapter.new, model: BalanceModel.new,
      projection: ->(state) { state.merge("extra" => true) },
      implementation_sha256: "a" * 64, model_sha256: "b" * 64
    )
    assert_equal "hash_mismatch", changed_projection.fetch("status")
  end

  def test_operation_contract_hash_binds_shrink_and_artifact
    operations = {
      "approve" => { "arguments" => { "request" => { "type" => "integer", "min" => 1, "max" => 3 },
                                      "days" => { "type" => "integer", "min" => 1, "max" => 4 } },
                     "allowed_results" => %w[ok rejected] },
      "reject" => { "arguments" => { "request" => { "type" => "integer", "min" => 1, "max" => 3 } } }
    }
    # The shared fixture ends with request 4, outside this contract's 1..3.
    assert_raises(H::InvalidSequence) do
      H.shrink(sequence, adapter: DriftingAdapter.new, model: BalanceModel.new, operations: operations)
    end
    valid = sequence
    valid.last["request"] = 3
    report = H.shrink(valid, adapter: DriftingAdapter.new, model: BalanceModel.new,
                      operations: operations, seed: 7, implementation_sha256: "a" * 64,
                      model_sha256: "b" * 64)
    artifact = H.regression_artifact(report)
    assert_equal operations_sha(report), artifact.fetch("operation_contract_sha256")
    verified = H.verify_regression_artifact(
      artifact, adapter: DriftingAdapter.new, model: BalanceModel.new, operations: operations,
      implementation_sha256: "a" * 64, model_sha256: "b" * 64
    )
    assert_equal "reproduced", verified.fetch("status"), verified.inspect

    other_operations = operations.merge("approve" => operations.fetch("approve").merge("allowed_results" => %w[ok]))
    rejected = H.verify_regression_artifact(
      artifact, adapter: DriftingAdapter.new, model: BalanceModel.new, operations: other_operations,
      implementation_sha256: "a" * 64, model_sha256: "b" * 64
    )
    assert_equal "hash_mismatch", rejected.fetch("status")
    assert_includes rejected.fetch("mismatches"), "operation_contract_sha256"
  end

  def test_removing_the_final_replay_signature_gate_is_detected_by_the_regression_test
    source = File.read(File.join(__dir__, "../lib/rails_formal/stateful_harness.rb"), encoding: "utf-8")
    gate = 'reproduced = !final["timed_out"] && reset_ok && final_signature == signature && replay_matches'
    assert_includes source, gate
    mutated = source.sub(gate, "reproduced = true")
    refute_equal source, mutated
    eval(mutated.gsub("module RailsFormal", "module MutantRailsFormal"), TOPLEVEL_BINDING, "mutant_stateful_harness.rb")

    canonical = H.shrink(one_action, adapter: FinalAgreeAdapter.new, model: AlwaysOneModel.new)
    mutant = MutantRailsFormal::StatefulHarness.shrink(
      one_action, adapter: FinalAgreeAdapter.new, model: AlwaysOneModel.new
    )
    assert_equal "non_reproducible", canonical.fetch("status")
    assert_equal "reduced", mutant.fetch("status"),
                 "the mutant ignores the final signature; the canonical assertion kills it"
  end

  def operations_sha(report)
    report.fetch("operation_contract_sha256")
  end

  class ResultAdapter < AlwaysOneModel
    def initialize(result)
      @result = result
    end

    def apply(action)
      super.merge("result" => @result)
    end
  end

  def test_result_and_permitted_status_are_part_of_agreement
    compare = lambda do |actual, expected, contract|
      H.run(one_action, adapter: ResultAdapter.new(actual), model: ResultAdapter.new(expected),
            operations: { "noop" => contract }).fetch("status")
    end
    assert_equal "disagree", compare.call(1, 1.0, {})
    assert_equal "disagree", compare.call(1, 1, { "allowed_results" => ["rejected"] })
    fields = { "result_fields" => ["http_status"] }
    actual = { "http_status" => 201, "body" => "created" }
    assert_equal "agree", compare.call(actual, { "http_status" => 201 }, fields)
    assert_equal "disagree", compare.call(actual, { "http_status" => 200 }, fields)
    assert_equal "disagree", compare.call({}, {}, fields)
    refute_equal H.contract_digest("noop" => fields), H.contract_digest("noop" => {})
  end

  class FailureSwitchAdapter < AlwaysOneModel
    def apply(action)
      result = super
      if action.fetch("n").zero?
        result["result"] = :unexpected
      else
        result["state"]["used"] = 2
      end
      result
    end
  end

  def test_shrinking_does_not_replace_state_failure_with_result_failure
    contract = { "check" => { "arguments" => { "n" => { "type" => "integer", "min" => 0, "max" => 1 } } } }
    trace = [{ "type" => "check", "n" => 1 }]
    report = H.shrink(trace, adapter: FailureSwitchAdapter.new, model: AlwaysOneModel.new, operations: contract, seed: 51)
    assert_equal "reduced", report.fetch("status")
    assert_equal trace, report.fetch("sequence")
    assert_equal ["states_agree"], report.dig("final_failure_signature", "differences")
    assert_equal ["results_agree"], report.dig("value_attempts", 0, "signature", "differences")
  end

  class PrefixAdapter < AlwaysOneModel
    def reset
      @prepared = false
      super
    end

    def apply(action)
      @prepared = true if action["type"] == "prepare"
      result = super
      if action["type"] == "check" && (@prepared || action["n"].zero?)
        result["state"]["used"] = 2
      end
      result
    end
  end

  def test_integer_shrink_can_unlock_prefix_deletion
    trace = [{ "type" => "prepare" }, { "type" => "check", "n" => 4 }]
    contract = { "prepare" => {}, "check" => { "arguments" => { "n" => { "type" => "integer", "min" => 0, "max" => 4 } } } }
    args = { adapter: PrefixAdapter.new, model: AlwaysOneModel.new, operations: contract, seed: 12 }
    report = H.shrink(trace, **args)
    assert_equal [{ "type" => "check", "n" => 0 }], report["sequence"]
    assert_equal "local_minimum", report["stop_reason"]
    assert_equal [[2, 8], [2, 0], [1, 0]], report.dig("measure", "trace")
    short = H.shrink(trace, **args, budget: 3)
    assert_equal "incomplete", short["status"]
    assert_equal "candidate_budget_exhausted", short["stop_reason"]
  end

  def test_deleting_a_required_prefix_is_not_a_legal_reduction
    operations = {
      "approve" => { "arguments" => {
        "days" => { "type" => "integer", "min" => 1, "max" => 4 },
        "request" => { "type" => "integer", "min" => 1, "max" => 3 }
      }, "transition" => ->(s, a) { s.merge("available" => a["days"]) } },
      "reject" => { "arguments" => { "request" => { "type" => "integer", "min" => 1, "max" => 3 } },
                    "enabled" => ->(s) { s.fetch("available", 0) >= 2 } }
    }
    actions = sequence.values_at(0, 2)
    report = H.shrink(actions, adapter: DriftingAdapter.new, model: BalanceModel.new,
                      operations: operations, seed: 33)
    assert_equal "reduced", report.fetch("status")
    assert_equal %w[approve reject], report.fetch("sequence").map { |a| a["type"] }
    assert_equal 2, report.dig("sequence", 0, "days")
    assert_includes report.fetch("attempts").map { |a| a["status"] }, "invalid_domain"
    assert_includes report.fetch("value_attempts").map { |a| a["status"] }, "invalid_domain"
    asset = H.regression_artifact(report)
    assert H.verify_regression_artifact(asset, adapter: DriftingAdapter.new,
                                        model: BalanceModel.new, operations: operations).fetch("matched")
  end

  def test_rails_generated_domain_and_concrete_actions_round_trip
    require_relative "../rails_example/test/stateful_rails_harness"
    ops = RailsFormal::RailsExampleStateful.operations
    initial = { "created" => [], "approved" => [], "keys" => {}, "total" => 4, "used" => 0 }
    100.times do |seed|
      generated = H.generate_sequence(operations: ops, seed: seed, length: 10, initial_state: initial)
      actions = generated.fetch("actions")
      assert_equal 10, actions.length, "seed #{seed}"
      assert_equal "length_limit", generated.fetch("stopped")
      concrete = actions.map { |a| ops.fetch(a["type"]).fetch("to_action").call(a) }
      assert H.valid_trace?(concrete, ops, initial), "seed #{seed}"
      assert_equal actions, concrete.map { |a| H.generator_action(a, ops.fetch(a["type"])) }
    end
    create = { "type" => "create_request", "request_id" => 1, "actor_id" => 1,
               "employee_id" => 1, "idempotency_key" => "key-a", "days" => 1 }
    assert H.valid_trace?([create], ops, initial)
    [create.merge("actor_id" => 2), create.merge("days" => 0), create.merge("unknown" => 1),
     create.except("idempotency_key"), create.merge("idempotency_key" => "key-c"),
     create.merge("idempotency_key" => "key-x", "expected_status" => 999),
     create.merge("expected_status" => "999"), create.merge("type" => "unknown")].each do |action|
      refute H.valid_trace?([action], ops, initial)
    end
    refute H.valid_trace?([create, create.merge("request_id" => 2)], ops, initial)
    refute H.valid_action_value?({ "type" => "approve", "days" => 1,
                                   "request_id" => 1, "actor_id" => 10.0 }, ops)
  end

  def test_repeat_agreement_requires_the_entire_observation
    actions = one_action
    report = H.run(actions, adapter: AlwaysOneModel.new, model: AlwaysOneModel.new, seed: 7)
    assert_equal "agree", H.repeated_run_status(actions, report, H.deep_copy(report))
    %w[error disagree nondeterministic].each do |status|
      assert_equal "non_reproducible", H.repeated_run_status(actions, report, report.merge("status" => status))
    end
    %w[model model_result implementation_result enabled].each do |field|
      other = H.deep_copy(report)
      other.fetch("steps").first[field] = "drift"
      assert_equal "non_reproducible", H.repeated_run_status(actions, report, other)
    end
    assert_equal "incomplete", H.repeated_run_status([], report, report)
    truncated = report.merge("steps" => [])
    assert_equal "incomplete", H.repeated_run_status(actions, truncated, truncated)
  end

  def test_sampling_exhaustion_is_distinct_from_an_empty_enabled_set
    definition = { "arguments" => { "n" => { "type" => "integer", "max" => 20 } },
                   "enabled" => ->(_state, _action) { false } }
    generated = H.generate_sequence(operations: { "pick" => definition }, seed: 1, length: 1)
    assert_equal "no_enabled_operation", generated.fetch("stopped")
    definition["arguments"]["n"]["max"] = 1_000_000
    generated = H.generate_sequence(operations: { "pick" => definition }, seed: 1, length: 1)
    assert_equal "sampling_limit", generated.fetch("stopped")
    definition["enabled"] = ->(_state) { raise "guard failed" }
    assert_raises(RuntimeError) { H.generate_sequence(operations: { "pick" => definition }, seed: 1, length: 1) }
  end

  def test_rails_runner_rejects_vacuous_samples_before_boot
    require "open3"
    runner = File.expand_path("../rails_example/test/run_stateful_pbt.rb", __dir__)
    %w[--seeds --length].product(%w[0 -1]).each do |flag, value|
      out, err, status = Open3.capture3(RbConfig.ruby, runner, flag, value)
      refute status.success?
      assert_empty out
      assert_includes err, "must be positive"
    end
  end
end
