# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/spec_views"
require_relative "../lib/rails_formal/verification_portfolio"

# Regression tests for issue #42 R1-R3. They execute the real Quint converter,
# a real Quint ITF generation run, and the real Rails/SQLite replay path. The
# neutral fixtures contain no customer or internal data.
class Review42SimulatorTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  RUBY_BIN = RbConfig.ruby
  QUINT = ENV.fetch("QUINT_BIN", "quint")
  CONVERTER = File.join(ROOT, "tools/rspec_to_quint.rb")
  RAILS_SPEC = File.join(ROOT, "rails_example/spec/rails_leave_approval_spec.rb")
  TRACE_FIXTURE = "test/fixtures/spec_views/leave_itf.json"
  MODEL_FIXTURE = "rails_example/quint/rails_core.qnt"
  IMPLEMENTATION_FIXTURE = "rails_example/app/controllers/rails_leave_requests_controller.rb"
  V = RailsFormal::SpecViews

  def fixture(name)
    JSON.parse(File.read(File.join(ROOT, "test/fixtures/spec_views", name)))
  end

  def digest(path)
    Digest::SHA256.hexdigest(File.binread(File.join(ROOT, path)).gsub("\r\n", "\n"))
  end

  def git_head
    stdout, stderr, status = Open3.capture3("git", "rev-parse", "HEAD", chdir: ROOT)
    assert status.success?, stderr
    stdout.strip
  end

  def base_claim(overrides = {})
    {
      "runner" => "rails_itf_replay",
      "trace" => TRACE_FIXTURE,
      "total_days" => 4,
      "model" => MODEL_FIXTURE,
      "commit" => git_head,
      "trace_sha256" => digest(TRACE_FIXTURE),
      "model_sha256" => digest(MODEL_FIXTURE),
      "implementation_sha256" => digest(IMPLEMENTATION_FIXTURE),
      "initial_state" => { "total" => 4, "used" => 0 }
    }.merge(overrides)
  end

  def simulator_for(claim, trace_path: File.join(ROOT, TRACE_FIXTURE))
    V::Simulator.new(
      { "states" => [{ "used" => 0, "total" => 4 }] },
      trace_path: trace_path, root: ROOT, live_replay: claim
    )
  end

  def test_r1_r3_real_quint_itf_and_real_rails_replay_are_compared_on_the_same_trace
    Dir.mktmpdir("review-42-quint") do |directory|
      qnt, itf = generate_quint_itf(directory)
      claim = base_claim(
        "trace" => itf, "model" => qnt,
        "trace_sha256" => Digest::SHA256.hexdigest(File.binread(itf).gsub("\r\n", "\n")),
        "model_sha256" => Digest::SHA256.hexdigest(File.binread(qnt).gsub("\r\n", "\n"))
      )
      report = simulator_for(claim, trace_path: itf).run_script(%w[replay scope])

      replay = report.fetch("replay")
      assert_equal "verified", replay.fetch("status"), replay["reason"]
      assert_equal "ok", report.fetch("status")
      assert_equal "live_rails", report.fetch("evidence_level")
      assert_equal true, replay.fetch("live")
      assert_equal true, replay.fetch("verified")
      assert_equal true, replay.fetch("executed")
      assert_equal "match", replay.dig("comparison", "status")
      assert_equal git_head, replay.fetch("commit")
      assert_equal Digest::SHA256.hexdigest(File.binread(itf).gsub("\r\n", "\n")), replay.fetch("trace_sha256")

      action_types = replay.fetch("actions").map { |action| action.fetch("type") }
      assert_includes action_types, "create_request"
      assert_includes action_types, "approve"
      statuses = replay.fetch("steps").map { |step| step.fetch("status") }
      assert_equal [201, 200], statuses
      assert_equal [0, 2], replay.fetch("steps").map { |step| step.fetch("used") }

      assert_equal "live_rails_replay", report.dig("scope", "mode")
      assert_equal true, report.dig("scope", "live_replay")
      assert_equal "live_rails", report.dig("scope", "observed_behavior")
      assert_equal "quint_itf", report.dig("scope", "expected_behavior")
      assert_equal "live_rails", report.dig("observed", "source")
      assert_empty report.dig("scope", "differences")
      assert report.dig("scope", "gaps").join(" ").include?("callbacks")
    end
  end

  def test_r1_r3_forged_hashes_unregistered_runner_stale_commit_other_trace_and_wrong_actions_are_not_live
    forged = {
      "schema_version" => 1, "kind" => "rails_formal_live_rails_replay",
      "provenance" => "live_rails_sqlite", "evidence_kind" => "live_execution",
      "trace_sha256" => "a" * 64, "status" => "passed",
      "steps" => [{ "operation" => "create_request", "status" => 201 }]
    }
    assert_rejected(forged, "rejected")

    assert_rejected(base_claim("runner" => "unregistered_oracle"), "rejected")
    assert_rejected(base_claim("commit" => "0" * 40), "stale")
    assert_rejected(base_claim("implementation_sha256" => "a" * 64), "stale")
    assert_rejected(base_claim("model_sha256" => "c" * 64), "stale")
    assert_rejected(base_claim("trace_sha256" => "b" * 64), "stale")
    assert_rejected(base_claim("initial_state" => { "total" => 4, "used" => 1 }), "rejected")

    different_actions = [{
      "type" => "approve", "actor_id" => 10, "request_id" => 1, "days" => 2,
      "expected_status" => 200, "expected_used" => 2
    }]
    assert_rejected(base_claim("actions" => different_actions), "rejected")

    provenance = base_claim("provenance" => "fixture")
    report = simulator_for(provenance).run_script(%w[replay scope])
    assert_equal "rejected", report.dig("replay", "status")
    assert_equal false, report.dig("replay", "live")
    refute_equal "ok", report.fetch("status")
  end

  def test_r1_and_r3_forged_observed_values_are_rejected_by_fresh_execution
    forged = base_claim(
      "steps" => [
        { "step" => 1, "operation" => "create_request", "status" => 999, "used" => 99 },
        { "step" => 2, "operation" => "approve", "status" => 999, "used" => 99 }
      ]
    )
    report = simulator_for(forged).run_script(%w[replay scope])
    replay = report.fetch("replay")
    assert_equal "mismatch", replay.fetch("status"), replay["reason"]
    assert_equal false, replay.fetch("live")
    assert_equal true, replay.fetch("executed")
    assert_includes replay.fetch("reason"), "recorded observed values differ"
    refute_equal "ok", report.fetch("status")
    assert_equal "mismatch", report.dig("scope", "replay_status")
  end

  def test_r3_execution_failure_is_not_reported_as_live_success
    Dir.mktmpdir("review-42-failure") do |directory|
      document = fixture("leave_itf.json")
      document.fetch("states").first.fetch("statusHistory").first["#bigint"] = "500"
      path = File.join(directory, "wrong-expected-status.itf.json")
      File.write(path, JSON.generate(document))
      claim = base_claim(
        "trace" => path,
        "trace_sha256" => Digest::SHA256.hexdigest(File.binread(path).gsub("\r\n", "\n"))
      )
      report = simulator_for(claim, trace_path: path).run_script(%w[replay scope])
      replay = report.fetch("replay")
      assert_equal "failed", replay.fetch("status")
      assert_equal false, replay.fetch("live")
      assert_equal true, replay.fetch("executed")
      refute_equal "ok", report.fetch("status")
      assert_equal "failed", report.dig("scope", "replay_status")
      assert_includes report.dig("scope", "gaps").join(" "), "failed"
    end
  end

  def test_r2_condition_change_action_addition_step_and_reset_invalidate_the_old_replay
    model = fixture("simulator_model.json")
    claim = base_claim

    changed = V::Simulator.new(model: model, root: ROOT, trace_path: File.join(ROOT, TRACE_FIXTURE), live_replay: claim)
    report = changed.run_script(["scope", "set retries 3", "replay", "scope"])
    initial_scope = report.fetch("log").find { |entry| entry["command"] == "scope" }.fetch("scope")
    assert_equal "declared_transition_model", initial_scope.fetch("mode")
    assert_equal "not_run", initial_scope.fetch("replay_status")
    assert_equal false, initial_scope.fetch("live_replay")
    replay = report.fetch("log").find { |entry| entry["command"] == "replay" }.fetch("replay")
    assert_equal "stale", replay.fetch("status")
    assert_equal false, replay.fetch("live")
    assert_equal "stale", report.dig("scope", "replay_status")
    assert_equal "not_observed", report.dig("scope", "observed_behavior")
    refute_equal "ok", report.fetch("status")

    added = V::Simulator.new(model: model, root: ROOT, trace_path: File.join(ROOT, TRACE_FIXTURE), live_replay: claim)
    added_report = added.run_script(["do enqueue", "replay"])
    assert_equal "stale", added_report.dig("replay", "status")
    assert_equal false, added_report.dig("replay", "live")

    stepped = V::Simulator.new(
      fixture("trace.json"), trace_path: File.join(ROOT, TRACE_FIXTURE), root: ROOT, live_replay: claim
    )
    stepped_report = stepped.run_script(["step", "replay"])
    assert_equal 1, stepped_report.fetch("position")
    assert_equal "stale", stepped_report.dig("replay", "status")
    assert_equal false, stepped_report.dig("replay", "live")

    reset = simulator_for(claim)
    reset_report = reset.run_script(%w[scope reset replay])
    assert_equal "not_run", reset_report.dig("log", 0, "scope", "replay_status")
    assert_equal "stale", reset_report.dig("replay", "status")
    assert_equal false, reset_report.dig("replay", "live")
  end

  def test_r2_minimality_requires_reverified_replay_evidence_and_concrete_inputs
    trace = fixture("trace.json")
    counterexample = fixture("async_counterexample.json")

    unverified = V::Simulator.new(trace: trace, counterexample: counterexample)
    explanation = unverified.run_script(%w[explain replay]).fetch("log")
                           .find { |entry| entry["command"] == "explain" }.fetch("explanation")
    assert_equal "unverified", explanation.dig("minimality", "status")
    assert_equal "not_established", explanation.dig("minimality", "claim")
    assert_nil explanation.fetch("minimal_actions")
    assert_equal 2, explanation.fetch("reported_minimal_actions").length
    assert_equal "idle", explanation.dig("initial_state", "values", "status")
    assert_equal "queued", explanation.dig("violating_state", "values", "status")
    assert_equal "enqueue", explanation.fetch("steps").first.fetch("action")
    assert_equal({}, explanation.fetch("steps").first.fetch("inputs"))
    assert_equal "transient", explanation.fetch("steps").last.dig("inputs", "failure")
    assert_equal "queued", explanation.fetch("changed_business_attributes").find { |row| row["field"] == "status" }.fetch("after")
    assert_equal "recorded_fixture", explanation.dig("observed", "source")
    assert_equal false, explanation.dig("observed", "live")

    minimised = fixture("async_counterexample.json")
    minimised["minimization"] = {
      "reverified" => true, "actions_removed" => 1, "values_rewritten" => 0
    }
    verified = V::Simulator.new(trace: trace, counterexample: minimised)
    verified_explanation = verified.run_script(%w[explain]).fetch("log").first.fetch("explanation")
    assert_equal "verified_by_replay", verified_explanation.dig("minimality", "status")
    assert_equal "minimal_under_recorded_replay", verified_explanation.dig("minimality", "claim")
    assert_equal 2, verified_explanation.fetch("minimal_actions").length

    tampered = fixture("async_counterexample.json")
    tampered["minimization"] = { "reverified" => false, "actions_removed" => 0, "values_rewritten" => 0 }
    tampered_report = V::Simulator.new(trace: trace, counterexample: tampered).run_script(%w[explain])
    assert_equal "unverified", tampered_report.dig("log", 0, "explanation", "minimality", "status")

    failed = fixture("async_counterexample.json")
    failed["replays"].first["status"] = "not_reproduced"
    failed_report = V::Simulator.new(trace: trace, counterexample: failed).run_script(%w[explain replay])
    assert_equal "not_reproduced", failed_report.dig("log", 0, "explanation", "observed", "status")
    assert_equal "not_reproduced", failed_report.dig("replay", "status")
    refute_equal "ok", failed_report.fetch("status")
  end

  def test_r2_uses_a_37_minimization_artifact_before_claiming_minimality
    counterexample = fixture("async_counterexample.json")
    replay = lambda do |actions:, values:|
      violated = values.fetch("reached_fail", false) || actions.any? { |action| action["action"] == "fail" }
      {
        "status" => violated ? "violation" : "not_reproduced",
        "violation_signature" => "job_completes"
      }
    end
    artifact = RailsFormal::VerificationPortfolio.minimize_counterexample(
      actions: counterexample.fetch("actions"),
      values: { "reached_fail" => false },
      replay: replay
    )
    assert_equal "minimized", artifact.fetch("status")
    assert_equal true, artifact.dig("minimization", "reverified")
    assert_operator artifact.fetch("actions").length, :<, counterexample.fetch("actions").length

    explained = counterexample.merge(
      "actions" => artifact.fetch("actions"),
      "minimal_actions" => artifact.fetch("actions"),
      "minimization" => artifact.fetch("minimization"),
      "replay_status" => "reproduced",
      "replays" => [{ "status" => "reproduced" }]
    )
    report = V::Simulator.new(trace: fixture("trace.json"), counterexample: explained).run_script(%w[explain])
    explanation = report.fetch("log").first.fetch("explanation")
    assert_equal "verified_by_replay", explanation.dig("minimality", "status")
    assert_equal "minimal_under_recorded_replay", explanation.dig("minimality", "claim")
    assert_equal artifact.fetch("actions").length, explanation.fetch("minimal_actions").length
    assert explanation.fetch("minimal_actions").any? { |action| action["action"] == "fail" }
  end

  def test_r3_cli_labels_expected_and_observed_and_rejects_a_decoded_plan_as_live
    model_report = V::Simulator.new(model: fixture("simulator_model.json"), root: ROOT).run_script(%w[state scope])
    assert_equal "declared_model", model_report.dig("expected", "source")
    assert_equal "none", model_report.dig("observed", "source")
    assert_equal "not_observed", model_report.dig("scope", "observed_behavior")
    assert_equal "declared_transition_model", model_report.dig("scope", "mode")
    assert_equal "model_only", model_report.fetch("evidence_level")
    assert_equal "ok", model_report.fetch("status")

    Dir.mktmpdir("review-42-cli") do |directory|
      claim_path = File.join(directory, "claim.json")
      File.write(claim_path, JSON.generate(base_claim))
      stdout, stderr, code = Open3.capture3(
        RUBY_BIN, File.join(ROOT, "tools/spec_views.rb"), "simulate",
        "--trace", TRACE_FIXTURE, "--live-replay", claim_path, "--script", "replay,scope",
        chdir: ROOT
      )
      assert_equal 0, code.exitstatus, stderr
      report = JSON.parse(stdout)
      assert_equal "ok", report.fetch("status")
      assert_equal true, report.dig("replay", "live")
      assert_equal "live_rails_replay", report.dig("scope", "mode")
      assert_equal "live_rails", report.dig("observed", "source")
      assert_equal "quint_itf", report.dig("expected", "source")
      assert_equal "quint_itf", report.dig("scope", "expected_behavior")

      plan_path = File.join(directory, "plan.json")
      File.write(plan_path, JSON.generate("rails_actions" => []))
      stdout, _stderr, code = Open3.capture3(
        RUBY_BIN, File.join(ROOT, "tools/spec_views.rb"), "simulate",
        "--trace", TRACE_FIXTURE, "--live-replay", plan_path, "--script", "replay",
        chdir: ROOT
      )
      assert_equal 3, code.exitstatus
      report = JSON.parse(stdout)
      assert_equal "rejected", report.dig("replay", "status")
      assert_equal false, report.dig("replay", "live")
      refute_equal "ok", report.fetch("status")
    end
  end

  private

  def assert_rejected(claim, expected_status)
    report = simulator_for(claim).run_script(%w[replay scope])
    assert_equal expected_status, report.dig("replay", "status"), report.dig("replay", "reason")
    assert_equal false, report.dig("replay", "live")
    assert_equal false, report.dig("scope", "live_replay")
    refute_equal "ok", report.fetch("status")
  end

  def generate_quint_itf(directory)
    qnt = File.join(directory, "leave_approval.qnt")
    itf = File.join(directory, "trace.itf.json")
    scenario = "creates once, approves once, and replays without consuming again"
    stdout, stderr, status = Open3.capture3(RUBY_BIN, CONVERTER, "--scenario", scenario, RAILS_SPEC, chdir: ROOT)
    assert status.success?, stderr
    File.write(qnt, stdout)
    _stdout, stderr, status = Open3.capture3(QUINT, "typecheck", qnt, chdir: ROOT)
    assert status.success?, stderr
    _stdout, stderr, status = Open3.capture3(
      QUINT, "run", "--backend=typescript", "--seed=0x0", "--max-steps=5", "--max-samples=1000",
      "--invariant", "used == 0", "--out-itf=#{itf}", qnt, chdir: ROOT
    )
    refute status.success?, "the deliberately false probe invariant must yield a counterexample: #{stderr}"
    assert File.file?(itf), "Quint should save the counterexample ITF"
    [qnt, itf]
  end
end
