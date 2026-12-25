# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/candidate_exchange"

class CandidateExchangeTest < Minitest::Test
  CE = RailsFormal::CandidateExchange
  PC = RailsFormal::PolicyCertificate
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = File.join(ROOT, "test/fixtures/axon04/neutral_candidate_exchange")
  PLAN_PATH = File.join(FIXTURE, "plan.json")
  RESPONSES_PATH = File.join(FIXTURE, "recorded_responses.json")
  EXPECTATIONS_PATH = File.join(FIXTURE, "expectations.json")
  EVIDENCE_PATH = File.join(ROOT, "rails_formal/evidence/axon_04_g1.json")
  STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
  HASH_PATTERN = /\A[0-9a-f]{64}\z/

  PLAN = CE.load_plan(PLAN_PATH)
  RECORDED = CE.load_recorded_document(RESPONSES_PATH)
  EXPECTATIONS = JSON.parse(File.read(EXPECTATIONS_PATH, encoding: "utf-8"))
  CTX_POS = CE.default_context(expression: "a and not(b)", types: { "a" => "bool", "b" => "bool" })
  CTX_AND = CE.default_context(expression: "a and b", types: { "a" => "bool", "b" => "bool" })
  LIMITS = { "max_attempts" => 3, "max_elapsed_ms" => 500, "max_cost_units" => 100 }.freeze
  BASIC_LIMITS = { "max_attempts" => 1, "max_elapsed_ms" => 500, "max_cost_units" => 100 }.freeze

  POS_CANDIDATE = RECORDED.dig("scenarios", "same_candidate_positive", "recorded-lightweight", "responses", 0, "candidate")
  BAD_CANDIDATE = RECORDED.dig("scenarios", "recovery_bad_then_good", "recorded-lightweight", "responses", 0, "candidate")
  GOOD_AND_CANDIDATE = RECORDED.dig("scenarios", "recovery_bad_then_good", "recorded-lightweight", "responses", 1, "candidate")

  class ScriptedProvider
    attr_reader :provider_id, :provider_kind, :requests

    def initialize(provider_id:, provider_kind:, script: [])
      @provider_id = provider_id
      @provider_kind = provider_kind
      @script = script.dup
      @requests = []
    end

    def generate(request)
      @requests << request
      step = @script.shift
      raise "scripted provider exhausted" if step.nil?

      step.call(request)
    end
  end

  def response_for(request, provider_id:, provider_kind:, candidate: nil, failure: nil,
                   cost_units: 0, elapsed_ms: 0, execution: nil)
    execution ||= if provider_kind == "deterministic_transformer"
                    { "mode" => "local_deterministic", "real_model_execution" => false,
                      "provider_version" => "test-deterministic-v1" }
                  else
                    { "mode" => "recorded_offline", "real_model_execution" => false,
                      "recording_id" => "test-recorded-response" }
                  end
    response = {
      "schema_version" => 1,
      "kind" => CE::RESPONSE_KIND,
      "provider_id" => provider_id,
      "provider_kind" => provider_kind,
      "request_id" => request["request_id"],
      "attempt" => request["attempt"],
      "execution" => CE.deep_copy(execution),
      "status" => candidate ? "candidate" : "failure",
      "cost_units" => cost_units,
      "elapsed_ms" => elapsed_ms
    }
    if candidate
      response["candidate"] = CE.deep_copy(candidate)
    else
      response["failure"] = CE.deep_copy(failure || { "reason" => "test_failure", "detail" => "scripted failure" })
    end
    response
  end

  def run_scripted(context, provider_kind:, script:, limits: LIMITS, on_attempt: nil)
    provider_id = "test-#{provider_kind}"
    provider = ScriptedProvider.new(provider_id: provider_id, provider_kind: provider_kind, script: script)
    result = CE.run(context: context, provider: provider, limits: limits,
                    request_id: "test-#{provider_kind}", on_attempt: on_attempt)
    [result, provider]
  end

  def test_c1_common_io_schema_and_recorded_offline_reproduction
    assert_equal false, RECORDED["real_model_execution"]
    assert_equal "recorded_offline", RECORDED["execution_mode"]
    forged_recorded = CE.deep_copy(RECORDED)
    forged_recorded["real_model_execution"] = true
    error = assert_raises(CE::Error) { CE.validate_recorded_document!(forged_recorded) }
    assert_equal "invalid_recorded_reproduction", error.reason

    request_seen = nil
    provider = ScriptedProvider.new(
      provider_id: "test-lightweight", provider_kind: "lightweight_llm",
      script: [lambda do |request|
        request_seen = CE.deep_copy(request)
        response_for(request, provider_id: "test-lightweight", provider_kind: "lightweight_llm",
                             candidate: POS_CANDIDATE, cost_units: 2, elapsed_ms: 10)
      end]
    )
    session = CE.run(context: CE.deep_copy(CTX_POS), provider: provider, limits: BASIC_LIMITS, request_id: "c1-io")
    assert_equal "accepted", session.fetch("status")
    expected_request_keys = %w[
      assumptions attempt checker context_digest expression input_binding_sha256
      kind observations request_id schema_version specification types
    ].sort
    assert_equal expected_request_keys, request_seen.keys.sort
    assert_equal CE::REQUEST_KIND, request_seen["kind"]
    assert_match HASH_PATTERN, request_seen["context_digest"]
    assert_match HASH_PATTERN, request_seen["input_binding_sha256"]

    suite = CE.replay_plan(plan: PLAN, recorded_document: RECORDED, scenario_id: "same_candidate_positive")
    assert_equal "accepted", suite.fetch("status")
    assert_equal true, suite.fetch("offline_reproduction")
    assert_equal false, suite.fetch("real_model_execution")
    assert_equal 3, suite.fetch("sessions").length
    modes = suite.fetch("sessions").flat_map { |row| row.fetch("execution_modes") }.uniq.sort
    assert_equal %w[local_deterministic recorded_offline], modes
    suite.fetch("sessions").each do |row|
      assert_equal false, row.fetch("real_model_execution")
      assert_equal true, row.fetch("offline_reproduction")
      assert_match HASH_PATTERN, row.dig("context_snapshot", "context_digest")
    end

    live = CE.validate_execution!({ "mode" => "live_model", "real_model_execution" => true },
                                  provider_kind: "high_end_llm")
    assert_equal true, live["real_model_execution"]
    error = assert_raises(CE::Error) do
      CE.validate_execution!({ "mode" => "recorded_offline", "real_model_execution" => true,
                               "recording_id" => "forged" }, provider_kind: "lightweight_llm")
    end
    assert_equal "invalid_execution", error.reason
  end

  def test_c1_response_schema_rejects_binding_mismatch_and_execution_confusion
    request = CE.build_request(CE.deep_copy(CTX_POS), attempt: 1, request_id: "schema-request")
    provider = ScriptedProvider.new(provider_id: "test-lightweight", provider_kind: "lightweight_llm")
    valid = response_for(request, provider_id: "test-lightweight", provider_kind: "lightweight_llm",
                                  candidate: POS_CANDIDATE)
    assert_equal true, CE.validate_response(valid, request: request, provider: provider)[:ok]

    cases = {}
    wrong_request = CE.deep_copy(valid)
    wrong_request["request_id"] = "other"
    cases["request binding"] = [wrong_request, "response_binding_mismatch"]
    wrong_attempt = CE.deep_copy(valid)
    wrong_attempt["attempt"] = 2
    cases["attempt binding"] = [wrong_attempt, "response_binding_mismatch"]
    wrong_provider = CE.deep_copy(valid)
    wrong_provider["provider_id"] = "someone-else"
    cases["provider binding"] = [wrong_provider, "response_binding_mismatch"]
    forged_execution = CE.deep_copy(valid)
    forged_execution["execution"] = { "mode" => "recorded_offline", "real_model_execution" => true,
                                      "recording_id" => "forged" }
    cases["recorded claims real execution"] = [forged_execution, "invalid_execution"]
    deterministic_wrong_mode = CE.deep_copy(valid)
    deterministic_wrong_mode["provider_kind"] = "deterministic_transformer"
    deterministic_wrong_mode["provider_id"] = "test-deterministic"
    deterministic_provider = ScriptedProvider.new(provider_id: "test-deterministic",
                                                  provider_kind: "deterministic_transformer")
    both_fields = CE.deep_copy(valid)
    both_fields["failure"] = { "reason" => "extra", "detail" => "unexpected" }
    cases["candidate plus failure"] = [both_fields, "invalid_response_schema"]
    missing_failure = CE.deep_copy(valid)
    missing_failure["status"] = "failure"
    missing_failure.delete("candidate")
    cases["failure without payload"] = [missing_failure, "invalid_response_schema"]
    extra_field = CE.deep_copy(valid)
    extra_field["success"] = true
    cases["extra field"] = [extra_field, "invalid_response_schema"]
    negative_cost = CE.deep_copy(valid)
    negative_cost["cost_units"] = -1
    cases["negative cost"] = [negative_cost, "invalid_response_schema"]

    cases.each do |label, (response, expected_reason)|
      report = CE.validate_response(response, request: request, provider: provider)
      assert_equal false, report[:ok], label
      assert_equal expected_reason, report[:reason], "#{label}: #{report.inspect}"
    end
    deterministic_report = CE.validate_response(deterministic_wrong_mode, request: request,
                                                provider: deterministic_provider)
    assert_equal false, deterministic_report[:ok]
    assert_equal "invalid_execution", deterministic_report[:reason], deterministic_report.inspect

    bad_binding = CE.deep_copy(valid)
    bad_binding["request_id"] = "other"
    result, = run_scripted(
      CE.deep_copy(CTX_POS), provider_kind: "lightweight_llm",
      limits: BASIC_LIMITS,
      script: [->(_request) { bad_binding }]
    )
    assert_equal "rejected", result.fetch("status")
    assert_nil result.fetch("accepted_candidate")
    assert_equal "response_binding_mismatch", result.fetch("failures").first.fetch("reason")
    assert_equal "generator_failure", result.fetch("attempts").first.fetch("outcome")
  end

  def test_c2_same_candidate_same_verdict_across_routes_and_checker_theorem_unchanged
    EXPECTATIONS.fetch("checker_files").each do |relative, expected_digest|
      actual = Digest::SHA256.file(File.join(ROOT, relative)).hexdigest
      assert_equal expected_digest, actual, "fixed checker/theorem file changed: #{relative}"
    end
    assert_equal EXPECTATIONS.fetch("checker_files"), PLAN.dig("checker", "files")

    suite = CE.replay_plan(plan: PLAN, recorded_document: RECORDED, scenario_id: "same_candidate_positive")
    expected_digest = EXPECTATIONS.dig("accepted_candidate_digests", "same_candidate_positive")
    assert_equal [expected_digest], suite.fetch("sessions").map { |row| row.fetch("accepted_candidate_sha256") }.uniq
    suite.fetch("sessions").each do |row|
      assert_equal "accepted", row.fetch("status")
      assert_equal "ast_evaluators_only", row.dig("accepted_check", "guarantee")
      assert_equal "Rails.PolicyCertificate.check_sound", row.dig("accepted_check", "lean_theorem")
    end

    bad_digest = PC.digest_json(BAD_CANDIDATE)
    expected_counterexample = EXPECTATIONS.dig("counterexamples", "rejected_and_to_or")
    verdicts = %w[lightweight_llm high_end_llm deterministic_transformer].map do |kind|
      result, = run_scripted(
        CE.deep_copy(CTX_AND), provider_kind: kind, limits: BASIC_LIMITS,
        script: [->(request) { response_for(request, provider_id: "test-#{kind}", provider_kind: kind, candidate: BAD_CANDIDATE) }]
      )
      assert_equal "rejected", result.fetch("status"), kind
      assert_nil result.fetch("accepted_candidate"), kind
      failure = result.fetch("failures").first
      assert_equal "output_binding_mismatch", failure.fetch("reason"), kind
      assert_equal expected_counterexample, failure.fetch("counterexample"), kind
      assert_equal bad_digest, failure.fetch("candidate_sha256"), kind
      [failure.fetch("reason"), failure.fetch("counterexample")]
    end
    assert_equal 1, verdicts.uniq.length, "route metadata changed the fixed checker verdict"
  end

  def test_c2_lean_kernel_checks_exchange_theorems_and_unchanged_soundness
    skip "lake is not installed" unless system("lake --version", out: File::NULL, err: File::NULL)

    names = %w[
      Rails.CandidateExchange.routeCheck_eq_check
      Rails.CandidateExchange.routeCheck_sound
      Rails.CandidateExchange.firstAccepted_only_from_accepted
      Rails.CandidateExchange.all_rejected_returns_none
      Rails.PolicyCertificate.check_sound
    ]
    source = +"import Rails.CandidateExchange\nimport Rails.PolicyCertificate\n"
    names.each { |name| source << "#check #{name}\n#print axioms #{name}\n" }
    output, status = PC.run_lean_source(source)
    assert status.success?, output
    refute_match(/sorry/i, output)
    names.each do |name|
      assert_includes output, name
      axioms = PC.axiom_closure(output, name)
      refute_nil axioms, "#{name}: #{output}"
      assert_empty axioms - STANDARD_AXIOMS, "#{name}: #{axioms.inspect}"
    end
  end

  def test_c3_recovery_bad_then_good_and_all_fail_with_limits
    lightweight = CE.replay_plan(plan: PLAN, recorded_document: RECORDED,
                                 scenario_id: "recovery_bad_then_good", provider_id: "recorded-lightweight")
    assert_equal "accepted", lightweight.fetch("status")
    assert_equal 2, lightweight.dig("usage", "attempts")
    assert_equal %w[candidate_rejected accepted], lightweight.fetch("attempts").map { |row| row.fetch("outcome") }
    assert_equal "output_binding_mismatch", lightweight.fetch("failures").first.fetch("reason")
    assert_equal EXPECTATIONS.dig("counterexamples", "rejected_and_to_or"),
                 lightweight.fetch("failures").first.fetch("counterexample")
    assert_equal EXPECTATIONS.dig("accepted_candidate_digests", "recovery_bad_then_good"),
                 lightweight.fetch("accepted_candidate_sha256")
    refute_equal PC.digest_json(BAD_CANDIDATE),
                 lightweight.fetch("accepted_candidate_sha256")
    assert_equal PC.digest_json(BAD_CANDIDATE), lightweight.fetch("attempts").first.fetch("candidate_sha256")

    high_end = CE.replay_plan(plan: PLAN, recorded_document: RECORDED,
                              scenario_id: "recovery_bad_then_good", provider_id: "recorded-high-end")
    assert_equal "accepted", high_end.fetch("status")
    assert_equal %w[generator_failure accepted], high_end.fetch("attempts").map { |row| row.fetch("outcome") }
    assert_equal "model_unavailable", high_end.fetch("failures").first.fetch("reason")
    assert_equal "accepted", high_end.fetch("attempts").last.fetch("outcome")

    all_rejected = CE.replay_plan(plan: PLAN, recorded_document: RECORDED,
                                  scenario_id: "all_rejected", provider_id: "recorded-lightweight")
    assert_equal "rejected", all_rejected.fetch("status")
    assert_equal "max_attempts_reached", all_rejected.fetch("reason")
    assert_equal 2, all_rejected.dig("usage", "attempts")
    assert_nil all_rejected.fetch("accepted_candidate")
    assert_nil all_rejected.fetch("accepted_candidate_sha256")
    assert_equal %w[output_binding_mismatch input_binding_mismatch],
                 all_rejected.fetch("failures").map { |row| row.fetch("reason") }

    limit_cases = {
      "attempt_limit_stops_before_recovery" => ["max_attempts_reached", 1, 1, 10],
      "cost_limit_stops_before_recovery" => ["max_cost_units_reached", 1, 7, 10],
      "time_limit_stops_before_recovery" => ["max_elapsed_ms_reached", 1, 1, 120]
    }
    limit_cases.each do |scenario_id, (reason, attempts_count, cost, elapsed)|
      result = CE.replay_plan(plan: PLAN, recorded_document: RECORDED,
                              scenario_id: scenario_id, provider_id: "recorded-lightweight")
      assert_equal "rejected", result.fetch("status"), scenario_id
      assert_equal reason, result.fetch("reason"), scenario_id
      assert_equal attempts_count, result.dig("usage", "attempts"), scenario_id
      assert_equal cost, result.dig("usage", "cost_units"), scenario_id
      assert_equal elapsed, result.dig("usage", "elapsed_ms"), scenario_id
      assert_nil result.fetch("accepted_candidate"), scenario_id
      assert_empty result.fetch("attempts").select { |row| row.fetch("outcome") == "accepted" }, scenario_id
    end
  end

  def test_c4_context_changes_during_retry_are_rejected_for_every_component
    mutations = {
      "input" => ->(context) { context["input"]["expression"] = "a or b" },
      "specification" => ->(context) { context["specification"]["requirement"] = "changed during retry" },
      "assumptions" => ->(context) { context["assumptions"] << "changed during retry" },
      "observations" => ->(context) { context["observations"][0]["description"] = "changed during retry" },
      "checker" => ->(context) { context["checker"]["theorem"] = "Rails.PolicyCertificate.check_sound_changed" }
    }

    mutations.each do |component, mutate|
      context = CE.deep_copy(CTX_AND)
      result, provider = run_scripted(
        context, provider_kind: "lightweight_llm",
        script: [
          ->(request) { response_for(request, provider_id: "test-lightweight_llm", provider_kind: "lightweight_llm", candidate: BAD_CANDIDATE) },
          ->(request) { response_for(request, provider_id: "test-lightweight_llm", provider_kind: "lightweight_llm", candidate: GOOD_AND_CANDIDATE) }
        ],
        on_attempt: ->(event) { mutate.call(context) if event["attempt"] == 1 }
      )
      assert_equal "rejected", result.fetch("status"), component
      assert_equal "context_changed", result.fetch("reason"), component
      assert_includes result.fetch("changed_components"), component, component
      assert_equal 1, provider.requests.length, component
      assert_nil result.fetch("accepted_candidate"), component
      assert_equal ["context_changed"], result.fetch("attempts").map { |row| row.fetch("outcome") }, component
    end

    context = CE.deep_copy(CTX_AND)
    result, = run_scripted(
      context, provider_kind: "lightweight_llm", limits: BASIC_LIMITS,
      script: [->(request) { response_for(request, provider_id: "test-lightweight_llm", provider_kind: "lightweight_llm", candidate: GOOD_AND_CANDIDATE) }],
      on_attempt: ->(event) { context["assumptions"] << "mutated before acceptance" if event["attempt"] == 1 }
    )
    assert_equal "rejected", result.fetch("status")
    assert_equal "context_changed", result.fetch("reason")
    assert_nil result.fetch("accepted_candidate")
    assert_includes result.fetch("changed_components"), "assumptions"
  end

  def test_c4_checker_file_change_request_mutation_and_explicit_rejection
    tampered_checker = CE.deep_copy(CTX_AND)
    tampered_checker["checker"]["files"]["lib/rails_formal/policy_certificate.rb"] = "0" * 64
    result, provider = run_scripted(
      tampered_checker, provider_kind: "lightweight_llm", limits: BASIC_LIMITS,
      script: [->(request) { response_for(request, provider_id: "test-lightweight_llm", provider_kind: "lightweight_llm", candidate: GOOD_AND_CANDIDATE) }]
    )
    assert_equal "rejected", result.fetch("status")
    assert_equal "checker_changed", result.fetch("reason")
    assert_equal 0, provider.requests.length
    assert_nil result.fetch("accepted_candidate")

    result, provider = run_scripted(
      CE.deep_copy(CTX_AND), provider_kind: "lightweight_llm", limits: BASIC_LIMITS,
      script: [lambda do |request|
        request["expression"] = "a or b"
        response_for(request, provider_id: "test-lightweight_llm", provider_kind: "lightweight_llm",
                             candidate: GOOD_AND_CANDIDATE)
      end]
    )
    assert_equal "rejected", result.fetch("status")
    assert_equal "request_mutated", result.fetch("reason")
    assert_equal ["request"], result.fetch("changed_components")
    assert_equal 1, provider.requests.length
    assert_nil result.fetch("accepted_candidate")

    result, = run_scripted(
      CE.deep_copy(CTX_AND), provider_kind: "lightweight_llm", limits: BASIC_LIMITS,
      script: [
        ->(request) { response_for(request, provider_id: "test-lightweight_llm", provider_kind: "lightweight_llm", candidate: BAD_CANDIDATE) }
      ]
    )
    assert_equal "rejected", result.fetch("status")
    assert_nil result.dig("accepted_check")
    assert_equal "output_binding_mismatch", result.fetch("failures").first.fetch("reason")
    assert_equal "fixed_policy_certificate_checker_only", result.dig("guarantees", "acceptance_basis")
    assert_equal false, result.dig("guarantees", "generator_trusted_for_acceptance")
  end

  def test_c4_generator_metrics_record_acceptance_rate_cost_and_time
    positive = CE.replay_plan(plan: PLAN, recorded_document: RECORDED, scenario_id: "same_candidate_positive")
    metrics = positive.fetch("provider_metrics")
    assert_equal %w[deterministic-policy-transformer recorded-high-end recorded-lightweight], metrics.keys.sort
    assert_equal 1.0, metrics.dig("recorded-lightweight", "candidate_acceptance_rate")
    assert_equal 2, metrics.dig("recorded-lightweight", "total_cost_units")
    assert_equal 40, metrics.dig("recorded-lightweight", "total_elapsed_ms")
    assert_equal 1.0, metrics.dig("recorded-high-end", "candidate_acceptance_rate")
    assert_equal 9, metrics.dig("recorded-high-end", "total_cost_units")
    assert_equal 120, metrics.dig("recorded-high-end", "total_elapsed_ms")
    assert_equal 0, metrics.dig("deterministic-policy-transformer", "total_cost_units")
    assert_operator metrics.dig("deterministic-policy-transformer", "total_elapsed_ms"), :>=, 0
    assert_equal 1.0, metrics.dig("deterministic-policy-transformer", "candidate_acceptance_rate")
    assert_equal false, metrics.dig("recorded-lightweight", "real_model_execution")

    recovery = CE.replay_plan(plan: PLAN, recorded_document: RECORDED,
                              scenario_id: "recovery_bad_then_good", provider_id: "recorded-lightweight")
    all_rejected = CE.replay_plan(plan: PLAN, recorded_document: RECORDED,
                                  scenario_id: "all_rejected", provider_id: "recorded-lightweight")
    aggregate = CE.provider_metrics([recovery, all_rejected]).fetch("recorded-lightweight")
    assert_equal 2, aggregate.fetch("sessions")
    assert_equal 1, aggregate.fetch("accepted_sessions")
    assert_equal 1, aggregate.fetch("rejected_sessions")
    assert_equal 4, aggregate.fetch("attempts")
    assert_equal 1, aggregate.fetch("accepted_candidates")
    assert_equal 3, aggregate.fetch("rejected_candidates")
    assert_equal 0, aggregate.fetch("generator_failures")
    assert_in_delta 0.25, aggregate.fetch("candidate_acceptance_rate"), 1e-12
    assert_in_delta 0.5, aggregate.fetch("session_acceptance_rate"), 1e-12
    assert_equal 9, aggregate.fetch("total_cost_units")
    assert_equal 130, aggregate.fetch("total_elapsed_ms")
    assert_in_delta 4.5, aggregate.fetch("average_cost_units_per_session"), 1e-12
    assert_in_delta 65.0, aggregate.fetch("average_elapsed_ms_per_session"), 1e-12
  end

  def test_cli_help_replay_suite_and_error_exit_codes
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, "tools/candidate_exchange.rb", "--help", chdir: ROOT)
    assert status.success?, stderr
    assert_includes stdout, "Usage:"
    assert_includes stdout, "replay"
    assert_includes stdout, "suite"

    stdout, stderr, status = Open3.capture3(
      RbConfig.ruby, "tools/candidate_exchange.rb", "replay",
      "--plan", PLAN_PATH, "--responses", RESPONSES_PATH,
      "--scenario", "same_candidate_positive", "--provider-id", "recorded-lightweight", chdir: ROOT
    )
    assert status.success?, stderr
    assert_equal "accepted", JSON.parse(stdout).fetch("status")

    stdout, _stderr, status = Open3.capture3(
      RbConfig.ruby, "tools/candidate_exchange.rb", "replay",
      "--plan", PLAN_PATH, "--responses", RESPONSES_PATH,
      "--scenario", "all_rejected", "--provider-id", "recorded-lightweight", chdir: ROOT
    )
    assert_equal 1, status.exitstatus
    assert_equal "rejected", JSON.parse(stdout).fetch("status")

    stdout, stderr, status = Open3.capture3(
      RbConfig.ruby, "tools/candidate_exchange.rb", "suite",
      "--plan", PLAN_PATH, "--responses", RESPONSES_PATH,
      "--scenario", "same_candidate_positive", chdir: ROOT
    )
    assert status.success?, stderr
    suite = JSON.parse(stdout)
    assert_equal CE::SUITE_KIND, suite.fetch("kind")
    assert_equal 3, suite.fetch("provider_metrics").length
    assert_equal true, suite.fetch("offline_reproduction")

    _stdout, _stderr, missing = Open3.capture3(
      RbConfig.ruby, "tools/candidate_exchange.rb", "replay",
      "--plan", "missing-plan.json", "--responses", RESPONSES_PATH,
      "--scenario", "same_candidate_positive", "--provider-id", "recorded-lightweight", chdir: ROOT
    )
    assert_equal 2, missing.exitstatus

    _stdout, _stderr, missing_provider = Open3.capture3(
      RbConfig.ruby, "tools/candidate_exchange.rb", "replay",
      "--plan", PLAN_PATH, "--responses", RESPONSES_PATH,
      "--scenario", "same_candidate_positive", chdir: ROOT
    )
    assert_equal 2, missing_provider.exitstatus

    _stdout, _stderr, bad_mode = Open3.capture3(
      RbConfig.ruby, "tools/candidate_exchange.rb", "unknown", chdir: ROOT
    )
    assert_equal 2, bad_mode.exitstatus

    Dir.mktmpdir("axon04-cli-") do |directory|
      output_path = File.join(directory, "session.json")
      _stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "tools/candidate_exchange.rb", "replay",
        "--plan", PLAN_PATH, "--responses", RESPONSES_PATH,
        "--scenario", "recovery_bad_then_good", "--provider-id", "recorded-lightweight",
        "--output", output_path, chdir: ROOT
      )
      assert status.success?, stderr
      assert_equal "accepted", JSON.parse(File.read(output_path, encoding: "utf-8")).fetch("status")
    end
  end

  def test_g1_fixture_independent_expectation_script_passes_without_skips
    stdout, stderr, status = Open3.capture3(
      RbConfig.ruby, "test/fixtures/axon04/neutral_candidate_exchange/independent_expectation_test.rb",
      chdir: ROOT
    )
    assert status.success?, "#{stdout}\n#{stderr}"
    assert_match(/0 failures, 0 errors, 0 skips/, stdout)
  end

  def test_g1_evidence_records_required_fields_criteria_and_pending_review
    assert File.file?(EVIDENCE_PATH), "missing #{EVIDENCE_PATH}"
    evidence = JSON.parse(File.read(EVIDENCE_PATH, encoding: "utf-8"))
    required = %w[
      issue_id criterion_id task_id feature_id language profile commit commands
      tool_versions input_artifact_hashes output_artifact_hashes proof_name_and_type
      axioms assumptions TCB test_counts native_observations counterexamples status reason
    ]
    (required - evidence.keys).each { |field| flunk "missing required evidence field #{field}" }
    assert_equal 205, evidence.fetch("issue_id")
    assert_equal CE::TASK_ID, evidence.fetch("task_id")
    assert_equal CE::FEATURE_ID, evidence.fetch("feature_id")
    assert_equal "rails_formal_axon_04_g1_evidence", evidence.fetch("kind")
    assert_match(/\A[0-9a-f]{40}\z/, evidence.fetch("commit"))
    refute_empty evidence.fetch("commands")
    refute_empty evidence.fetch("assumptions")
    refute_empty evidence.fetch("TCB")
    refute_empty evidence.fetch("counterexamples")
    evidence.fetch("input_artifact_hashes").each_value { |digest| assert_match HASH_PATTERN, digest }
    evidence.fetch("output_artifact_hashes").each_value { |digest| assert_match HASH_PATTERN, digest }
    CE::CRITERIA.each do |criterion|
      detail = evidence.dig("criteria_detail", criterion)
      refute_nil detail, "evidence missing #{criterion}"
      refute_equal "unknown", detail.fetch("status"), criterion
      refute_equal "not_run", detail.fetch("status"), criterion
    end
    %w[AXON-04.C1 AXON-04.C2 AXON-04.C3 AXON-04.C4].each do |criterion|
      assert_equal true, evidence.dig("criteria_detail", criterion, "passed"), criterion
    end
    g1 = evidence.dig("criteria_detail", "AXON-04.G1")
    assert_equal "recorded_pending_clean_checkout_commit_and_independent_review", g1.fetch("status")
    assert_equal false, g1.fetch("passed")
    assert_equal "not_run", g1.dig("independent_review", "status")
    assert_equal true, g1.dig("independent_review", "required")
  end
end
