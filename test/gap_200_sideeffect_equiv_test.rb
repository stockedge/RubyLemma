# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gap_200_sideeffect_equiv"

# Issue #200 / GAP.200.1 + GAP.200.2: extended semantic-preservation
# observation traces covering side effects, DB writes/rollback, exception
# type/message, event order/payload, external calls, transaction boundaries,
# and optimistic-lock/idempotency concurrency.
class Gap200SideeffectEquivTest < Minitest::Test
  G = RailsFormal::Gap200SideeffectEquiv
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = File.join(ROOT, "test", "fixtures", "extraction_candidates", "neutral_rails_app")
  CLI = File.join(ROOT, "tools", "gap_200_sideeffect_equiv.rb")
  EVIDENCE = File.join(ROOT, "rails_formal", "evidence", "gap_200_evidence.json")

  def setup
    @temp_dirs = []
  end

  def teardown
    @temp_dirs.reverse_each { |dir| FileUtils.rm_rf(dir) if File.exist?(dir) }
  end

  def temp_dir(prefix)
    dir = Dir.mktmpdir(prefix)
    @temp_dirs << dir
    dir
  end

  def deep_copy(value)
    JSON.parse(JSON.generate(value))
  end

  def run_cli(*args)
    Open3.capture3(RbConfig.ruby, CLI, *args, chdir: ROOT)
  end

  def test_gap_200_1_observation_contract_fixes_channels_domain_aliases_and_tolerances
    contract = G.default_contract
    G::REQUIRED_OBSERVATION_CHANNELS.each do |channel|
      assert_includes contract.fetch("required_channels"), channel
    end
    %w[return_value side_effects db_updates exceptions events concurrency external_io transaction_boundary].each do |channel|
      assert_includes contract.fetch("required_channels"), channel
    end
    refute_empty contract.fetch("input_domain")
    assert_includes contract.dig("input_domain", "actor_role"), "manager"
    assert_includes contract.dig("input_domain", "amount"), 250
    assert_equal "actor_role", contract.dig("aliases", "actor.role")
    assert_equal "approved_by_id", contract.dig("aliases", "request.approved_by_id")
    refute_empty contract.fetch("preconditions")
    assert_includes contract.dig("db_diff", "compare"), "rollback"
    assert_equal false, contract.dig("db_diff", "allow_partial_updates")
    assert_equal true, contract.dig("events", "ordered")
    assert_equal false, contract.dig("concurrency", "double_execution_allowed")
    assert_includes contract.dig("concurrency", "allowed_results"), "conflict"
    refute_empty contract.fetch("unobserved")

    sql_tolerance = contract.dig("tolerances", "sql_count")
    assert_equal 0, sql_tolerance.fetch("allowed_delta")
    assert_equal false, sql_tolerance.fetch("approved")
    refute_empty sql_tolerance.fetch("basis")
    perf_tolerance = contract.dig("tolerances", "performance")
    assert_equal false, perf_tolerance.fetch("approved")
    refute_empty perf_tolerance.fetch("basis")
  end

  def test_gap_200_2_positive_before_after_extended_traces_are_equivalent
    contract = G.default_contract
    G::SCENARIO_IDS.each do |scenario_id|
      before_trace = G.observe_scenario(scenario_id, variant: "before")
      after_trace = G.observe_scenario(scenario_id, variant: "after")
      assert_equal G::REQUIRED_OBSERVATION_CHANNELS.sort,
                   before_trace.fetch("channels_observed").sort, scenario_id
      assert_equal G::REQUIRED_OBSERVATION_CHANNELS.sort,
                   after_trace.fetch("channels_observed").sort, scenario_id
      comparison = G.compare_observations(before_trace, after_trace, contract, scenario_id: scenario_id)
      assert_equal "equivalent", comparison.fetch("status"), "#{scenario_id}: #{comparison.inspect}"
      assert_equal true, comparison.fetch("equivalent"), scenario_id
      assert_equal true, comparison.fetch("promoted_to_semantic_preservation"), scenario_id
      assert_empty comparison.fetch("mismatches"), scenario_id
    end

    approve = G.observe_scenario("approve_allowed", variant: "after")
    assert_equal 200, approve.dig("return_value", "status")
    assert_equal %w[approval_audited approval_notified],
                 approve.fetch("events").map { |entry| entry.fetch("name") }
    assert_equal 1, approve.dig("db", "writes").length
    assert_equal "approved", approve.dig("db", "final_state", "leave_requests", "1", "status")
    assert_equal false, approve.dig("concurrency", "double_execution")

    failure = G.observe_scenario("approve_failure_rollback", variant: "after")
    assert_equal "RailsFormal::Gap200SideeffectEquiv::ApprovalPersistenceError",
                 failure.dig("exceptions", 0, "class")
    assert_equal "approval persistence failed", failure.dig("exceptions", 0, "message")
    assert_equal true, failure.dig("db", "rollback")
    assert_equal failure.dig("db", "initial_state"), failure.dig("db", "final_state")
    assert_empty failure.dig("db", "partial_updates")

    rejected_create = G.observe_scenario("create_amount_limit_rejected", variant: "after")
    assert_equal 400, rejected_create.dig("return_value", "status")
    assert_empty rejected_create.fetch("external_calls")
    assert_empty rejected_create.fetch("events")
  end

  def test_gap_200_2_negative_mutations_with_equal_return_are_rejected_as_non_equivalent
    contract = G.default_contract
    equal_return_mutations = %w[
      db_update_omitted partial_update_on_exception event_missing
      event_order_reversed concurrent_double_execution
    ]
    G::MUTATIONS.each do |mutation_id, spec|
      scenario_id = spec.fetch("scenario")
      before_trace = G.observe_scenario(scenario_id, variant: "before")
      mutated_trace = G.observe_scenario(scenario_id, variant: "after", mutation: mutation_id)
      if equal_return_mutations.include?(mutation_id)
        expected_ret = before_trace.fetch("return_value")
        actual_ret = mutated_trace.fetch("return_value")
        if expected_ret.nil?
          assert_nil actual_ret, "#{mutation_id} should keep the same nil return value as the positive witness"
        else
          assert_equal expected_ret, actual_ret,
                       "#{mutation_id} should keep the same return value as the positive witness"
        end
      end

      comparison = G.compare_observations(before_trace, mutated_trace, contract, scenario_id: scenario_id)
      assert_equal "non_equivalent", comparison.fetch("status"), "#{mutation_id}: #{comparison.inspect}"
      assert_equal false, comparison.fetch("equivalent"), mutation_id
      assert_equal false, comparison.fetch("promoted_to_semantic_preservation"), mutation_id
      refute_empty comparison.fetch("mismatches"), mutation_id
      matched = comparison.fetch("mismatches").any? do |row|
        row["channel"].to_s == spec.fetch("expected_channel") ||
          row["kind"].to_s.include?(spec.fetch("expected_token"))
      end
      assert matched, "#{mutation_id}: #{comparison.fetch('mismatches').inspect}"
    end

    # Specific channel evidence for each required negative class.
    db_omitted = G.observe_scenario("approve_allowed", variant: "after", mutation: "db_update_omitted")
    assert_empty db_omitted.dig("db", "writes")
    assert_equal 2, db_omitted.fetch("events").length

    missing_event = G.observe_scenario("approve_allowed", variant: "after", mutation: "event_missing")
    assert_equal ["approval_audited"], missing_event.fetch("events").map { |entry| entry["name"] }

    reversed = G.observe_scenario("approve_allowed", variant: "after", mutation: "event_order_reversed")
    assert_equal %w[approval_notified approval_audited], reversed.fetch("events").map { |entry| entry["name"] }

    swallowed = G.observe_scenario("approve_failure_rollback", variant: "after", mutation: "exception_swallowed")
    assert_empty swallowed.fetch("exceptions")
    assert_equal 200, swallowed.dig("return_value", "status")

    partial = G.observe_scenario("approve_failure_rollback", variant: "after", mutation: "partial_update_on_exception")
    assert_equal "approved", partial.dig("db", "final_state", "leave_requests", "1", "status")
    refute_empty partial.dig("db", "partial_updates")

    doubled = G.observe_scenario("concurrent_approve_idempotent", variant: "after", mutation: "concurrent_double_execution")
    assert_equal true, doubled.dig("concurrency", "double_execution")
    assert_operator doubled.dig("concurrency", "executions"), :>, 1
    assert_equal 4, doubled.fetch("events").length
  end

  def test_gap_200_2_unobserved_channels_and_external_io_remain_unverified_or_out_of_scope
    honesty = G.honesty_cases
    by_id = honesty.to_h { |row| [row.fetch("id"), row] }
    assert_equal "unverified", by_id.dig("unobserved_events_channel", "observed_status")
    assert_equal "unverified", by_id.dig("unverified_external_io", "observed_status")
    assert_equal "out_of_scope", by_id.dig("out_of_scope_external_io", "observed_status")
    assert_equal "non_equivalent", by_id.dig("both_sides_failed_undeclared", "observed_status")
    honesty.each do |row|
      assert_equal true, row.fetch("fail_closed"), "#{row['id']}: #{row.inspect}"
      assert_equal false, row.fetch("promoted_to_semantic_preservation"), row.fetch("id")
    end

    # Direct comparison also refuses promotion for missing channel data.
    before_trace = G.observe_scenario("approve_allowed", variant: "before")
    after_trace = G.observe_scenario("approve_allowed", variant: "after")
    unobserved = deep_copy(after_trace)
    unobserved["channels_observed"] = G::REQUIRED_OBSERVATION_CHANNELS - ["events"]
    unobserved["unobserved_channels"] = ["events"]
    comparison = G.compare_observations(before_trace, unobserved, G.default_contract, scenario_id: "approve_allowed")
    assert_equal "unverified", comparison.fetch("status"), comparison.inspect
    assert_equal false, comparison.fetch("equivalent")
    assert_equal false, comparison.fetch("promoted_to_semantic_preservation")
    assert_includes comparison.fetch("unobserved_channels"), "events"

    unverified_io = deep_copy(after_trace)
    unverified_io["external_io"] = { "status" => "unverified" }
    io_comparison = G.compare_observations(before_trace, unverified_io, G.default_contract, scenario_id: "approve_allowed")
    assert_equal "unverified", io_comparison.fetch("status"), io_comparison.inspect
    assert_equal false, io_comparison.fetch("promoted_to_semantic_preservation")

    out_scope_io = deep_copy(after_trace)
    out_scope_io["external_io"] = { "status" => "out_of_scope" }
    oos_comparison = G.compare_observations(before_trace, out_scope_io, G.default_contract, scenario_id: "approve_allowed")
    assert_equal "out_of_scope", oos_comparison.fetch("status"), oos_comparison.inspect
    assert_equal false, oos_comparison.fetch("promoted_to_semantic_preservation")
  end

  def test_verify_document_cli_compare_observe_and_validate
    workspace = temp_dir("gap200-verify-workspace-")
    output_dir = temp_dir("gap200-verify-output-")
    output_path = File.join(output_dir, "gap200.json")
    stdout, stderr, status = run_cli(
      "verify", "--root", FIXTURE, "--workspace", workspace,
      "--output", output_path, "--timeout", "60", "--seed", "200"
    )
    assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
    assert_empty stderr
    summary = JSON.parse(stdout)
    assert_equal "semantic_preservation_verified", summary.fetch("status")
    assert_equal "gap200.json", summary.fetch("output")
    assert_equal Digest::SHA256.file(output_path).hexdigest, summary.fetch("output_sha256")
    assert_equal true, summary.fetch("semantic_preservation_promoted")

    document = JSON.parse(File.binread(output_path))
    assert_same document, G.validate_evidence!(document)
    assert_equal 200, document.fetch("issue_id")
    assert_equal G::WORK_IDS.sort, document.fetch("work_ids").sort
    assert_equal "semantic_preservation_verified", document.fetch("status")
    assert_equal true, document.fetch("semantic_preservation_promoted")
    assert_equal G::SCENARIO_IDS.length, document.dig("test_counts", "scenarios")
    assert_equal 0, document.dig("test_counts", "scenario_mismatches")
    assert_equal G::MUTATIONS.length, document.dig("test_counts", "negative_mutations")
    assert_equal G::MUTATIONS.length, document.dig("test_counts", "negative_mutations_rejected")
    assert_equal document.dig("test_counts", "honesty_cases"),
                 document.dig("test_counts", "honesty_cases_fail_closed")
    assert_equal false, document.dig("governance", "source_modified")
    assert_equal false, document.dig("governance", "llm_used")
    assert_equal false, document.dig("governance", "issue_closed")
    assert_equal true, document.dig("governance", "semantic_preservation_promoted")
    assert_equal false, document.dig("governance", "unobserved_channels_promoted")
    assert_equal false, document.dig("governance", "external_io_unverified_promoted")

    command = document.fetch("commands").fetch(0)
    assert_equal "executed", command.fetch("status")
    assert_equal 0, command.fetch("exit_code")
    assert_includes command.fetch("argv_template"), "tools/gap_200_sideeffect_equiv.rb"
    assert_equal 19, command.fetch("checks").length
    assert_equal command.fetch("checks").map { |row| row.fetch("id") }.sort, command.fetch("covered_check_ids").sort
    assert command.fetch("checks").all? { |row| row.fetch("exit_code") == 0 }
    assert(command.fetch("checks").all? do |row|
      row.fetch("kind") == "fail_closed_scope_check" || row.fetch("initial_db_sha256").match?(/\A[0-9a-f]{64}\z/)
    end)

    omitted_check = JSON.parse(JSON.generate(document))
    omitted_check.fetch("commands").first.fetch("checks").pop
    omitted_check.fetch("commands").first.fetch("covered_check_ids").pop
    assert_raises(ArgumentError) { G.validate_evidence!(omitted_check) }

    changed_result = JSON.parse(JSON.generate(document))
    changed_result.fetch("commands").first.fetch("checks").first["observed_status"] = "unverified"
    assert_raises(ArgumentError) { G.validate_evidence!(changed_result) }

    changed_observation = JSON.parse(JSON.generate(document))
    changed_observation.fetch("scenarios").first.fetch("actual_observation").fetch("return_value")["status"] = 500
    assert_raises(ArgumentError) { G.validate_evidence!(changed_observation) }

    serialized = JSON.generate(document)
    refute_includes serialized, File.expand_path(FIXTURE)
    refute_includes serialized, workspace
    refute_match(/[A-Za-z]:[\\\/]/, serialized)

    validated_out, validated_err, validated_status = run_cli("validate", "--input", output_path)
    assert_equal 0, validated_status.exitstatus, validated_err
    assert_equal "valid", JSON.parse(validated_out).fetch("status")

    # CLI compare: positive equivalent exit 0, negative mutation exit 1.
    before_path = File.join(output_dir, "before.json")
    after_path = File.join(output_dir, "after.json")
    mutated_path = File.join(output_dir, "mutated.json")
    before_trace = G.observe_scenario("approve_allowed", variant: "before")
    after_trace = G.observe_scenario("approve_allowed", variant: "after")
    mutated_trace = G.observe_scenario("approve_allowed", variant: "after", mutation: "event_missing")
    File.write(before_path, JSON.pretty_generate(before_trace) + "\n")
    File.write(after_path, JSON.pretty_generate(after_trace) + "\n")
    File.write(mutated_path, JSON.pretty_generate(mutated_trace) + "\n")

    cmp_out, cmp_err, cmp_status = run_cli(
      "compare", "--before", before_path, "--after", after_path, "--scenario", "approve_allowed"
    )
    assert_equal 0, cmp_status.exitstatus, cmp_err
    assert_equal "equivalent", JSON.parse(cmp_out).fetch("status")

    neg_out, _neg_err, neg_status = run_cli(
      "compare", "--before", before_path, "--after", mutated_path, "--scenario", "approve_allowed"
    )
    assert_equal 1, neg_status.exitstatus, neg_out
    neg_doc = JSON.parse(neg_out)
    assert_equal "non_equivalent", neg_doc.fetch("status")
    assert_equal false, neg_doc.fetch("equivalent")

    obs_out, obs_err, obs_status = run_cli("observe", "--scenario", "approve_allowed", "--variant", "after")
    assert_equal 0, obs_status.exitstatus, obs_err
    assert_equal "approve_allowed", JSON.parse(obs_out).fetch("scenario_id")
  end

  def test_cli_help_forbidden_options_and_invalid_inputs
    stdout, stderr, status = run_cli("--help")
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "Issue #200 / GAP.200.1 + GAP.200.2"
    assert_includes stdout, "non_equivalent"
    assert_includes stdout, "unverified"
    assert_includes stdout, "out_of_scope"
    assert_includes stdout, "rollback"
    assert_empty stderr

    _out, err, invalid_status = run_cli("unknown-command")
    assert_equal 2, invalid_status.exitstatus
    assert_includes err, "unknown command"

    %w[--apply --write-source --modify --llm --openai --gemini --production --deploy --close-issue].each do |flag|
      _out, flag_err, flag_status = run_cli("verify", "--root", FIXTURE, flag)
      assert_equal 3, flag_status.exitstatus, "#{flag}: #{flag_err}"
      assert_includes flag_err, "forbidden"
    end

    _out, provider_err, provider_status = run_cli("verify", "--root", FIXTURE, "--provider", "openai")
    assert_equal 3, provider_status.exitstatus, provider_err
    assert_includes provider_err, "forbidden"

    _out, timeout_err, timeout_status = run_cli("verify", "--root", FIXTURE, "--timeout", "0")
    assert_equal 2, timeout_status.exitstatus, timeout_err
    assert_includes timeout_err, "timeout must be a positive integer"

    inside = File.join(FIXTURE, "formal", "forbidden-gap200-workspace")
    _out, workspace_err, workspace_status = run_cli("verify", "--root", FIXTURE, "--workspace", inside)
    assert_equal 2, workspace_status.exitstatus, workspace_err
    assert_includes workspace_err, "workspace must be outside the scanned checkout"
    refute File.exist?(inside)

    _out, missing_err, missing_status = run_cli("compare", "--before", File.join(ROOT, "does-not-exist.json"))
    assert_equal 2, missing_status.exitstatus, missing_err
    assert_includes missing_err, "--after FILE is required"

    _out, validate_err, validate_status = run_cli("validate", "--input", File.join(ROOT, "does-not-exist.json"))
    assert_equal 1, validate_status.exitstatus, validate_err
    assert_includes validate_err, "gap_200_sideeffect_equiv"
  end

  def test_evidence_json_record_is_honest_and_dual_compatible_with_execution_status
    evidence = JSON.parse(File.read(EVIDENCE, encoding: "utf-8"))
    assert_equal 200, evidence.fetch("issue_id")
    assert_equal %w[GAP.200.1 GAP.200.2], evidence.fetch("work_ids")
    %w[GAP.200.1 GAP.200.2].each do |work_id|
      entry = evidence.dig("criteria", work_id)
      refute_nil entry, "missing criterion #{work_id}"
      assert_equal work_id, entry.fetch("work_id")
      refute_empty entry.fetch("implemented")
    end
    assert_includes %w[not_run implemented_not_run verified_locally_pending_clean_checkout_and_independent_review semantic_preservation_verified], evidence.fetch("status")
    expected_promoted = evidence.fetch("status") == "semantic_preservation_verified"
    assert_equal expected_promoted, evidence.dig("governance", "semantic_preservation_promoted")
    assert_equal 1, evidence.fetch("commands").length
    assert_equal 19, evidence.fetch("commands").first.fetch("checks").length

    Array(evidence.fetch("commands")).each do |command|
      if command["status"] == "not_run"
        assert_nil command["exit_code"], command.inspect
      else
        assert_equal 0, command["exit_code"], command.inspect
      end
    end

    # The record validates with the same schema/consistency checker.
    assert_same evidence, G.validate_evidence!(evidence)
  end
end
