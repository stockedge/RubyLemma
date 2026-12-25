# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gap_10_bidir_bounds"

# Issue #10 / GAP.10: bidirectional compiler whole-path guarantee bounds,
# type-erasure boundary rejection, fail-closed resource limits, exception
# boundary classification, and round-trip non-equivalence/negative tests.
class Gap10BidirBoundsTest < Minitest::Test
  G = RailsFormal::Gap10BidirBounds
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "tools", "gap_10_bidir_bounds.rb")
  EVIDENCE = File.join(ROOT, "rails_formal", "evidence", "gap_10_evidence.json")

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

  def run_cli(*args)
    Open3.capture3(RbConfig.ruby, CLI, *args, chdir: ROOT)
  end

  def test_guarantee_matrix_covers_all_paths_and_uses_honest_statuses
    matrix = G.guarantee_matrix
    assert_equal 1, matrix.fetch("schema_version")
    assert_equal 10, matrix.fetch("issue_id")
    assert_equal %w[proven tested_only unsupported out_of_scope], matrix.fetch("status_vocabulary")
    assert_equal %w[ruby_to_lean lean_to_ruby round_trip].sort, matrix.fetch("paths").keys.sort

    all_statuses = matrix.fetch("paths").values.flat_map do |path_entry|
      path_entry.fetch("edges").map { |edge| edge.fetch("status") }
    end
    all_statuses.each { |status| assert_includes G::STATUSES, status }
    refute_empty all_statuses
    assert_includes all_statuses, "tested_only"
    assert_includes all_statuses, "unsupported"
    assert_includes all_statuses, "out_of_scope"
    refute_includes all_statuses, "proven"
    assert_empty matrix.fetch("proven_entries")
    assert_equal "not_run", matrix.fetch("proof_status")

    round_trip_edges = matrix.dig("paths", "round_trip", "edges").map { |edge| edge.fetch("edge") }
    assert_includes round_trip_edges, "ruby_lean_ruby_observational_equivalence"
    assert_includes round_trip_edges, "lean_ruby_lean_observational_equivalence"
    assert_includes round_trip_edges, "erased_constraint_boundary_preservation"
    assert_includes round_trip_edges, "resource_boundary_fail_closed"
    assert_includes round_trip_edges, "exception_boundary_equivalence"
    assert_includes round_trip_edges, "macro_dynamic_ruby"

    ruby_to_lean = matrix.dig("paths", "ruby_to_lean", "edges")
    lean_kernel = ruby_to_lean.find { |edge| edge["edge"] == "lean_kernel_typecheck" }
    assert_equal "out_of_scope", lean_kernel.fetch("status")
    lean_to_ruby = matrix.dig("paths", "lean_to_ruby", "edges")
    lcnf = lean_to_ruby.find { |edge| edge["edge"] == "lcnf_refines_core" }
    assert_equal "out_of_scope", lcnf.fetch("status")
  end

  def test_erasure_boundaries_reject_unknown_and_invalid_values
    contracts = G.erasure_contracts
    %w[prop_predicate nat_nonnegative fin_bound subtype_positive].each do |constraint_id|
      assert contracts.key?(constraint_id), constraint_id
      refute_empty contracts.fetch(constraint_id).fetch("wrapper")
      refute_empty contracts.fetch(constraint_id).fetch("erased")
      refute_empty contracts.fetch(constraint_id).fetch("approved_contract")
    end

    nat_negative = G.check_erasure("nat_nonnegative", -1)
    assert_equal false, nat_negative.fetch("accepted")
    assert_equal "erasure_boundary_violation", nat_negative.fetch("reason")
    assert_equal "nat_negative", nat_negative.fetch("detail")
    assert_equal true, G.check_erasure("nat_nonnegative", 0).fetch("accepted")
    assert_equal "erasure_type_violation", G.check_erasure("nat_nonnegative", "1").fetch("reason")

    fin_upper = G.check_erasure("fin_bound", 5, { "bound" => 5 })
    assert_equal false, fin_upper.fetch("accepted")
    assert_equal "erasure_boundary_violation", fin_upper.fetch("reason")
    assert_equal "fin_upper_bound_exceeded", fin_upper.fetch("detail")
    assert_equal true, G.check_erasure("fin_bound", 4, { "bound" => 5 }).fetch("accepted")
    assert_equal "fin_negative", G.check_erasure("fin_bound", -1, { "bound" => 5 }).fetch("detail")
    assert_equal "erasure_bound_missing_or_invalid", G.check_erasure("fin_bound", 1, {}).fetch("reason")

    subtype_zero = G.check_erasure("subtype_positive", 0)
    assert_equal false, subtype_zero.fetch("accepted")
    assert_equal "erasure_boundary_violation", subtype_zero.fetch("reason")
    assert_equal true, G.check_erasure("subtype_positive", 1).fetch("accepted")

    prop_missing = G.check_erasure("prop_predicate", true)
    assert_equal false, prop_missing.fetch("accepted")
    assert_equal "erased_constraint_requires_approved_contract", prop_missing.fetch("reason")
    prop_approved = G.check_erasure(
      "prop_predicate",
      true,
      { "contract_approved" => true, "predicate_verified" => true }
    )
    assert_equal true, prop_approved.fetch("accepted")

    unknown = G.check_erasure("unregistered_constraint", 1)
    assert_equal false, unknown.fetch("accepted")
    assert_equal "unregistered_erasure_constraint", unknown.fetch("reason")
  end

  def test_erased_constraint_removal_and_invalid_injection_are_detected
    valid_obs = G.observe_program(G::NEUTRAL_FIXTURE, { "x" => 2, "flag" => true })
    assert_equal "ok", valid_obs.fetch("status")
    assert_equal 3, valid_obs.fetch("value")

    boundary_obs = G.observe_program(G::NEUTRAL_FIXTURE, { "x" => -1, "flag" => true })
    assert_equal "erasure_boundary_rejected", boundary_obs.fetch("status")
    assert_equal "erasure_boundary_violation", boundary_obs.fetch("error_kind")
    assert_nil boundary_obs.fetch("value")

    dropped_program = G.mutated_program(G::NEUTRAL_FIXTURE, "constraint_dropped")
    assert_empty dropped_program.fetch("constraints")
    dropped_obs = G.observe_program(dropped_program, { "x" => -1, "flag" => true })
    assert_equal "ok", dropped_obs.fetch("status")
    assert_equal 0, dropped_obs.fetch("value")
    comparison = G.compare_observations(boundary_obs, dropped_obs)
    assert_equal "non_equivalent", comparison.fetch("status")
    assert_equal false, comparison.fetch("equivalent")

    wrong_type_obs = G.observe_program(G::NEUTRAL_FIXTURE, { "x" => "2", "flag" => true })
    assert_equal "erasure_boundary_rejected", wrong_type_obs.fetch("status")
    assert_equal "erasure_type_violation", wrong_type_obs.fetch("error_kind")
  end

  def test_resource_limits_fail_closed_and_timeout_is_never_success
    probes = G.resource_probes
    ids = probes.map { |probe| probe.fetch("id") }.sort
    assert_equal %w[memory_limit recursion_depth size_limit step_limit timeout], ids
    probes.each do |probe|
      result = probe.fetch("result")
      assert_equal "resource_exceeded", result.fetch("status"), probe.inspect
      assert_equal probe.fetch("expected_kind"), result.fetch("error_kind"), probe.inspect
      assert_nil result.fetch("value"), probe.inspect
    end

    timeout_obs = probes.find { |probe| probe["id"] == "timeout" }.fetch("result")
    same_timeout = G.compare_observations(timeout_obs, timeout_obs)
    assert_equal true, same_timeout.fetch("equivalent")
    assert_equal false, same_timeout.fetch("success")
    assert_equal false, same_timeout.fetch("promoted_to_success")
    assert_equal "equivalent_non_success_observation", same_timeout.fetch("status")
    refute_equal "ok", timeout_obs.fetch("status")

    ok_obs = G.evaluate_bounded(G.lit_expr(1))
    assert_equal "ok", ok_obs.fetch("status")
    timeout_vs_ok = G.compare_observations(timeout_obs, ok_obs)
    assert_equal false, timeout_vs_ok.fetch("equivalent")
    assert_equal "non_equivalent", timeout_vs_ok.fetch("status")
    assert_equal false, timeout_vs_ok.fetch("success")

    step_limited = G.evaluate_bounded(
      G.deep_sum(5),
      limits: { "max_steps" => 2, "max_size_bytes" => 100_000, "max_memory_bytes" => 100_000 }
    )
    assert_equal "resource_exceeded", step_limited.fetch("status")
    assert_equal "step_limit_exceeded", step_limited.fetch("error_kind")
  end

  def test_exception_classification_and_boundary_non_equivalence
    probes = G.exception_probes
    by_id = probes.each_with_object({}) { |probe, acc| acc[probe.fetch("id")] = probe.fetch("result") }
    assert_equal "exception", by_id.dig("zero_division", "status")
    assert_equal "zero_division", by_id.dig("zero_division", "error_kind")
    assert_equal "exception", by_id.dig("overflow", "status")
    assert_equal "overflow", by_id.dig("overflow", "error_kind")
    assert_equal "type_error", by_id.dig("type_error", "status")
    assert_equal "type_error", by_id.dig("type_error", "error_kind")
    assert_equal "unsupported", by_id.dig("unsupported_syntax", "status")
    assert_equal "unsupported_syntax", by_id.dig("unsupported_syntax", "error_kind")
    assert_equal "input_out_of_domain", by_id.dig("input_out_of_domain", "status")
    assert_equal "unbound_variable", by_id.dig("input_out_of_domain", "error_kind")

    distinct_statuses = [
      by_id.dig("zero_division", "status"),
      by_id.dig("type_error", "status"),
      by_id.dig("unsupported_syntax", "status"),
      by_id.dig("input_out_of_domain", "status"),
      "resource_exceeded"
    ].uniq.sort
    assert_equal %w[exception input_out_of_domain resource_exceeded type_error unsupported].sort, distinct_statuses

    zero_vs_overflow = G.compare_observations(by_id.fetch("zero_division"), by_id.fetch("overflow"))
    assert_equal false, zero_vs_overflow.fetch("equivalent")
    assert_equal "non_equivalent", zero_vs_overflow.fetch("status")

    type_vs_zero = G.compare_observations(by_id.fetch("type_error"), by_id.fetch("zero_division"))
    assert_equal false, type_vs_zero.fetch("equivalent")

    overflow_msg = G.evaluate_bounded(
      G.bin_expr("+", G.lit_expr(127), G.lit_expr(1)),
      limits: { "fixed_width_bits" => 8 }
    )
    assert_equal "overflow", overflow_msg.fetch("error_kind")
    in_range = G.evaluate_bounded(
      G.bin_expr("+", G.lit_expr(1), G.lit_expr(2)),
      limits: { "fixed_width_bits" => 8 }
    )
    assert_equal "ok", in_range.fetch("status")
    assert_equal 3, in_range.fetch("value")
  end

  def test_round_trip_suite_tested_only_on_neutral_fixtures_and_not_claimed_proven
    arithmetic = G.round_trip_suite(G::NEUTRAL_FIXTURE, inputs: G.pbt_inputs(10), seed: 10)
    assert_equal "tested_only", arithmetic.fetch("status")
    assert_equal 10, arithmetic.fetch("seed")
    assert_equal false, arithmetic.fetch("proven")
    assert_equal "not_run", arithmetic.fetch("proof_check")
    refute_empty arithmetic.fetch("inputs")
    assert_equal %w[lean_to_ruby_to_lean ruby_to_lean_to_ruby].sort,
                 arithmetic.fetch("directions").keys.sort

    arithmetic.fetch("directions").each do |label, row|
      assert_equal "tested_only", row.fetch("status"), label
      assert_equal false, row.fetch("proven"), label
      assert_equal true, row.fetch("all_equivalent"), label
      assert_operator row.fetch("success_observation_count"), :>, 0, label
      row.fetch("rows").each do |input_row|
        assert_equal true, input_row.dig("comparison", "equivalent"), label
        refute_empty input_row.fetch("start_observation").keys
        refute_empty input_row.fetch("round_trip_observation").keys
      end
      binding = row.fetch("proof_binding")
      assert_equal "not_run", binding.fetch("proof_check"), label
      assert_equal false, binding.fetch("proven"), label
      %w[start_ast_digest intermediate_ast_digest end_ast_digest generated_source_digest].each do |key|
        assert_match(/\A[0-9a-f]{64}\z/, binding.fetch(key), "#{label}:#{key}")
      end
      verification = row.fetch("proof_binding_verification")
      assert_equal false, verification.fetch("accepted"), label
      assert_equal "proof_check_not_passed", verification.fetch("reason"), label
    end

    list_option = G.round_trip_suite(
      G::LIST_OPTION_FIXTURE,
      inputs: [{ "x" => 0, "flag" => true }, { "x" => 2, "flag" => false }],
      seed: 10
    )
    assert_equal "tested_only", list_option.fetch("status")
    assert_equal false, list_option.fetch("proven")
    row = list_option.dig("directions", "ruby_to_lean_to_ruby")
    assert_equal "tested_only", row.fetch("status")
    assert_equal [1, 0], row.fetch("rows")[0].dig("start_observation", "value")
    assert_equal [0, 4], row.fetch("rows")[1].dig("start_observation", "value")
    assert_equal row.fetch("rows")[0].dig("start_observation", "value"),
                 row.fetch("rows")[0].dig("round_trip_observation", "value")
  end

  def test_mutations_and_proof_binding_negatives_are_rejected
    original_obs = G.observe_program(G::NEUTRAL_FIXTURE, { "x" => 1, "flag" => true })
    assert_equal 2, original_obs.fetch("value")

    right_changed = G.mutated_program(G::NEUTRAL_FIXTURE, "right_literal_changed")
    right_obs = G.observe_program(right_changed, { "x" => 1, "flag" => true })
    assert_equal 3, right_obs.fetch("value")
    assert_equal false, G.compare_observations(original_obs, right_obs).fetch("equivalent")

    op_changed = G.mutated_program(G::NEUTRAL_FIXTURE, "operator_changed")
    op_obs = G.observe_program(op_changed, { "x" => 1, "flag" => true })
    assert_equal 0, op_obs.fetch("value")
    assert_equal "non_equivalent", G.compare_observations(original_obs, op_obs).fetch("status")

    arg_program = G.deep_copy(G::NEUTRAL_FIXTURE)
    arg_program["body"] = G.bin_expr("-", G.var_expr("x"), G.lit_expr(1))
    arg_original = G.observe_program(arg_program, { "x" => 3, "flag" => true })
    assert_equal 2, arg_original.fetch("value")
    arg_changed = G.mutated_program(arg_program, "argument_swapped")
    arg_obs = G.observe_program(arg_changed, { "x" => 3, "flag" => true })
    assert_equal(-2, arg_obs.fetch("value"))
    assert_equal "non_equivalent", G.compare_observations(arg_original, arg_obs).fetch("status")

    collision = G.compile_program(G::NEUTRAL_FIXTURE, direction: "ruby_to_lean", mutations: ["name_collision"])
    assert_equal "rejected", collision.fetch("status")
    assert_equal "name_collision", collision.fetch("reason")

    unsupported = G.compile_program(G::NEUTRAL_FIXTURE, direction: "lean_to_ruby", mutations: ["unsupported_syntax"])
    assert_equal "unsupported", unsupported.fetch("status")
    assert_equal "unsupported_syntax", unsupported.fetch("reason")

    worker_ok = G.validate_worker_call(%w[Int String], [1, "ok"])
    assert_equal true, worker_ok.fetch("accepted")
    worker_swap = G.validate_worker_call(%w[Int String], ["ok", 1])
    assert_equal false, worker_swap.fetch("accepted")
    assert_equal "argument_type_boundary_violation", worker_swap.fetch("reason")
    worker_arity = G.validate_worker_call(%w[Int String], [1])
    assert_equal "arity_mismatch", worker_arity.fetch("reason")

    digest_value = "a" * 64
    synthetic_binding = {
      "path_kind" => "round_trip",
      "theorem" => G::PATHWAY_THEOREMS.dig("round_trip", "theorem"),
      "component_theorems" => [
        G::PATHWAY_THEOREMS.dig("ruby_to_lean", "theorem"),
        G::PATHWAY_THEOREMS.dig("lean_to_ruby", "theorem")
      ],
      "proof_check" => "passed",
      "start_ast_digest" => digest_value,
      "intermediate_ast_digest" => digest_value,
      "end_ast_digest" => digest_value,
      "generated_source_digest" => digest_value
    }
    assert_equal true, G.verify_proof_binding(synthetic_binding, expected_path: "round_trip").fetch("accepted")

    one_way = G.deep_copy(synthetic_binding).merge(
      "path_kind" => "one_way",
      "theorem" => G::PATHWAY_THEOREMS.dig("ruby_to_lean", "theorem")
    )
    one_way_check = G.verify_proof_binding(one_way, expected_path: "round_trip")
    assert_equal false, one_way_check.fetch("accepted")
    assert_equal "one_way_theorem_reused_for_round_trip", one_way_check.fetch("reason")

    skipped_check = G.verify_proof_binding(
      G.deep_copy(synthetic_binding).merge("proof_check" => "skipped"),
      expected_path: "round_trip"
    )
    assert_equal false, skipped_check.fetch("accepted")
    assert_equal "proof_check_skipped", skipped_check.fetch("reason")

    failed_check = G.verify_proof_binding(
      G.deep_copy(synthetic_binding).merge("proof_check" => "failed"),
      expected_path: "round_trip"
    )
    assert_equal false, failed_check.fetch("accepted")
    assert_equal "proof_check_failed", failed_check.fetch("reason")

    validated_check = G.verify_proof_binding(
      G.deep_copy(synthetic_binding).merge("proof_check" => "validated"),
      expected_path: "round_trip"
    )
    assert_equal false, validated_check.fetch("accepted")
    assert_equal "proof_check_not_passed", validated_check.fetch("reason")

    digest_check = G.verify_proof_binding(
      synthetic_binding,
      expected_path: "round_trip",
      expected_digests: { "start_ast_digest" => "b" * 64 }
    )
    assert_equal false, digest_check.fetch("accepted")
    assert_equal "ast_or_source_digest_mismatch", digest_check.fetch("reason")
  end

  def test_self_verification_passes_with_tested_only_honesty
    report = G.self_verification(seed: 10)
    assert_equal "tested_only", report.fetch("status"), report.fetch("failed_checks").inspect
    assert_equal false, report.fetch("proven")
    assert_equal "not_run", report.fetch("proof_check")
    assert_empty report.fetch("failed_checks")
    assert_equal true, report.dig("checks", "matrix_no_unproven_proven_entries")
    assert_equal true, report.dig("checks", "timeout_observation_not_success")
    assert_equal true, report.dig("checks", "erased_constraint_drop_detected")
    assert_equal true, report.dig("checks", "one_way_theorem_reuse_rejected")
    assert_equal false, report.dig("round_trip", "arithmetic_branch", "proven")
    assert_equal "tested_only", report.dig("round_trip", "list_option", "status")
  end

  def test_cli_outputs_matrix_erasure_limits_exceptions_and_verify
    out, err, status = run_cli("--help")
    assert_equal 0, status.exitstatus, err
    assert_includes out, "matrix"
    assert_includes out, "verify"

    matrix_out, matrix_err, matrix_status = run_cli("matrix")
    assert_equal 0, matrix_status.exitstatus, matrix_err
    matrix_json = JSON.parse(matrix_out)
    assert_equal 10, matrix_json.fetch("issue_id")
    assert_equal %w[ruby_to_lean lean_to_ruby round_trip].sort, matrix_json.fetch("paths").keys.sort

    erasure_out, erasure_err, erasure_status = run_cli("erasure")
    assert_equal 0, erasure_status.exitstatus, erasure_err
    erasure_json = JSON.parse(erasure_out)
    assert erasure_json.fetch("constraints").key?("fin_bound")

    limits_out, limits_err, limits_status = run_cli("limits")
    assert_equal 0, limits_status.exitstatus, limits_err
    limits_json = JSON.parse(limits_out)
    assert_equal "fail_closed_verified", limits_json.fetch("status")

    exceptions_out, exceptions_err, exceptions_status = run_cli("exceptions")
    assert_equal 0, exceptions_status.exitstatus, exceptions_err
    assert_equal "classified", JSON.parse(exceptions_out).fetch("status")

    dir = temp_dir("gap10_cli")
    report_path = File.join(dir, "verify.json")
    _verify_out, verify_err, verify_status = run_cli("verify", "--seed", "10", "--output", report_path)
    assert_equal 0, verify_status.exitstatus, verify_err
    report_json = JSON.parse(File.read(report_path, encoding: "utf-8"))
    assert_equal "tested_only", report_json.fetch("status")
    assert_equal false, report_json.fetch("proven")
    assert_equal "not_run", report_json.fetch("proof_check")

    _bad_out, bad_err, bad_status = run_cli("unknown-command")
    assert_equal 2, bad_status.exitstatus
    assert_includes bad_err, "unknown command"
  end

  def test_evidence_json_supports_not_run_and_executed_records_honestly
    evidence = JSON.parse(File.read(EVIDENCE, encoding: "utf-8"))
    assert_equal 1, evidence.fetch("schema_version")
    assert_equal 10, evidence.fetch("issue_id")
    assert_equal "GAP.10", evidence.fetch("feature_id")
    allowed_statuses = %w[
      not_run implemented_not_run tested_only executed
      verified_locally_pending_clean_checkout_and_independent_review verified
    ]
    assert_includes allowed_statuses, evidence.fetch("status")

    expected_work_ids = G::WORK_IDS
    assert_equal expected_work_ids.sort, evidence.fetch("work_ids").sort
    criteria = evidence.fetch("criteria")
    expected_work_ids.each do |work_id|
      assert criteria.key?(work_id), work_id
      row = criteria.fetch(work_id)
      assert_equal work_id, row.fetch("work_id")
      assert_includes allowed_statuses, row.fetch("status")
      assert row.key?("implemented")
      assert row.key?("verification")
    end

    assert_equal false, evidence.dig("shared_files_modified", "value")
    assert_equal false, evidence.dig("shared_files_modified", "edited")
    shared_files = evidence.dig("shared_files_modified", "files")
    assert_includes shared_files, ".github/workflows/lean_action_ci.yml"
    assert_includes shared_files, "scripts/verify_all.sh"

    commands = evidence.fetch("commands")
    refute_empty commands
    assert commands.any? { |row| row["command"].to_s.include?("test/gap_10_bidir_bounds_test.rb") }
    commands.each do |row|
      assert row["command"].is_a?(String) && !row["command"].strip.empty?
      if row["status"] == "not_run"
        assert_nil row["exit_code"], row.inspect
      else
        assert_equal 0, row["exit_code"], row.inspect
      end
    end

    assert evidence.key?("input_artifact_hashes")
    assert evidence.key?("output_artifact_hashes")
    assert_kind_of Array, evidence.fetch("proof_name_and_type")
    assert_kind_of Array, evidence.fetch("axioms")
    refute_empty evidence.fetch("assumptions")
    refute_empty evidence.fetch("TCB")
    assert evidence.key?("test_counts")
    refute_empty evidence.fetch("native_observations").fetch("planned")
    refute_empty evidence.fetch("counterexamples")

    if %w[not_run implemented_not_run].include?(evidence.fetch("status"))
      assert_nil evidence.dig("test_counts", "runs")
      assert_nil evidence.dig("test_counts", "assertions")
      assert_nil evidence.dig("test_counts", "failures")
      assert_nil evidence.dig("test_counts", "errors")
      assert_nil evidence.dig("test_counts", "skips")
      assert_equal "not_run", evidence.dig("input_artifact_hashes", "status")
      assert_equal "not_run", evidence.dig("output_artifact_hashes", "status")
    else
      assert_equal 0, evidence.dig("test_counts", "failures")
      assert_equal 0, evidence.dig("test_counts", "errors")
      assert_equal 0, evidence.dig("test_counts", "skips")
      assert_operator evidence.dig("input_artifact_hashes", "files").length, :>, 0
      assert_operator evidence.dig("output_artifact_hashes", "files").length, :>, 0
    end

    scope = evidence.fetch("guarantee_scope")
    assert_equal %w[proven tested_only unsupported out_of_scope], scope.fetch("status_vocabulary")
    assert_empty scope.fetch("proven_entries")
    refute_empty scope.fetch("erasure_constraints")
    refute_empty scope.fetch("resource_limits")
    assert_equal "not_run", evidence.dig("independent_review", "status")
  end
end
