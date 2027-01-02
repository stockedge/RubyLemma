# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require_relative "../lib/rails_formal/gap_211_pbt_reliability"

# Issue #211 (PBT7.C1-C4): generation distribution audit against independent
# finite domains, coverage-guided vs random comparison, metamorphic relations
# with mutation detection, generated regression code evaluation, and fresh
# subprocess replay stability / flaky isolation.
class Gap211PbtTest < Minitest::Test
  V = RailsFormal::Gap211PbtReliability
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "tools", "gap_211_pbt.rb")

  def self.audit_result
    @audit_result ||= V.generation_audit_suite(seed: 211)
  end

  def self.coverage_result
    @coverage_result ||= V.coverage_comparison(budget: 60, seed: 211)
  end

  def self.metamorphic_result
    @metamorphic_result ||= V.metamorphic_verification(seed: 211, root: ROOT)
  end

  def self.regression_result
    @regression_result ||= V.regression_verification(seed: 211, replay_count: 10)
  end

  def test_pbt7_c1_finite_domain_audit_detects_bias_coverage_gap_and_all_rejection
    assert_equal 78, V.enumerate_domain("authorization").length
    assert_equal 120, V.enumerate_domain("leave_balance").length
    assert_equal 192, V.enumerate_domain("approval_retry").length
    assert_equal V::DOMAIN_NAMES.sort, V.domain_names.sort

    suite = self.class.audit_result
    assert_equal "verified", suite.fetch("status"), suite.inspect
    assert_equal "verified", suite.fetch("status_category"), suite.inspect
    assert_equal 211, suite.fetch("issue_id")
    assert_equal "PBT7.C1", suite.fetch("criterion_id")
    assert_equal V::DOMAIN_NAMES.sort, suite.fetch("domains").keys.sort
    assert_equal true, suite.dig("checks", "authorization")
    assert_equal true, suite.dig("checks", "leave_balance")
    assert_equal true, suite.dig("checks", "approval_retry")

    V::DOMAIN_NAMES.each do |domain|
      report = suite.dig("domains", domain)
      assert_equal "verified", report.fetch("status"), "#{domain}: #{report.inspect}"
      positive = report.fetch("positive")
      assert_equal "sufficient", positive.fetch("status"), "#{domain}: #{positive.inspect}"
      assert_empty positive.fetch("issues")
      assert_equal V.enumerate_domain(domain).length, positive.fetch("domain_size")
      assert_equal positive.fetch("attempted"), positive.fetch("accepted") + positive.fetch("rejected")
      assert_operator positive.fetch("accepted"), :>, 0
      assert_operator positive.fetch("rejected"), :>, 0
      assert_equal 0, positive.fetch("unreached_values")
      V::CATEGORIES.each do |category|
        row = positive.dig("categories", category)
        assert_equal %w[domain_values attempted accepted rejected unreached_values], row.keys
      end

      boundary_excluding = report.dig("negative_controls", "boundary_excluding")
      assert_equal "insufficient", boundary_excluding.fetch("status")
      assert_includes boundary_excluding.fetch("issues"), "missing_domain_values"
      assert_includes boundary_excluding.fetch("unreached_categories"), "boundary"

      all_rejected = report.dig("negative_controls", "all_rejected")
      assert_equal "insufficient", all_rejected.fetch("status")
      assert_equal 0, all_rejected.fetch("accepted")
      assert_equal true, all_rejected.fetch("all_samples_rejected")
      assert_includes all_rejected.fetch("issues"), "all_samples_rejected"

      biased = report.dig("negative_controls", "biased")
      assert_equal "insufficient", biased.fetch("status")
      assert_includes biased.fetch("issues"), "distribution_bias"
    end

    auth = suite.dig("domains", "authorization", "positive")
    assert_operator auth.dig("categories", "nil_input", "attempted"), :>, 0
    assert_operator auth.dig("categories", "exception", "attempted"), :>, 0
    assert_operator auth.dig("categories", "invalid_input", "attempted"), :>, 0
    assert_operator auth.dig("categories", "boundary", "attempted"), :>, 0
    retry_domain = suite.dig("domains", "approval_retry", "positive")
    assert_operator retry_domain.dig("categories", "state_transition", "attempted"), :>, 0
    assert_operator retry_domain.dig("categories", "state_transition", "accepted"), :>, 0
  end

  def test_pbt7_c2_coverage_guided_beats_random_and_metamorphic_mutations_are_detected
    coverage = self.class.coverage_result
    assert_equal "verified", coverage.fetch("status"), coverage.inspect
    assert_equal 211, coverage.fetch("issue_id")
    assert_equal 60, coverage.dig("random", "budget")
    assert_equal 60, coverage.dig("coverage_guided", "budget")
    assert_equal true, coverage.dig("checks", "same_budget")
    assert_operator coverage.dig("random", "total_coverage"), :<, 1.0
    assert_equal 1.0, coverage.dig("coverage_guided", "total_coverage")
    assert_operator coverage.dig("coverage_guided", "total_coverage"), :>,
                    coverage.dig("random", "total_coverage")
    assert_equal 1.0, coverage.dig("coverage_guided", "categories", "boundary", "ratio")
    assert_equal 1.0, coverage.dig("coverage_guided", "categories", "state_transition", "ratio")
    assert_operator coverage.dig("random", "categories", "state_transition", "ratio"), :<, 1.0
    assert_empty coverage.dig("coverage_guided", "uncovered_branches")
    refute_empty coverage.dig("random", "uncovered_branches")

    kinds = V::METAMORPHIC_RELATIONS.values.map { |entry| entry.fetch("kind") }.uniq.sort
    assert_equal %w[equivalence invariant monotonic], kinds
    assert_equal 3, V::METAMORPHIC_RELATIONS.length

    metamorphic = self.class.metamorphic_result
    assert_equal "verified", metamorphic.fetch("status"), metamorphic.inspect
    assert_equal "passed", metamorphic.dig("reference", "status")
    assert_empty metamorphic.dig("reference", "violations")
    assert_equal true, metamorphic.dig("checks", "reference_passes")
    assert_equal true, metamorphic.dig("checks", "all_mutants_detected")

    V::METAMORPHIC_MUTANTS.each do |mutation, relation_id|
      row = metamorphic.dig("mutants", mutation)
      refute_nil row, mutation
      assert_equal relation_id, row.fetch("expected_relation")
      assert_equal true, row.fetch("detected"), "#{mutation}: #{row.inspect}"
      suite = row.fetch("suite")
      assert_equal "failed", suite.fetch("status")
      violation = suite.fetch("violations").find { |entry| entry["relation_id"] == relation_id }
      refute_nil violation, "#{mutation}: #{suite.inspect}"
      assert_equal V::METAMORPHIC_RELATIONS.dig(relation_id, "kind"), violation.fetch("kind")
      refute_equal violation.fetch("expected"), violation.fetch("observed")
    end

    rails = metamorphic.fetch("rails_differential")
    assert_equal "agree", rails.fetch("status"), rails.inspect
    assert_equal 2, rails.dig("observed", "used")
    assert_equal 2, rails.dig("expected", "used")
    assert_equal 200, rails.dig("observed", "last_status")
    assert_equal 200, rails.dig("expected", "last_status")
    assert_equal true, rails.dig("checks", "used_matches_reference")
    assert_match(/\A[0-9a-f]{64}\z/, rails.fetch("script_sha256"))
  end

  def test_pbt7_c3_generated_regression_reproduces_bug_and_passes_after_fix
    regression = self.class.regression_result
    assert_equal "verified", regression.fetch("status"), regression.inspect
    counterexample = regression.fetch("counterexample")
    assert_equal "reproduced", counterexample.fetch("status")
    assert_equal true, counterexample.fetch("reproduced")
    assert_equal 1, counterexample.dig("input", "amount")
    assert_equal 0, counterexample.dig("input", "used")
    assert_equal true, counterexample.dig("input", "already_approved")
    assert_operator counterexample.dig("shrink", "trace_length"), :>=, 2
    assert_equal true, counterexample.dig("shrink", "strictly_reduced")
    assert_equal 0, counterexample.dig("expected", "used")
    assert_equal 1, counterexample.dig("observed", "used")
    assert_equal true, counterexample.dig("expected", "approved")
    assert_equal true, counterexample.dig("observed", "approved")

    environment = counterexample.fetch("environment")
    %w[db_initial_state clock random_seed external_response operation_order].each do |key|
      assert environment.key?(key), "missing preserved environment field #{key}"
    end
    assert_equal %w[create_request approve retry_approve], environment.fetch("operation_order")
    assert_equal 1, environment.dig("db_initial_state", "total")
    assert_equal 0, environment.dig("db_initial_state", "used")
    assert_equal true, environment.dig("db_initial_state", "already_approved")
    assert_equal 211, environment.fetch("random_seed")
    refute_empty environment.fetch("clock").to_s
    refute_empty environment.fetch("external_response").to_s

    minitest_source = V.generate_regression_test(counterexample, format: :minitest)
    assert_includes minitest_source, "Minitest::Test"
    assert_includes minitest_source, "property violation"
    rspec_source = V.generate_regression_test(counterexample, format: :rspec)
    assert_includes rspec_source, "RSpec.describe"
    assert_includes rspec_source, "expect(result[\"used\"]).to eq"

    evaluated = regression.fetch("generated_regression")
    buggy = evaluated.fetch("minitest_buggy")
    assert_equal "failed", buggy.fetch("status"), buggy.inspect
    assert_equal 1, buggy.fetch("exit_code")
    assert_includes buggy.fetch("failure_signature").to_s, "property violation"
    assert_includes buggy.fetch("output").to_s, "expected used 0 but got 1"

    fixed = evaluated.fetch("minitest_fixed")
    assert_equal "passed", fixed.fetch("status"), fixed.inspect
    assert_equal 0, fixed.fetch("exit_code")
    assert_nil fixed.fetch("failure_signature")

    rspec_syntax = evaluated.fetch("rspec_syntax")
    assert_equal "passed", rspec_syntax.fetch("status"), rspec_syntax.inspect
    assert_equal 0, rspec_syntax.fetch("exit_code")
    rspec_buggy = evaluated.fetch("rspec_buggy")
    assert_equal "failed", rspec_buggy.fetch("status"), rspec_buggy.inspect
    assert_equal 1, rspec_buggy.fetch("exit_code")
    assert_equal true, rspec_buggy.fetch("subprocess_executed")
    assert_equal evaluated.fetch("rspec_source_sha256"), rspec_buggy.fetch("rspec_source_sha256")
    assert_operator rspec_buggy.fetch("pid"), :>, 0
    assert_includes rspec_buggy.fetch("failure_signature").to_s, "property violation"
  end

  def test_pbt7_c3_fresh_subprocess_replay_10_of_10_and_flaky_clock_isolation
    regression = self.class.regression_result
    replay = regression.fetch("replay")

    stable = replay.fetch("stable")
    assert_equal "reproduced", stable.fetch("status"), stable.inspect
    assert_equal 10, stable.fetch("replay_count")
    assert_equal 10, stable.fetch("reproduced_count")
    assert_equal "10/10", stable.fetch("reproduction_fraction")
    assert_equal 1.0, stable.fetch("reproduction_rate")
    assert_equal "100.0%", stable.fetch("reproduction_percent")
    assert_equal true, stable.fetch("all_same_violation")
    assert_equal false, stable.fetch("flaky")
    assert_equal 10, stable.fetch("runs").length
    assert_equal 1, stable.fetch("signatures").length
    stable.fetch("runs").each do |run|
      assert_equal true, run.fetch("fresh_process")
      assert_equal "failed", run.fetch("outcome")
      assert_equal 1, run.fetch("exit_code")
      assert_equal true, run.fetch("property_violation")
    end

    fixed = replay.fetch("fixed")
    assert_equal "fixed_passed", fixed.fetch("status"), fixed.inspect
    assert_equal 10, fixed.fetch("passed_count")
    assert_equal 0, fixed.fetch("reproduced_count")
    assert_equal false, fixed.fetch("flaky")
    fixed.fetch("runs").each do |run|
      assert_equal "passed", run.fetch("outcome")
      assert_equal 0, run.fetch("exit_code")
    end

    flaky = replay.fetch("flaky")
    assert_equal "flaky", flaky.fetch("status"), flaky.inspect
    assert_equal true, flaky.fetch("flaky")
    assert_equal "flaky_due_to_nondeterminism", flaky.fetch("status_detail")
    assert_equal true, flaky.dig("isolated", "isolated")
    assert_equal "flaky_quarantine", flaky.dig("isolated", "bucket")
    assert_equal "injected_nondeterminism", flaky.dig("isolated", "variation_source")
    assert_equal 10, flaky.fetch("runs").length
    assert_operator flaky.fetch("reproduced_count"), :>, 0
    assert_operator flaky.fetch("reproduced_count"), :<, 10
    assert_operator flaky.fetch("reproduction_rate"), :<, 1.0
    assert_includes flaky.fetch("outcome_counts").keys, "failed"
    assert_includes flaky.fetch("outcome_counts").keys, "passed"

    clock = replay.fetch("clock_variation")
    assert_equal "flaky", clock.fetch("status"), clock.inspect
    assert_equal "flaky_due_to_clock_change", clock.fetch("status_detail")
    assert_equal true, clock.fetch("flaky")
    assert_equal true, clock.dig("isolated", "isolated")
    assert_equal "injected_clock_change", clock.dig("isolated", "variation_source")
    assert_equal 10, clock.fetch("runs").length
    assert_includes clock.fetch("outcome_counts").keys, "failed"
    assert_includes clock.fetch("outcome_counts").keys, "passed"
  end

  def rspec_binding_fixture
    regression = self.class.regression_result
    {
      "stable" => V.deep_copy(regression.fetch("replay").fetch("stable")),
      "digest" => regression.dig("generated_regression", "rspec_source_sha256"),
      "property" => regression.dig("counterexample", "property")
    }
  end

  def validate_rspec_binding(stable, digest, property)
    V.validate_rspec_replay_binding(
      stable,
      expected_rspec_source_sha256: digest,
      expected_property: property,
      expected_replay_count: 10
    )
  end

  def generic_replay_run(index, overrides = {})
    {
      "index" => index,
      "fresh_process" => true,
      "pid" => 20_000 + index,
      "exit_code" => 1,
      "timed_out" => false,
      "outcome" => "failed",
      "signature" => "property violation gap211: expected used 0 but got 1",
      "property_violation" => true,
      "stdout_sha256" => "a" * 64,
      "stderr_sha256" => "b" * 64,
      "subprocess_executed" => true
    }.merge(overrides)
  end

  def test_pbt7_c3_rspec_digest_is_bound_to_10_distinct_real_subprocess_records
    regression = self.class.regression_result
    assert_equal "verified", regression.fetch("status"), regression.inspect
    assert_equal true, regression.dig("checks", "rspec_replay_digest_bound")

    counterexample = regression.fetch("counterexample")
    digest = regression.dig("generated_regression", "rspec_source_sha256")
    property = counterexample.fetch("property")
    assert_match(/\A[0-9a-f]{64}\z/, digest)
    assert_equal V::REGRESSION_PROPERTY, property

    stable = regression.dig("replay", "stable")
    assert_equal "reproduced", stable.fetch("status"), stable.inspect
    assert_equal "rspec", stable.fetch("format")
    assert_equal digest, stable.fetch("rspec_source_sha256")
    assert_equal property, stable.fetch("property")
    assert_equal true, stable.fetch("subprocess_executed")
    assert_equal 10, stable.fetch("runs").length

    runs = stable.fetch("runs")
    run_ids = runs.map { |run| run.fetch("run_id") }
    assert_equal 10, run_ids.uniq.length
    run_ids.each do |run_id|
      assert_kind_of String, run_id
      refute_empty run_id.strip
    end
    runs.each do |run|
      assert_equal digest, run.fetch("rspec_source_sha256")
      assert_equal property, run.fetch("property")
      assert_equal true, run.fetch("subprocess_executed")
      assert_equal true, run.fetch("fresh_process")
      assert_kind_of Integer, run.fetch("pid")
      assert_operator run.fetch("pid"), :>, 0
      command = run.fetch("command")
      assert_kind_of Array, command
      refute_empty command
      assert_equal 1, run.fetch("exit_code")
      assert_equal "failed", run.fetch("outcome")
      assert_includes run.fetch("signature").to_s, "property violation"
      assert_equal true, run.fetch("property_violation")
      assert_match(/\A[0-9a-f]{64}\z/, run.fetch("stdout_sha256"))
      assert_match(/\A[0-9a-f]{64}\z/, run.fetch("stderr_sha256"))
    end

    validation = validate_rspec_binding(stable, digest, property)
    assert_equal true, validation.fetch("valid"), validation.inspect
    assert_equal "valid", validation.fetch("status")
    assert_empty validation.fetch("errors")
    assert_equal 10, validation.fetch("run_count")
    assert_equal 10, validation.fetch("distinct_run_id_count")
    assert_equal digest, validation.fetch("expected_rspec_source_sha256")
    assert_equal property, validation.fetch("expected_property")
  end

  def test_pbt7_c3_rspec_binding_rejects_duplicate_run_ids_and_fewer_than_10_runs
    fixture = rspec_binding_fixture
    stable = fixture.fetch("stable")
    digest = fixture.fetch("digest")
    property = fixture.fetch("property")

    duplicate_runs = V.deep_copy(stable.fetch("runs"))
    duplicate_runs[1]["run_id"] = duplicate_runs[0]["run_id"]
    duplicate = validate_rspec_binding(stable.merge("runs" => duplicate_runs), digest, property)
    assert_equal false, duplicate.fetch("valid"), duplicate.inspect
    assert_equal "rejected", duplicate.fetch("status")
    assert duplicate.fetch("errors").any? { |error| error.include?("duplicate_run_id") },
           duplicate.fetch("errors").inspect
    assert_equal 9, duplicate.fetch("distinct_run_id_count")
    classified = V.classify_replay(
      duplicate_runs, replay_count: 10, format: :rspec,
      rspec_source_sha256: digest, property: property
    )
    assert_equal "rejected", classified.fetch("status")
    assert_equal false, classified.dig("rspec_binding", "valid")

    nine_runs = V.deep_copy(stable.fetch("runs")).first(9)
    fewer = validate_rspec_binding(stable.merge("runs" => nine_runs), digest, property)
    assert_equal false, fewer.fetch("valid"), fewer.inspect
    assert_equal "rejected", fewer.fetch("status")
    assert_equal 9, fewer.fetch("run_count")
    assert_equal 9, fewer.fetch("distinct_run_id_count")
    assert fewer.fetch("errors").any? { |error| error.include?("run_count_mismatch") },
           fewer.fetch("errors").inspect
    assert fewer.fetch("errors").any? { |error| error.include?("distinct_run_id_count_mismatch") },
           fewer.fetch("errors").inspect
  end

  def test_pbt7_c3_rspec_binding_rejects_property_mismatch
    fixture = rspec_binding_fixture
    stable = fixture.fetch("stable")
    digest = fixture.fetch("digest")
    property = fixture.fetch("property")

    different_runs = V.deep_copy(stable.fetch("runs"))
    different_runs[5]["property"] = "different_property"
    mismatch = validate_rspec_binding(stable.merge("runs" => different_runs), digest, property)
    assert_equal false, mismatch.fetch("valid"), mismatch.inspect
    assert_equal "rejected", mismatch.fetch("status")
    assert mismatch.fetch("errors").any? { |error| error.include?("run_5_property_mismatch") },
           mismatch.fetch("errors").inspect

    expected_mismatch = validate_rspec_binding(stable, digest, "other_expected_property")
    assert_equal false, expected_mismatch.fetch("valid"), expected_mismatch.inspect
    assert expected_mismatch.fetch("errors").any? { |error| error.include?("property_mismatch") },
           expected_mismatch.fetch("errors").inspect
  end

  def test_pbt7_c3_rspec_binding_rejects_legacy_success_without_subprocess_execution
    fixture = rspec_binding_fixture
    stable = fixture.fetch("stable")
    digest = fixture.fetch("digest")
    property = fixture.fetch("property")

    legacy = stable.merge("status" => "syntax_verified", "subprocess_executed" => false)
    legacy_result = validate_rspec_binding(legacy, digest, property)
    assert_equal false, legacy_result.fetch("valid"), legacy_result.inspect
    assert_equal "rejected", legacy_result.fetch("status")
    assert legacy_result.fetch("errors").any? { |error| error.include?("legacy_syntax_verified") },
           legacy_result.fetch("errors").inspect
    assert legacy_result.fetch("errors").any? { |error| error.include?("replay_subprocess_not_executed") },
           legacy_result.fetch("errors").inspect

    not_executed = V.deep_copy(stable)
    not_executed["runs"][0]["subprocess_executed"] = false
    not_executed_result = validate_rspec_binding(not_executed, digest, property)
    assert_equal false, not_executed_result.fetch("valid"), not_executed_result.inspect
    assert not_executed_result.fetch("errors").any? { |error| error.include?("run_0_subprocess_not_executed") },
           not_executed_result.fetch("errors").inspect

    missing_executed = V.deep_copy(stable)
    missing_executed["runs"][1].delete("subprocess_executed")
    missing_executed_result = validate_rspec_binding(missing_executed, digest, property)
    assert_equal false, missing_executed_result.fetch("valid"), missing_executed_result.inspect
    assert missing_executed_result.fetch("errors").any? { |error| error.include?("run_1_subprocess_not_executed") },
           missing_executed_result.fetch("errors").inspect

    zero_pid = V.deep_copy(stable)
    zero_pid["runs"][0]["pid"] = 0
    zero_pid_result = validate_rspec_binding(zero_pid, digest, property)
    assert_equal false, zero_pid_result.fetch("valid"), zero_pid_result.inspect
    assert zero_pid_result.fetch("errors").any? { |error| error.include?("run_0_invalid_pid") },
           zero_pid_result.fetch("errors").inspect

    missing_pid = V.deep_copy(stable)
    missing_pid["runs"][1].delete("pid")
    missing_pid_result = validate_rspec_binding(missing_pid, digest, property)
    assert_equal false, missing_pid_result.fetch("valid"), missing_pid_result.inspect
    assert missing_pid_result.fetch("errors").any? { |error| error.include?("run_1_invalid_pid") },
           missing_pid_result.fetch("errors").inspect

    stale_process = V.deep_copy(stable)
    stale_process["runs"][0]["fresh_process"] = false
    stale_process_result = validate_rspec_binding(stale_process, digest, property)
    assert_equal false, stale_process_result.fetch("valid"), stale_process_result.inspect
    assert stale_process_result.fetch("errors").any? { |error| error.include?("run_0_not_fresh_process") },
           stale_process_result.fetch("errors").inspect
  end

  def test_pbt7_c3_rspec_binding_rejects_missing_or_tampered_rspec_source_sha256
    fixture = rspec_binding_fixture
    stable = fixture.fetch("stable")
    digest = fixture.fetch("digest")
    property = fixture.fetch("property")

    tampered = V.deep_copy(stable)
    tampered["runs"][0]["rspec_source_sha256"] = "0" * 64
    tampered_result = validate_rspec_binding(tampered, digest, property)
    assert_equal false, tampered_result.fetch("valid"), tampered_result.inspect
    assert_equal "rejected", tampered_result.fetch("status")
    assert tampered_result.fetch("errors").any? { |error| error.include?("run_0_rspec_source_sha256_mismatch") },
           tampered_result.fetch("errors").inspect

    missing = V.deep_copy(stable)
    missing["runs"][1].delete("rspec_source_sha256")
    missing_result = validate_rspec_binding(missing, digest, property)
    assert_equal false, missing_result.fetch("valid"), missing_result.inspect
    assert missing_result.fetch("errors").any? { |error| error.include?("run_1_missing_rspec_source_sha256") },
           missing_result.fetch("errors").inspect

    wrong_expected = validate_rspec_binding(stable, "f" * 64, property)
    assert_equal false, wrong_expected.fetch("valid"), wrong_expected.inspect
    assert wrong_expected.fetch("errors").any? { |error| error.include?("rspec_source_sha256_mismatch") },
           wrong_expected.fetch("errors").inspect

    top_level = V.deep_copy(stable)
    top_level["rspec_source_sha256"] = "e" * 64
    top_level_result = validate_rspec_binding(top_level, digest, property)
    assert_equal false, top_level_result.fetch("valid"), top_level_result.inspect
    assert top_level_result.fetch("errors").any? { |error| error.include?("replay_rspec_source_sha256_mismatch") },
           top_level_result.fetch("errors").inspect
  end

  def test_pbt7_c3_review_fix_rejects_explicit_replay_count_below_minimum
    fixture = rspec_binding_fixture
    stable = fixture.fetch("stable")
    digest = fixture.fetch("digest")
    property = fixture.fetch("property")
    assert_equal 10, V::MIN_RSPEC_REPLAY_COUNT

    expected_nine = V.validate_rspec_replay_binding(
      stable,
      expected_rspec_source_sha256: digest,
      expected_property: property,
      expected_replay_count: 9
    )
    assert_equal false, expected_nine.fetch("valid"), expected_nine.inspect
    assert_equal "rejected", expected_nine.fetch("status")
    assert expected_nine.fetch("errors").any? { |error| error.include?("expected_replay_count_below_minimum") },
           expected_nine.fetch("errors").inspect

    replay_count_nine = V.validate_rspec_replay_binding(
      stable,
      expected_rspec_source_sha256: digest,
      expected_property: property,
      replay_count: 9
    )
    assert_equal false, replay_count_nine.fetch("valid"), replay_count_nine.inspect
    assert_equal "rejected", replay_count_nine.fetch("status")
    assert replay_count_nine.fetch("errors").any? { |error| error.include?("expected_replay_count_below_minimum") },
           replay_count_nine.fetch("errors").inspect

    hash_nine = validate_rspec_binding(stable.merge("replay_count" => 9), digest, property)
    assert_equal false, hash_nine.fetch("valid"), hash_nine.inspect
    assert_equal "rejected", hash_nine.fetch("status")
    assert hash_nine.fetch("errors").any? { |error| error.include?("replay_count_below_minimum") },
           hash_nine.fetch("errors").inspect

    nine_runs = V.deep_copy(stable.fetch("runs")).first(9)
    runs_nine = V.validate_rspec_replay_binding(
      nine_runs,
      expected_rspec_source_sha256: digest,
      expected_property: property,
      expected_replay_count: 10
    )
    assert_equal false, runs_nine.fetch("valid"), runs_nine.inspect
    assert_equal "rejected", runs_nine.fetch("status")
    assert runs_nine.fetch("errors").any? { |error| error.include?("run_count_below_minimum") },
           runs_nine.fetch("errors").inspect
    assert runs_nine.fetch("errors").any? { |error| error.include?("distinct_run_id_count_below_minimum") },
           runs_nine.fetch("errors").inspect

    classified_nine = V.classify_replay(
      V.deep_copy(nine_runs), replay_count: 9, format: :rspec,
      rspec_source_sha256: digest, property: property
    )
    assert_equal "rejected", classified_nine.fetch("status"), classified_nine.inspect
    assert_equal false, classified_nine.dig("rspec_binding", "valid")
    assert_equal false, classified_nine.fetch("all_same_violation")
    assert_equal false, classified_nine.fetch("same_violation")
    assert_equal false, classified_nine.fetch("flaky")
    assert_nil classified_nine.fetch("isolated")
    assert_equal false, classified_nine.fetch("fresh_process_replays")
    assert classified_nine.fetch("rejection_reasons").any? { |reason| reason.include?("expected_replay_count_below_minimum") },
           classified_nine.fetch("rejection_reasons").inspect

    counterexample = self.class.regression_result.fetch("counterexample")
    rspec_nine = V.replay_rspec_counterexample(
      counterexample, target_source: V.target_source(:buggy), replay_count: 9
    )
    assert_equal "rejected", rspec_nine.fetch("status"), rspec_nine.inspect
    assert_equal false, rspec_nine.dig("rspec_binding", "valid")
    assert_equal false, rspec_nine.fetch("all_same_violation")
    assert_equal false, rspec_nine.fetch("same_violation")
    assert_equal false, rspec_nine.fetch("flaky")
    assert_nil rspec_nine.fetch("isolated")
    assert_equal false, rspec_nine.fetch("fresh_process_replays")
    assert rspec_nine.fetch("rejection_reasons").any? { |reason| reason.include?("expected_replay_count_below_minimum") },
           rspec_nine.fetch("rejection_reasons").inspect

    regression_nine = V.regression_verification(seed: 211, replay_count: 9)
    assert_equal "rejected", regression_nine.fetch("status"), regression_nine.inspect
    assert_equal false, regression_nine.dig("checks", "rspec_replay_digest_bound")
    assert_equal false, regression_nine.dig("checks", "replay_10_of_10")
  end

  def test_pbt7_c3_review_fix_rejects_duplicate_pids_with_distinct_run_ids
    fixture = rspec_binding_fixture
    stable = fixture.fetch("stable")
    digest = fixture.fetch("digest")
    property = fixture.fetch("property")

    duplicate_pid_runs = V.deep_copy(stable.fetch("runs"))
    assert_equal 10, duplicate_pid_runs.map { |run| run.fetch("run_id") }.uniq.length
    duplicate_pid_runs[1]["pid"] = duplicate_pid_runs[0]["pid"]
    validation = validate_rspec_binding(stable.merge("runs" => duplicate_pid_runs), digest, property)
    assert_equal false, validation.fetch("valid"), validation.inspect
    assert_equal "rejected", validation.fetch("status")
    assert validation.fetch("errors").any? { |error| error.include?("duplicate_pid") },
           validation.fetch("errors").inspect
    assert_equal 9, validation.fetch("distinct_pid_count")
    assert validation.fetch("errors").any? { |error| error.include?("distinct_pid_count_mismatch") },
           validation.fetch("errors").inspect
    assert validation.fetch("errors").any? { |error| error.include?("distinct_pid_count_below_minimum") },
           validation.fetch("errors").inspect

    classified = V.classify_replay(
      duplicate_pid_runs, replay_count: 10, format: :rspec,
      rspec_source_sha256: digest, property: property
    )
    assert_equal "rejected", classified.fetch("status"), classified.inspect
    assert_equal false, classified.dig("rspec_binding", "valid")
    assert_equal false, classified.fetch("all_same_violation")
    assert_equal false, classified.fetch("same_violation")
    assert_equal false, classified.fetch("flaky")
    assert_nil classified.fetch("isolated")
    assert_equal false, classified.fetch("fresh_process_replays")
    assert classified.fetch("rejection_reasons").any? { |reason| reason.include?("duplicate_pid") },
           classified.fetch("rejection_reasons").inspect

    generic_runs = Array.new(10) { |index| generic_replay_run(index) }
    duplicate_generic = V.deep_copy(generic_runs)
    duplicate_generic[4]["pid"] = duplicate_generic[3]["pid"]
    generic_classified = V.classify_replay(duplicate_generic, replay_count: 10, format: :minitest)
    assert_equal "rejected", generic_classified.fetch("status"), generic_classified.inspect
    assert_nil generic_classified["rspec_binding"]
    assert_equal false, generic_classified.fetch("all_same_violation")
    assert_equal false, generic_classified.fetch("same_violation")
    assert_equal false, generic_classified.fetch("flaky")
    assert_nil generic_classified.fetch("isolated")
    assert_equal false, generic_classified.fetch("fresh_process_replays")
    assert generic_classified.fetch("rejection_reasons").any? { |reason| reason.include?("duplicate_pid") },
           generic_classified.fetch("rejection_reasons").inspect
  end

  def test_pbt7_c3_review_fix_rejects_inconsistent_violation_signatures_with_same_property
    fixture = rspec_binding_fixture
    stable = fixture.fetch("stable")
    digest = fixture.fetch("digest")
    property = fixture.fetch("property")

    differing_runs = V.deep_copy(stable.fetch("runs"))
    assert_equal [property], differing_runs.map { |run| run.fetch("property") }.uniq
    differing_runs[4]["signature"] = "property violation gap211-tampered: expected used 0 but got 1"
    validation = validate_rspec_binding(stable.merge("runs" => differing_runs), digest, property)
    assert_equal false, validation.fetch("valid"), validation.inspect
    assert_equal "rejected", validation.fetch("status")
    assert validation.fetch("errors").any? { |error| error.include?("run_4_signature_mismatch") },
           validation.fetch("errors").inspect
    assert validation.fetch("errors").any? { |error| error.include?("inconsistent_violation_signatures") },
           validation.fetch("errors").inspect

    classified = V.classify_replay(
      differing_runs, replay_count: 10, format: :rspec,
      rspec_source_sha256: digest, property: property
    )
    assert_equal "rejected", classified.fetch("status"), classified.inspect
    assert_equal false, classified.dig("rspec_binding", "valid")
    assert_equal false, classified.fetch("all_same_violation")
    assert_equal false, classified.fetch("same_violation")
    assert_equal false, classified.fetch("flaky")
    assert_nil classified.fetch("isolated")
    assert_equal false, classified.fetch("fresh_process_replays")
    assert classified.fetch("rejection_reasons").any? { |reason| reason.include?("inconsistent_violation_signatures") },
           classified.fetch("rejection_reasons").inspect
    assert classified.fetch("rejection_reasons").any? { |reason| reason.include?("run_4_signature_mismatch") },
           classified.fetch("rejection_reasons").inspect
  end

  def test_pbt7_c3_review_fix_rejects_missing_subprocess_data_even_with_signature
    forged_run = {
      "run_id" => "forged-run-id",
      "outcome" => "failed",
      "property_violation" => true,
      "signature" => "property violation gap211-forged: expected used 0 but got 1"
    }

    shared = Array.new(10) { V.deep_copy(forged_run) }
    shared_classified = V.classify_replay(shared, replay_count: 10)
    assert_equal "rejected", shared_classified.fetch("status"), shared_classified.inspect
    assert_equal false, shared_classified.dig("rspec_binding", "valid")
    assert_equal false, shared_classified.fetch("all_same_violation")
    assert_equal false, shared_classified.fetch("same_violation")
    assert_equal false, shared_classified.fetch("flaky")
    assert_nil shared_classified.fetch("isolated")
    assert_equal false, shared_classified.fetch("fresh_process_replays")
    refute_empty shared_classified.fetch("rejection_reasons")
    assert shared_classified.fetch("rejection_reasons").any? { |reason| reason.include?("duplicate_run_id") },
           shared_classified.fetch("rejection_reasons").inspect
    assert shared_classified.fetch("rejection_reasons").any? { |reason| reason.include?("subprocess_integrity:") },
           shared_classified.fetch("rejection_reasons").inspect

    distinct = Array.new(10) do |index|
      V.deep_copy(forged_run).merge("run_id" => "forged-run-id-#{index}")
    end
    distinct_classified = V.classify_replay(distinct, replay_count: 10)
    assert_equal "rejected", distinct_classified.fetch("status"), distinct_classified.inspect
    assert_equal false, distinct_classified.dig("rspec_binding", "valid")
    assert_equal false, distinct_classified.fetch("all_same_violation")
    assert_equal false, distinct_classified.fetch("same_violation")
    assert_equal false, distinct_classified.fetch("flaky")
    assert_nil distinct_classified.fetch("isolated")
    assert_equal false, distinct_classified.fetch("fresh_process_replays")
    assert distinct_classified.fetch("rejection_reasons").any? { |reason| reason.include?("run_0_subprocess_not_executed") },
           distinct_classified.fetch("rejection_reasons").inspect
    assert distinct_classified.fetch("rejection_reasons").any? { |reason| reason.include?("subprocess_integrity:") },
           distinct_classified.fetch("rejection_reasons").inspect

    missing_generic = Array.new(10) do |index|
      generic_replay_run(index).reject do |key, _value|
        %w[pid fresh_process subprocess_executed stdout_sha256 stderr_sha256].include?(key)
      end
    end
    generic_classified = V.classify_replay(missing_generic, replay_count: 10)
    assert_equal "rejected", generic_classified.fetch("status"), generic_classified.inspect
    assert_nil generic_classified["rspec_binding"]
    assert_equal false, generic_classified.fetch("all_same_violation")
    assert_equal false, generic_classified.fetch("same_violation")
    assert_equal false, generic_classified.fetch("flaky")
    assert_nil generic_classified.fetch("isolated")
    assert_equal false, generic_classified.fetch("fresh_process_replays")
    assert generic_classified.fetch("rejection_reasons").any? { |reason| reason.include?("run_0_invalid_pid") },
           generic_classified.fetch("rejection_reasons").inspect
    assert generic_classified.fetch("rejection_reasons").any? { |reason| reason.include?("run_0_missing_stdout_sha256") },
           generic_classified.fetch("rejection_reasons").inspect
  end

  def test_pbt7_c4_handoff_contains_seed_commands_budget_coverage_diff_and_limits
    audit = self.class.audit_result
    coverage = self.class.coverage_result
    metamorphic = self.class.metamorphic_result
    regression = self.class.regression_result
    handoff = V.handoff_report(
      seed: 211, trials: nil, budget: 60, replay_count: 10,
      audit: audit, coverage: coverage, metamorphic: metamorphic, regression: regression
    )
    assert_equal "PBT7.C4", handoff.fetch("criterion_id")
    assert_equal [33, 36], handoff.fetch("target_issues")
    assert_equal 211, handoff.fetch("seed")
    commands = handoff.fetch("reproduction_commands")
    assert_equal %w[audit coverage metamorphic regression verify], commands.keys.sort
    commands.each_value do |command|
      assert_includes command, "gap_211_pbt.rb"
      assert_includes command, "--seed 211"
    end
    commands.each_value { |command| refute_includes command, "--trials" }
    assert_equal 60, handoff.dig("budget", "coverage_budget")
    assert_equal 10, handoff.dig("budget", "replay_count")
    assert_equal coverage.dig("random", "total_coverage"),
                 handoff.dig("coverage_diff", "random_total_coverage")
    assert_equal coverage.dig("coverage_guided", "total_coverage"),
                 handoff.dig("coverage_diff", "coverage_guided_total_coverage")
    assert_equal coverage.fetch("coverage_delta"), handoff.dig("coverage_diff", "delta")
    assert_equal regression.fetch("checks"), handoff.dig("failures", "regression_checks")
    assert_equal [], handoff.dig("failures", "metamorphic_violations")
    assert_equal true, handoff.fetch("finite_scope_only")
    assert_equal true, handoff.fetch("generalization_forbidden_outside_finite_domain")
    assert_equal "not_verified", handoff.dig("unverified", "outside_finite_domain")
    assert_equal "not_verified", handoff.dig("unverified", "real_database_beyond_neutral_fixture")
    assert_equal "not_verified", handoff.dig("unverified", "arbitrary_rails_applications")
    refute_empty handoff.dig("environment", "ruby").to_s
    refute_empty handoff.dig("environment", "platform").to_s
  end

  def test_handoff_preserves_an_insufficient_trial_budget_when_replayed
    audit = V.generation_audit_suite(seed: 211, trials: 1)
    assert_equal "rejected", audit.fetch("status")
    assert_equal "rejected", audit.fetch("status_category")
    assert_equal V::DOMAIN_NAMES.to_h { |domain| [domain, false] }, audit.fetch("checks")
    V::DOMAIN_NAMES.each do |domain|
      assert_equal "rejected", audit.dig("domains", domain, "status"), domain
    end
    handoff = V.handoff_report(seed: 211, trials: 1, audit: audit,
                               coverage: self.class.coverage_result, metamorphic: self.class.metamorphic_result,
                               regression: self.class.regression_result)
    commands = handoff.fetch("reproduction_commands")
    executable, *args = commands.fetch("audit").split
    assert_equal "ruby", executable
    out, err, status = Open3.capture3(RbConfig.ruby, *args, chdir: ROOT)
    assert_equal 1, status.exitstatus, err
    replay = JSON.parse(out)
    assert_equal "rejected", replay.fetch("status")
    assert_equal audit.fetch("domains"), replay.fetch("domains")
    assert_equal %w[ruby tools/gap_211_pbt.rb verify --seed 211 --budget 60 --replay-count 10 --trials 1],
                 commands.fetch("verify").split
  end

  def test_cli_help_validation_audit_coverage_and_evidence_record
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, CLI, "--help", chdir: ROOT)
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "audit"
    assert_includes stdout, "coverage"
    assert_includes stdout, "metamorphic"
    assert_includes stdout, "regression"
    assert_includes stdout, "verify"

    _out, err, invalid_status = Open3.capture3(RbConfig.ruby, CLI, "unknown-mode", chdir: ROOT)
    assert_equal 2, invalid_status.exitstatus
    assert_includes err, "unknown mode"

    _out, err, invalid_trials = Open3.capture3(RbConfig.ruby, CLI, "audit", "--trials", "0", chdir: ROOT)
    assert_equal 2, invalid_trials.exitstatus
    assert_includes err, "positive integer"

    _out, err, invalid_domain = Open3.capture3(
      RbConfig.ruby, CLI, "audit", "--domain", "not_a_domain", chdir: ROOT
    )
    assert_equal 2, invalid_domain.exitstatus
    assert_includes err, "unknown domain"

    audit_out, audit_err, audit_status = Open3.capture3(
      RbConfig.ruby, CLI, "audit", "--domain", "authorization", "--trials", "2400",
      "--seed", "211", chdir: ROOT
    )
    assert_equal 0, audit_status.exitstatus, audit_err
    audit_report = JSON.parse(audit_out)
    assert_equal "verified", audit_report.fetch("status")
    assert_equal 211, audit_report.fetch("issue_id")
    assert_equal "authorization", audit_report.fetch("domain")
    assert_equal "sufficient", audit_report.dig("positive", "status")

    cover_out, cover_err, cover_status = Open3.capture3(
      RbConfig.ruby, CLI, "coverage", "--budget", "60", "--seed", "211", chdir: ROOT
    )
    assert_equal 0, cover_status.exitstatus, cover_err
    cover_report = JSON.parse(cover_out)
    assert_equal "verified", cover_report.fetch("status")
    assert_equal 1.0, cover_report.dig("coverage_guided", "total_coverage")
    assert_operator cover_report.dig("coverage_guided", "total_coverage"), :>,
                    cover_report.dig("random", "total_coverage")

    evidence_path = File.join(ROOT, "rails_formal/evidence/gap_211_evidence.json")
    evidence = JSON.parse(File.read(evidence_path, encoding: "utf-8"))
    assert_equal 211, evidence.fetch("issue_id")
    assert_equal V::WORK_IDS.sort, evidence.fetch("work_ids").sort
    V::WORK_IDS.each do |work_id|
      entry = evidence.dig("criteria", work_id)
      refute_nil entry, "missing criterion #{work_id}"
      assert_equal work_id, entry.fetch("work_id")
      refute_empty entry.fetch("implemented")
    end
    Array(evidence.fetch("commands")).each do |command|
      if command["status"] == "not_run"
        assert_nil command["exit_code"], command.inspect
      else
        assert_equal 0, command["exit_code"], command.inspect
      end
    end
  end
end
