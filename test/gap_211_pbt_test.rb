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
    assert_includes %w[failed syntax_verified], rspec_buggy.fetch("status")
    if rspec_buggy["rspec_available"] && rspec_buggy["status"] != "syntax_verified"
      assert_equal "failed", rspec_buggy.fetch("status")
    end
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
