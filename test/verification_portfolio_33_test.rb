# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "pathname"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/verification_portfolio"

class VerificationPortfolio33Test < Minitest::Test
  P = RailsFormal::VerificationPortfolio
  ROOT = File.expand_path("..", __dir__)

  def sha_of(rel_path, root: ROOT)
    Digest::SHA256.file(File.join(root, rel_path)).hexdigest
  end

  def valid_four_method_evidence(prop_id:, root: ROOT, spec_sha: nil, subject_sha: nil)
    rb_path = "test/fixtures/pbt/leave_balance.rb"
    pbt_path = "test/fixtures/pbt/generated_leave_balance_test.rb"
    qnt_path = "test/fixtures/quint/counterexample_minimizer.qnt"
    lean_path = "Rails/LeaveApproval.lean"
    base = { "property_id" => prop_id }
    base["spec_sha256"] = spec_sha if spec_sha
    base["subject_sha256"] = subject_sha if subject_sha
    {
      "normal_test" => base.merge(
        "method_kind" => "normal_test",
        "execution_id" => "exec-#{prop_id}-nt",
        "path" => rb_path,
        "artifact_sha256" => sha_of(rb_path, root: root),
        "command" => "ruby -w test/verification_portfolio_33_test.rb",
        "test_name" => "test_#{prop_id}",
        "runs" => 1,
        "assertions" => 4,
        "failures" => 0,
        "errors" => 0,
        "skips" => 0,
        "result" => "passed"
      ),
      "pbt" => base.merge(
        "method_kind" => "pbt",
        "execution_id" => "exec-#{prop_id}-pbt",
        "path" => pbt_path,
        "artifact_sha256" => sha_of(pbt_path, root: root),
        "command" => "ruby -w #{pbt_path}",
        "trials" => 100,
        "accepted" => 95,
        "failures" => 0,
        "seed" => 123,
        "result" => "passed"
      ),
      "model_check" => base.merge(
        "method_kind" => "model_check",
        "execution_id" => "exec-#{prop_id}-mc",
        "path" => qnt_path,
        "artifact_sha256" => sha_of(qnt_path, root: root),
        "model_sha256" => sha_of(qnt_path, root: root),
        "property_name" => "#{prop_id}_inv",
        "states_explored" => 42,
        "execution_status" => "completed",
        "scope" => "exhaustive",
        "command" => "quint verify #{qnt_path} --invariant=#{prop_id}_inv",
        "result" => "passed"
      ),
      "theorem" => base.merge(
        "method_kind" => "theorem",
        "execution_id" => "exec-#{prop_id}-thm",
        "path" => lean_path,
        "artifact_sha256" => sha_of(lean_path, root: root),
        "command" => "lake env lean test/verify_proofs.lean",
        "theorem_name" => "Rails.LeaveApproval.balance_safe",
        "statement" => "used <= total -> total - used >= 0",
        "axioms" => %w[propext Classical.choice Quot.sound],
        "lean_verified" => true,
        "result" => "passed"
      )
    }
  end

  def test_counterexample_a_trivial_fake_evidence_for_all_four_methods_is_rejected
    fake = { "path" => "ISSUE_RESOLUTION_GOAL.md", "command" => "true", "result" => "passed" }
    registry = {
      "properties" => [{
        "id" => "balance",
        "description" => "balance invariant",
        "risks" => { "computation" => "high", "approval" => "high" },
        "methods" => { "normal_test" => "passed", "pbt" => "passed", "model_check" => "passed", "theorem" => "passed" },
        "method_evidence" => { "normal_test" => fake, "pbt" => fake, "model_check" => fake, "theorem" => fake }
      }]
    }
    report = P.verification_plan(registry, root: ROOT)
    assert_equal "gaps", report.fetch("status")
    assert_equal ["balance"], report.fetch("gaps")
    %w[normal_test pbt model_check theorem].each do |m|
      assert_equal "unverified", report.dig("properties", 0, "methods", m)
      refute_empty report.dig("properties", 0, "method_results", m, "rejection_reasons")
    end
    ci = P.verification_ci(registry, root: ROOT, strict: true)
    assert_equal "failed", ci.fetch("status")
    assert_equal 1, ci.fetch("exit_code")
  end

  def test_counterexample_b_cross_method_and_cross_property_evidence_reuse_rejected
    ev_a = valid_four_method_evidence(prop_id: "prop_a")
    # Copy prop_a's genuine Lean theorem evidence into prop_b's normal_test slot!
    registry = {
      "properties" => [
        {
          "id" => "prop_a",
          "description" => "property A",
          "risks" => { "computation" => "high", "approval" => "high" },
          "methods" => { "normal_test" => "passed", "pbt" => "passed", "model_check" => "passed", "theorem" => "passed" },
          "method_evidence" => ev_a
        },
        {
          "id" => "prop_b",
          "description" => "property B",
          "risks" => { "crud" => "low" },
          "methods" => { "normal_test" => "passed" },
          "method_evidence" => {
            "normal_test" => ev_a.fetch("theorem")
          }
        }
      ]
    }
    report = P.verification_plan(registry, root: ROOT)
    assert_equal "gap", report.dig("properties", 0, "status")
    assert_equal "gap", report.dig("properties", 1, "status")
    assert_equal "unverified", report.dig("properties", 1, "methods", "normal_test")
    reasons = report.dig("properties", 1, "method_results", "normal_test", "rejection_reasons").join("; ")
    assert_match(/method_kind/, reasons)
    assert_match(/property_id/, reasons)

    # Also test same-method execution_id reuse across two properties without covered_properties
    reused_nt = ev_a.fetch("normal_test").merge("property_id" => "prop_b")
    registry["properties"][1]["method_evidence"]["normal_test"] = reused_nt
    [nil, ["prop_a"], ["prop_b"]].each do |coverage|
      reused_nt["covered_properties"] = coverage if coverage
      report2 = P.verification_plan(registry, root: ROOT)
      assert_equal "unverified", report2.dig("properties", 1, "methods", "normal_test")
      assert_match(/reused/, report2.dig("properties", 1, "method_results", "normal_test", "rejection_reasons").join("; "))
    end
  end

  def test_counterexample_c_tampered_artifact_file_is_detected_as_stale
    Dir.mktmpdir do |dir|
      target_file = File.join(dir, "spec_test.rb")
      File.write(target_file, "# original test content\n")
      original_sha = Digest::SHA256.file(target_file).hexdigest

      registry = {
        "properties" => [{
          "id" => "balance",
          "description" => "balance invariant",
          "risks" => { "crud" => "low" },
          "methods" => { "normal_test" => "passed" },
          "method_evidence" => {
            "normal_test" => {
              "method_kind" => "normal_test",
              "property_id" => "balance",
              "execution_id" => "exec-1",
              "path" => "spec_test.rb",
              "artifact_sha256" => original_sha,
              "command" => "ruby -w spec_test.rb",
              "test_name" => "test_balance",
              "runs" => 1,
              "assertions" => 2,
              "failures" => 0,
              "errors" => 0,
              "skips" => 0,
              "result" => "passed"
            }
          }
        }]
      }
      assert_equal "unverified", P.verification_plan(registry, root: dir).dig("properties", 0, "methods", "normal_test")

      # Tamper with artifact file content!
      File.write(target_file, "# tampered content\n")
      tampered = P.verification_plan(registry, root: dir)
      assert_equal "gaps", tampered.fetch("status")
      assert_equal "stale", tampered.dig("properties", 0, "methods", "normal_test")
      assert_equal 1, P.verification_ci(registry, root: dir, strict: true).fetch("exit_code")
    end
  end

  def test_counterexample_d_duplicate_property_ids_and_missing_required_risk_dimensions
    dup_registry = {
      "properties" => [
        { "id" => "dup_prop", "description" => "first", "risks" => { "crud" => "low" } },
        { "id" => "dup_prop", "description" => "second", "risks" => { "crud" => "low" } }
      ]
    }
    assert_raises(P::InvalidPlan) { P.verification_plan(dup_registry, root: ROOT) }

    # Missing required risk dimension triggers review_required and fails strict CI
    ev = valid_four_method_evidence(prop_id: "narrow_prop")
    narrow_registry = {
      "required_risk_dimensions" => %w[crud authorization],
      "properties" => [{
        "id" => "narrow_prop",
        "description" => "only declares crud, omits authorization",
        "risks" => { "crud" => "low" },
        "methods" => { "normal_test" => "passed" },
        "method_evidence" => { "normal_test" => ev.fetch("normal_test") }
      }]
    }
    report = P.verification_plan(narrow_registry, root: ROOT)
    assert_equal "gaps", report.fetch("status")
    assert report.dig("properties", 0, "review_required")
    assert_equal ["authorization"], report.dig("properties", 0, "missing_required_risk_dimensions")
    assert_equal 1, P.verification_ci(narrow_registry, root: ROOT, strict: true).fetch("exit_code")
  end

  def test_self_reported_rationales_cannot_approve_missing_methods
    risks = { "computation" => "high", "approval" => "high" }
    required = %w[normal_test pbt model_check theorem]
    property = {
      "id" => "untested", "description" => "No execution", "risks" => risks, "methods" => {},
      "allowed_gaps" => ["irrelevant", *required],
      "gap_rationale" => ["unrelated", *required.map { |m| "approved #{m}" }]
    }
    registry = { "properties" => [property] }
    [false, true].each do |strict|
      ci = P.verification_ci(registry, root: ROOT, strict: strict)
      assert_equal 1, ci.fetch("exit_code")
      assert_equal "failed", ci.fetch("status")
      assert_empty ci.fetch("declared_gaps")
    end
    row = P.verification_plan(registry, root: ROOT).fetch("properties").first
    assert row.fetch("review_required")
    assert_equal required, row.fetch("unapproved_gaps")
    assert_equal required.sort, row.fetch("unexpected_gaps").sort
    assert_equal required.to_h { |m| [m, "approved #{m}"] }, row.fetch("gap_rationale")
  end

  def test_u1_selects_supplemental_engines_per_property_and_requires_an_independent_oracle
    registry = {
      "properties" => [
        {
          "id" => "retry_safety", "description" => "Retries preserve the stored payload",
          "risks" => { "synchronization" => "high", "authorization" => "high" },
          "methods" => {}, "independent_expectations" => ["retry_oracle"]
        },
        {
          "id" => "simple_read", "description" => "A low-risk read",
          "risks" => { "crud" => "low" }, "methods" => {}
        }
      ]
    }
    report = P.verification_plan(registry, root: ROOT)
    retry_row = report.fetch("properties").first
    assert_equal %w[abstract_interpretation external_certificate fuzzing symbolic_execution],
                 retry_row.fetch("supplemental_methods").keys.sort
    assert_equal "not_run", retry_row.dig("supplemental_methods", "symbolic_execution", "status")
    assert_equal "gap", retry_row.fetch("status")
    assert_empty report.fetch("properties").last.fetch("supplemental_methods")

    # Claimed matching engine outputs are not live receipts; even a supplied
    # independent expectation cannot turn self-reported output into evidence.
    shared_bug = {
      "property_id" => "retry_safety", "expected" => "retry_is_idempotent",
      "observed" => "retry_adds_duplicate", "independent_expected" => "retry_is_idempotent",
      "oracle_id" => "retry_oracle"
    }
    registry.fetch("properties").first["independent_evaluations"] = {
      "abstract_interpretation" => shared_bug,
      "symbolic_execution" => shared_bug.merge("engine" => "symbolic_execution"),
      "fuzzing" => shared_bug.merge("engine" => "fuzzing")
    }
    report = P.verification_plan(registry, root: ROOT)
    retry_row = report.fetch("properties").first
    %w[abstract_interpretation symbolic_execution fuzzing].each do |engine|
      assert_equal "unverified", retry_row.dig("supplemental_methods", engine, "status")
      assert_match(/not a bound live engine/, retry_row.dig("supplemental_methods", engine, "rejection_reason"))
    end
    assert_equal "gaps", report.fetch("status")
  end

  def test_u1_external_certificate_is_per_property_and_serialized_claims_stay_unverified
    registry = {
      "properties" => [
        {
          "id" => "proof_relevant_property", "description" => "high risk computation needs a theorem",
          "risks" => { "computation" => "high" }, "methods" => {}
        },
        {
          "id" => "ordinary_read", "description" => "low risk read",
          "risks" => { "crud" => "low" }, "methods" => {}
        }
      ]
    }

    report = P.verification_plan(registry, root: ROOT)
    proof_row = report.fetch("properties").first
    assert_includes proof_row.fetch("required_methods"), "theorem"
    assert_equal "not_run", proof_row.dig("supplemental_methods", "external_certificate", "status")
    assert_empty report.fetch("properties").last.fetch("supplemental_methods")

    registry.fetch("properties").first["independent_evaluations"] = {
      "external_certificate" => {
        "property_id" => "proof_relevant_property", "status" => "passed",
        "certificate_sha256" => "a" * 64, "checked" => true
      }
    }
    claimed = P.verification_plan(registry, root: ROOT).fetch("properties").first
    assert_equal "unverified", claimed.dig("supplemental_methods", "external_certificate", "status")
    assert_match(/not a bound live engine/, claimed.dig("supplemental_methods", "external_certificate", "rejection_reason"))
  end

  def test_u1_rf33_live_certificate_checks_fixed_retry_and_conflict_theorems_without_closing_property
    expected_axiom_lines = P::RF33_REQUEST_CERTIFICATE_THEOREMS.map do |name|
      "'#{name}' depends on axioms: [#{P::RF33_REQUEST_CERTIFICATE_AXIOMS.join(', ')}]"
    end
    assert P.rf33_request_certificate_axiom_output_matches?(expected_axiom_lines.join("\n"), "")
    refute P.rf33_request_certificate_axiom_output_matches?(
      (expected_axiom_lines + ["'Rails.RequestCreation.retry_does_not_add_row' depends on axioms: [sorryAx]"]).join("\n"), ""
    )

    config = { "property" => P::RF33_REQUEST_CERTIFICATE_PROPERTY }
    registry = {
      "properties" => [{
        "id" => "rf33_request_creation_retry_conflict", "description" => "retry and payload conflict preserve requests",
        "risks" => { "computation" => "high" }, "methods" => {},
        "live_external_certificate" => config
      }]
    }
    report = P.verification_plan(registry, root: ROOT, allow_live_external_certificate: true)
    property = report.fetch("properties").first
    certificate = property.dig("supplemental_methods", "external_certificate", "live_result")
    assert_equal "observations_match", certificate.fetch("status"), certificate.inspect
    assert_equal P::RF33_REQUEST_CERTIFICATE_THEOREMS, certificate.fetch("theorem_names")
    assert_equal [
      "(create c id k s).1 = s ∧ (create c id k s).2 = .replayed",
      "(create c id k s).1 = s ∧ (create c id k s).2 = .conflict"
    ], certificate.fetch("theorem_contracts").map { |contract| contract.fetch("conclusion") }
    assert_equal P::RF33_REQUEST_CERTIFICATE_AXIOMS, certificate.fetch("allowed_axioms")
    assert_includes certificate.fetch("tool_version"), "Lean (version 4.36.0"
    assert_equal false, certificate.fetch("close_allowed")
    assert_equal false, certificate.fetch("normative_pass")
    assert_equal "gap", property.fetch("status")
    assert_equal 1, P.verification_ci(registry, root: ROOT, strict: true,
                                     allow_live_external_certificate: true).fetch("exit_code")

    unrelated = P.run_live_rf33_request_certificate(config,
                                                     property_id: "other_theorem_property", root: ROOT)
    assert_equal "unknown", unrelated.fetch("status")
    assert_equal "property_id_mismatch", unrelated.fetch("reason")

    Dir.mktmpdir do |dir|
      input = File.join(dir, "registry.json")
      File.write(input, JSON.generate(registry))
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "tools/verification_portfolio.rb", "plan", "--root", ROOT,
        "--input", input, "--live-external-certificate", chdir: ROOT
      )
      assert_equal 1, status.exitstatus, stderr
      cli_report = JSON.parse(stdout)
      assert_equal "observations_match",
                   cli_report.dig("properties", 0, "supplemental_methods", "external_certificate", "status")
      assert_equal 1, cli_report.dig("ci", "strict_exit_code")
    end

    assert_raises(P::InvalidPlan) do
      P.run_live_rf33_request_certificate(config.merge("path" => "test/untrusted.lean"),
                                           property_id: P::RF33_REQUEST_CERTIFICATE_PROPERTY_ID, root: ROOT)
    end
    Dir.mktmpdir do |dir|
      untrusted_root = P.run_live_rf33_request_certificate(config,
                                                           property_id: P::RF33_REQUEST_CERTIFICATE_PROPERTY_ID,
                                                           root: dir)
      assert_equal "unknown", untrusted_root.fetch("status")
      assert_equal "untrusted_project_root", untrusted_root.fetch("reason")
    end
  end

  def test_u1_rf33_live_certificate_rejects_a_changed_conclusion_in_lean
    source = <<~'LEAN'
      import Rails.RequestCreation
      open Examples.Authorization Rails.RequestCreation
      example (c : Config) (s : State) (id : Nat) (k : String) (r : RequestRow)
          (auth : authorizeLeave c.actor .request c.owner = true)
          (found : findByKey k s.rows = some r) (sameId : r.id = id)
          (sameDays : r.requestedDays = c.requestDays) :
          (create c id k s).1 = s ∧ (create c id k s).2 = .conflict :=
        retry_does_not_add_row c s id k r auth found sameId sameDays
    LEAN
    Tempfile.create(["rf33_changed_conclusion_", ".lean"], File.join(ROOT, "test")) do |file|
      file.write(source)
      file.flush
      relative = Pathname.new(file.path).relative_path_from(Pathname.new(ROOT)).to_s
      stdout, stderr, status = Open3.capture3("lake", "env", "lean", relative, chdir: ROOT)
      refute status.success?, stdout + stderr
      assert_match(/type mismatch|application type mismatch/i, stdout + stderr)
    end
  end

  def test_u1_abstract_interpretation_enumerates_expression_domain_and_keeps_independent_expectation
    config = { "property" => "integer_interval_v1", "expression" => "x * 2", "variable" => "x",
               "domain" => { "lower" => 1, "upper" => 3 }, "expected_interval" => { "lower" => 2, "upper" => 6 },
               "expectation_source" => "independent boundary review" }
    property = { "id" => "bounded_count", "description" => "count stays in configured range",
                 "risks" => { "computation" => "high" }, "methods" => {},
                 "live_abstract_interpretation" => config }
    registry = { "properties" => [property] }
    default = P.verification_plan(registry, root: ROOT)
    assert_equal "not_run", default.dig("properties", 0, "supplemental_methods", "abstract_interpretation", "status")

    report = P.verification_plan(registry, root: ROOT, allow_live_abstract_interpretation: true)
    result = report.dig("properties", 0, "supplemental_methods", "abstract_interpretation", "live_result")
    assert_equal "passed", result.fetch("status")
    assert_equal({ "lower" => 2, "upper" => 6 }, result.fetch("concrete_reachable_interval"))
    assert_equal({ "lower" => 2, "upper" => 6 }, result.fetch("abstract_interval"))
    assert_match(/\A[0-9a-f]{64}\z/, result.fetch("input_sha256"))
    assert_match(/\A[0-9a-f]{64}\z/, result.fetch("expression_sha256"))
    assert_equal 3, result.fetch("cases_executed")
    assert_equal "gaps", report.fetch("status")
    assert_equal 1, P.verification_ci(registry, root: ROOT, strict: true,
                                     allow_live_abstract_interpretation: true).fetch("exit_code")
  end

  def test_u1_abstract_interpretation_reports_inconclusive_for_unreachable_abstract_extrema
    config = { "property" => "integer_interval_v1", "expression" => "x - x", "variable" => "x",
               "domain" => { "lower" => 1, "upper" => 3 }, "expected_interval" => { "lower" => 0, "upper" => 0 },
               "expectation_source" => "independent boundary review" }
    registry = { "properties" => [{ "id" => "bounded_count", "description" => "count stays in configured range",
                                     "risks" => { "computation" => "high" }, "methods" => {},
                                     "live_abstract_interpretation" => config }] }
    report = P.verification_plan(registry, root: ROOT, allow_live_abstract_interpretation: true)
    result = report.dig("properties", 0, "supplemental_methods", "abstract_interpretation", "live_result")
    assert_equal "unknown", result.fetch("status")
    assert_equal({ "lower" => -2, "upper" => 2 }, result.fetch("abstract_interval"))
    assert_equal({ "lower" => 0, "upper" => 0 }, result.fetch("concrete_reachable_interval"))
    assert_equal %w[lower upper], result.fetch("unreachable_abstract_extrema")
    assert_empty result.fetch("missing_expected_extrema")
    assert result.fetch("domain_exhausted")
    assert_nil result.fetch("counterexample")
    assert_equal "gaps", report.fetch("status")
    assert_equal 1, P.verification_ci(registry, root: ROOT, strict: true,
                                     allow_live_abstract_interpretation: true).fetch("exit_code")
  end

  def test_u1_abstract_interpretation_rejects_forged_observed_outputs
    config = { "property" => "integer_interval_v1", "expression" => "x + 1", "variable" => "x",
               "domain" => { "lower" => 1, "upper" => 3 }, "input" => [1, 2, 3], "observed_outputs" => [4, 5, 6],
               "expected_interval" => { "lower" => 4, "upper" => 6 }, "expectation_source" => "self" }
    registry = { "properties" => [{ "id" => "bounded_count", "description" => "bounded", "risks" => { "computation" => "high" },
                                     "methods" => {}, "live_abstract_interpretation" => config }] }
    assert_raises(P::InvalidPlan) do
      P.verification_plan(registry, root: ROOT, allow_live_abstract_interpretation: true)
    end
  end

  def test_u1_symbolic_authorization_uses_z3_and_replays_sat_witness
    config = { "property" => "rf36_neutral_leave_approval_v1", "actor_ids" => [2, 7], "requester_ids" => [2] }
    registry = { "properties" => [{ "id" => "approval_identity", "description" => "approval identity boundary",
                                     "risks" => { "authorization" => "high" }, "methods" => {},
                                     "live_symbolic_execution" => config }] }
    report = P.verification_plan(registry, root: ROOT)
    assert_equal "not_run", report.dig("properties", 0, "supplemental_methods", "symbolic_execution", "status")
    report = P.verification_plan(registry, root: ROOT, allow_live_symbolic_execution: true)
    result = report.dig("properties", 0, "supplemental_methods", "symbolic_execution", "live_result")
    assert_equal "passed", result.fetch("status")
    assert_equal "unsat", result.fetch("solver_status")
    assert result.fetch("all_assignments_match_oracle")
    assert_match(/\A[0-9a-f]{64}\z/, result.fetch("implementation_sha256"))
    assert_equal 1, P.verification_ci(registry, root: ROOT, strict: true,
                                      allow_live_symbolic_execution: true).fetch("exit_code")
  end

  def test_u1_symbolic_authorization_unsat_is_exhaustively_cross_checked
    config = { "property" => "rf36_neutral_leave_approval_v1", "actor_ids" => [-5, 9], "requester_ids" => [-1, 2] }
    result = P.verification_plan({ "properties" => [{ "id" => "approval_identity", "description" => "same identity only",
      "risks" => { "approval" => "high" }, "methods" => {}, "live_symbolic_execution" => config }] }, root: ROOT,
      allow_live_symbolic_execution: true).dig("properties", 0, "supplemental_methods", "symbolic_execution", "live_result")
    assert_equal "passed", result.fetch("status")
    assert_equal "unsat", result.fetch("solver_status")
    assert_equal 4, result.fetch("assignments_checked")
    assert result.fetch("exhaustive_cross_check")
  end

  def test_u1_symbolic_authorization_shared_ids_do_not_count_as_disagreement
    config = { "property" => "rf36_neutral_leave_approval_v1", "actor_ids" => [2], "requester_ids" => [2] }
    result = P.run_live_authorization_symbolic(config, root: ROOT)
    assert_equal "passed", result.fetch("status")
    assert_equal "unsat", result.fetch("solver_status")
    assert_equal 1, result.fetch("assignments_checked")
  end

  def test_u1_symbolic_authorization_replays_actual_mutated_fixture_in_subprocess
    Dir.mktmpdir do |dir|
      path = File.join(dir, P::LIVE_AUTHORIZATION_SOURCE)
      FileUtils.mkdir_p(File.dirname(path))
      original = File.binread(File.join(ROOT, P::LIVE_AUTHORIZATION_SOURCE))
      File.binwrite(path, original.sub("return false if actor_id == requester_id", "return false if actor_id != requester_id"))
      FileUtils.mkdir_p(File.join(dir, "lib/rails_formal"))
      FileUtils.cp_r(Dir.glob(File.join(ROOT, "lib/rails_formal/*")), File.join(dir, "lib/rails_formal"))
      library_path = File.join(dir, "lib/rails_formal/verification_portfolio.rb")
      script = <<~'RUBY'
        require ARGV.fetch(0)
        config = { "property" => "rf36_neutral_leave_approval_v1", "actor_ids" => [-2], "requester_ids" => [1] }
        puts JSON.generate(RailsFormal::VerificationPortfolio.run_live_authorization_symbolic(config, root: ARGV.fetch(1)))
      RUBY
      out, err, status = Open3.capture3(RbConfig.ruby, "-e", script, library_path, dir)
      assert status.success?, err
      result = JSON.parse(out)
      assert_equal "counterexample", result.fetch("status"), result.inspect
      assert_equal "sat", result.fetch("solver_status")
      assert_equal(-2, result.dig("witness", "actor_id"))
      assert_equal true, result.dig("witness", "replayed_against_implementation")
      assert_equal false, result.dig("witness", "implementation_approved")
      assert_equal true, result.dig("witness", "oracle_approved")
      assert_equal false, result.dig("witness", "independent_oracle_denied")
    end
  end

  def test_u1_symbolic_authorization_rejects_malformed_model_and_false_unsat
    config = { "property" => "rf36_neutral_leave_approval_v1", "actor_ids" => [2], "requester_ids" => [2] }
    original_bin = ENV["Z3_BIN"]
    ENV["Z3_BIN"] = "test-stub-z3"
    original_capture3 = Open3.method(:capture3)
    [
      "sat\n((actor 2) (requester 2) (ruby_truth true))\n",
      "sat\n((actor 2) (requester 2) (ruby_truth false))\ntrailing garbage\n"
    ].each do |solver_output|
      solver_stub = lambda do |*args, **kwargs|
        if args.first == ENV.fetch("Z3_BIN")
          output = kwargs.fetch(:stdin_data).include?("(get-value") ? solver_output : "sat\n"
          [output, "", Struct.new(:success?, :exitstatus).new(true, 0)]
        else
          original_capture3.call(*args, **kwargs)
        end
      end
      with_capture3_stub(solver_stub) do
        result = P.run_live_authorization_symbolic(config, root: ROOT)
        assert_equal "unknown", result.fetch("status")
        assert_equal "invalid_solver_model", result.fetch("reason") if solver_output.include?("trailing garbage")
        assert_equal "spurious_or_unreplayed_sat", result.fetch("reason") unless solver_output.include?("trailing garbage")
      end
    end

    Dir.mktmpdir do |dir|
      path = File.join(dir, P::LIVE_AUTHORIZATION_SOURCE)
      FileUtils.mkdir_p(File.dirname(path))
      original = File.binread(File.join(ROOT, P::LIVE_AUTHORIZATION_SOURCE))
      File.binwrite(path, original.sub("return false if actor_id == requester_id", "return true if actor_id == requester_id"))
      FileUtils.mkdir_p(File.join(dir, "lib/rails_formal"))
      FileUtils.cp_r(Dir.glob(File.join(ROOT, "lib/rails_formal/*")), File.join(dir, "lib/rails_formal"))
      library_path = File.join(dir, "lib/rails_formal/verification_portfolio.rb")
      script = <<~'RUBY'
        require ARGV.fetch(0)
        P = RailsFormal::VerificationPortfolio
        original = Open3.method(:capture3)
        stub = lambda do |*args, **kwargs|
          if args.first == ENV.fetch("Z3_BIN")
            ["unsat\n", "", Struct.new(:success?, :exitstatus).new(true, 0)]
          else
            original.call(*args, **kwargs)
          end
        end
        Open3.define_singleton_method(:capture3, &stub)
        config = { "property" => "rf36_neutral_leave_approval_v1", "actor_ids" => [2], "requester_ids" => [2] }
        puts JSON.generate(P.run_live_authorization_symbolic(config, root: ARGV.fetch(1)))
      RUBY
      out, err, status = Open3.capture3({ "Z3_BIN" => "test-stub-z3" }, RbConfig.ruby, "-e", script, library_path, dir)
      assert status.success?, err
      false_unsat = JSON.parse(out)
      assert_equal "counterexample", false_unsat.fetch("status")
      assert_equal "exhaustive_oracle_mismatch", false_unsat.fetch("reason")
      assert_equal 2, false_unsat.dig("witness", "actor_id")
      assert_equal true, false_unsat.dig("witness", "implementation_approved")
      assert_equal false, false_unsat.dig("witness", "oracle_approved")
    end
  ensure
    original_bin.nil? ? ENV.delete("Z3_BIN") : ENV["Z3_BIN"] = original_bin
  end

  # Minitest's stub helper is not available in every supported Ruby/minitest
  # combination. Replace only Open3's solver boundary and restore its method.
  def with_capture3_stub(stub)
    singleton = Open3.singleton_class
    original = singleton.instance_method(:capture3)
    Open3.define_singleton_method(:capture3, &stub)
    yield
  ensure
    singleton.define_method(:capture3, original) if original
  end

  def test_u1_symbolic_authorization_rejects_malformed_config_and_unknown_registry_keys
    config = { "property" => "rf36_neutral_leave_approval_v1", "actor_ids" => [2], "requester_ids" => [2] }
    assert_raises(P::InvalidPlan) { P.run_live_authorization_symbolic(config.merge("extra" => true), root: ROOT) }
    assert_raises(P::InvalidPlan) { P.run_live_authorization_symbolic(config.merge("actor_ids" => [2, "bad"]), root: ROOT) }
    assert_raises(P::InvalidPlan) { P.run_live_authorization_symbolic(config.merge("requester_ids" => []), root: ROOT) }
  end

  def test_u1_symbolic_authorization_detects_real_policy_mutant_by_digest
    Dir.mktmpdir do |dir|
      FileUtils.mkdir_p(File.join(dir, "test/fixtures/rf36"))
      File.write(File.join(dir, "test/fixtures/rf36/neutral_policy.rb"), "# wrong implementation\n")
      config = { "property" => "rf36_neutral_leave_approval_v1", "actor_ids" => [2], "requester_ids" => [1] }
      result = P.run_live_authorization_symbolic(config, root: dir)
      assert_equal "unknown", result.fetch("status")
      assert_equal "source_digest_mismatch", result.fetch("reason")
    end
  end

  def test_u1_abstract_interpretation_reports_missing_expected_extremum_after_domain_exhaustion
    config = { "property" => "integer_interval_v1", "expression" => "x - x", "variable" => "x",
               "domain" => { "lower" => 1, "upper" => 3 }, "expected_interval" => { "lower" => -1, "upper" => 0 },
               "expectation_source" => "independent boundary review" }
    registry = { "properties" => [{ "id" => "bounded_count", "description" => "bounded", "risks" => { "computation" => "high" },
                                     "methods" => {}, "live_abstract_interpretation" => config }] }
    result = P.verification_plan(registry, root: ROOT, allow_live_abstract_interpretation: true)
      .dig("properties", 0, "supplemental_methods", "abstract_interpretation", "live_result")
    assert_equal "unknown", result.fetch("status")
    assert_equal ["lower"], result.fetch("missing_expected_extrema")
    assert result.fetch("domain_exhausted")
    assert_nil result.fetch("counterexample")
  end

  def test_u1_abstract_interpretation_rejects_unsupported_syntax_and_parse_errors
    ["x / 2", "x +"].each do |expression|
      config = { "property" => "integer_interval_v1", "expression" => expression, "variable" => "x",
                 "domain" => { "lower" => 1, "upper" => 3 }, "expected_interval" => { "lower" => 0, "upper" => 3 },
                 "expectation_source" => "independent boundary review" }
      registry = { "properties" => [{ "id" => "bounded_count", "description" => "bounded", "risks" => { "computation" => "high" },
                                       "methods" => {}, "live_abstract_interpretation" => config }] }
      assert_raises(P::InvalidPlan) do
        P.verification_plan(registry, root: ROOT, allow_live_abstract_interpretation: true)
      end
    end
  end

  def test_u1_live_ruby_fuzz_detects_shared_threshold_mutants_and_accepts_controls
    Dir.mktmpdir do |dir|
      mutants = {
        "strict" => "value > threshold",
        "offset" => "value >= threshold + 1"
      }
      mutants.each do |name, expression|
        path = File.join(dir, "#{name}.rb")
        File.write(path, "module Policy; def self.threshold_accepts?(value:, threshold:); #{expression}; end; end\n")
        config = live_fuzz_config(path, dir, seed: 33, trials: 12)
        result = P.run_live_ruby_fuzz(config, root: dir)
        assert_equal "counterexample", result.fetch("status"), name
        assert_equal({ "value" => 0, "threshold" => 0, "expected" => true, "observed" => false }, result.fetch("counterexample"), name)
        assert_equal Digest::SHA256.file(path).hexdigest, result.fetch("source_sha256")
        assert_equal 12, result.fetch("cases_executed")
      end

      path = File.join(dir, "correct.rb")
      File.write(path, "module Policy; def self.threshold_accepts?(value:, threshold:); value >= threshold; end; end\n")
      result = P.run_live_ruby_fuzz(live_fuzz_config(path, dir, seed: 33, trials: 12), root: dir)
      assert_equal "passed", result.fetch("status")
      assert_equal 0, result.fetch("failures")
    end
  end

  def test_u1_live_fuzz_requires_isolated_replay_of_minimized_candidate
    Dir.mktmpdir do |dir|
      path = File.join(dir, "stateful.rb")
      File.write(path, "module Policy; def self.threshold_accepts?(value:, threshold:); $policy_calls ||= 0; $policy_calls += 1; expected = value >= threshold; $policy_calls == 2 ? !expected : expected; end; end\n")
      config = live_fuzz_config(path, dir, seed: 33, trials: 12)
      config["domain"]["value"] = { "min" => 1, "max" => 8 }
      config["domain"]["threshold"] = { "min" => 0, "max" => 0 }
      random = Random.new(config.fetch("seed"))
      random.rand(1..8)
      random.rand(0..0)
      second_value = random.rand(1..8)
      assert_operator second_value, :>=, 2

      result = P.run_live_ruby_fuzz(config, root: dir)
      assert_equal "unverified", result.fetch("status")
      assert_equal "minimized candidate did not reproduce in isolation", result.fetch("reason")
      refute result.key?("counterexample")
      assert_equal second_value, result.dig("minimization", "candidates")
      assert_equal "non_reproducible", result.dig("minimization", "replay_status")
    end
  end

  def test_u1_live_fuzz_stateful_shrink_without_second_candidate_mismatch
    Dir.mktmpdir do |dir|
      path = File.join(dir, "stateful.rb")
      File.write(path, "module Policy; def self.threshold_accepts?(value:, threshold:); $policy_calls ||= 0; $policy_calls += 1; expected = value >= threshold; $policy_calls == 2 ? !expected : expected; end; end\n")
      seed = 3
      config = live_fuzz_config(path, dir, seed: seed, trials: 12)
      config["domain"]["value"] = { "min" => 1, "max" => 8 }
      config["domain"]["threshold"] = { "min" => 0, "max" => 0 }
      random = Random.new(seed)
      random.rand(1..8)
      random.rand(0..0)
      second_value = random.rand(1..8)
      assert_equal 1, second_value

      result = P.run_live_ruby_fuzz(config, root: dir)
      assert_equal "unverified", result.fetch("status")
      assert_equal "minimized candidate did not reproduce in isolation", result.fetch("reason")
      refute result.key?("counterexample")
      assert_equal 1, result.dig("minimization", "candidates")
      assert_equal "non_reproducible", result.dig("minimization", "replay_status")
    end
  end

  def test_u1_live_fuzz_reports_reproduced_nontrivial_minimum_with_fixed_threshold
    Dir.mktmpdir do |dir|
      path = File.join(dir, "policy.rb")
      File.write(path, "module Policy; def self.threshold_accepts?(value:, threshold:); value >= threshold && value != 2; end; end\n")
      config = live_fuzz_config(path, dir, seed: 33, trials: 12)
      config["domain"]["value"] = { "min" => 0, "max" => 8 }
      config["domain"]["threshold"] = { "min" => 0, "max" => 0 }
      result = P.run_live_ruby_fuzz(config, root: dir)
      assert_equal "counterexample", result.fetch("status")
      assert_equal({ "value" => 2, "threshold" => 0, "expected" => true, "observed" => false }, result.fetch("counterexample"))
      assert_equal 0, result.dig("minimization", "threshold_fixed")
      assert_equal "reproduced", result.dig("minimization", "replay_status")
    end
  end

  def test_u1_live_ruby_fuzz_binds_source_changes_and_times_out
    Dir.mktmpdir do |dir|
      path = File.join(dir, "policy.rb")
      File.write(path, "module Policy; def self.threshold_accepts?(value:, threshold:); value >= threshold; end; end\n")
      config = live_fuzz_config(path, dir, seed: 7, trials: 2)
      File.write(path, "module Policy; def self.threshold_accepts?(value:, threshold:); true; end; end\n")
      stale = P.run_live_ruby_fuzz(config, root: dir)
      assert_equal "stale", stale.fetch("status")
      assert_match(/digest mismatch/, stale.fetch("reason"))

      File.write(path, "module Policy; def self.threshold_accepts?(value:, threshold:); sleep 2; true; end; end\n")
      config["source_sha256"] = Digest::SHA256.file(path).hexdigest
      config["timeout_seconds"] = 0.05
      timed = P.run_live_ruby_fuzz(config, root: dir)
      assert_equal "timeout", timed.fetch("status")
    end
  end

  def test_u1_live_fuzz_opt_in_remains_supplemental_and_does_not_upgrade_strict_status
    Dir.mktmpdir do |dir|
      root = File.join(dir, "trusted")
      FileUtils.mkdir_p(root)
      marker = File.join(dir, "executed")
      path = File.join(root, "policy.rb")
      File.write(path, "File.write(#{marker.inspect}, 'ran'); module Policy; def self.threshold_accepts?(value:, threshold:); value > threshold; end; end\n")
      property = {
        "id" => "threshold", "description" => "Threshold policy", "risks" => { "computation" => "high" },
        "methods" => {}, "live_fuzzing_root" => dir,
        "live_fuzzing" => live_fuzz_config(path, root, seed: 11, trials: 4)
      }
      row = P.verification_plan({ "properties" => [property] }, root: dir).fetch("properties").first
      assert_equal "not_run", row.dig("supplemental_methods", "fuzzing", "status")
      refute File.exist?(marker), "serialized fuzz settings must not execute in normal plan generation"

      normal_ci = P.verification_ci({ "properties" => [property] }, root: dir, strict: true)
      assert_equal 1, normal_ci.fetch("exit_code")
      assert_equal "not_run", P.verification_plan({ "properties" => [property] }, root: dir,
                                                    allow_live_fuzzing: true).dig("properties", 0,
                                                    "supplemental_methods", "fuzzing", "status")
      refute File.exist?(marker), "opt-in without a caller root must not execute"

      trusted = P.verification_plan({ "properties" => [property] }, root: dir,
                                    allow_live_fuzzing: true, live_fuzzing_root: root)
      assert_equal "counterexample", trusted.dig("properties", 0, "supplemental_methods", "fuzzing", "live_result", "status")
      assert File.file?(marker), "trusted caller opt-in should execute the supplied source"
      refute_equal "#{dir}/policy.rb", trusted.dig("properties", 0, "supplemental_methods", "fuzzing", "live_result", "replay", "source")
      assert_equal "not_run", row.dig("methods", "pbt")
      assert_equal "gap", row.fetch("status")
      assert_equal 1, P.verification_ci({ "properties" => [property] }, root: dir, strict: true,
                                        allow_live_fuzzing: true, live_fuzzing_root: root).fetch("exit_code")
    end
  end

  def test_u1_live_fuzz_rejects_symlink_escape_after_realpath
    Dir.mktmpdir do |dir|
      trusted = File.join(dir, "trusted")
      outside = File.join(dir, "outside")
      FileUtils.mkdir_p([trusted, outside])
      trusted_real = File.realpath(trusted)
      outside_real = File.realpath(outside)
      assert_raises(P::InvalidPlan) do
        P.validate_live_fuzz_source_root!(trusted_real, File.join(outside_real, "policy.rb"))
      end
    end
  end

  def live_fuzz_config(path, root, seed:, trials:)
    {
      "source" => Pathname.new(path).relative_path_from(Pathname.new(root)).to_s,
      "source_sha256" => Digest::SHA256.file(path).hexdigest,
      "property" => "threshold_accepts_v1", "module" => "Policy",
      "domain" => { "value" => { "min" => 0, "max" => 8 }, "threshold" => { "min" => 0, "max" => 8 } },
      "seed" => seed, "trials" => trials
    }
  end

  def test_method_specific_rejections_zero_trials_sorry_axiom_skips_and_unapproved_gaps
    ev = valid_four_method_evidence(prop_id: "p1")

    # 1. PBT with accepted == 0 (vacuous)
    ev_vacuous_pbt = Marshal.load(Marshal.dump(ev))
    ev_vacuous_pbt["pbt"]["accepted"] = 0

    # 2. Theorem with sorryAx
    ev_sorry = Marshal.load(Marshal.dump(ev))
    ev_sorry["theorem"]["axioms"] = %w[propext sorryAx]

    # 3. Normal test with skips > 0
    ev_skip = Marshal.load(Marshal.dump(ev))
    ev_skip["normal_test"]["skips"] = 1

    [
      ["pbt", ev_vacuous_pbt, /accepted/],
      ["theorem", ev_sorry, /disallowed axioms/],
      ["normal_test", ev_skip, /skips/]
    ].each do |method, bad_ev, pattern|
      reg = {
        "properties" => [{
          "id" => "p1",
          "description" => "full high-risk property",
          "risks" => { "authorization" => "high" },
          "methods" => { "normal_test" => "passed", "pbt" => "passed", "model_check" => "passed", "theorem" => "passed" },
          "method_evidence" => bad_ev
        }]
      }
      report = P.verification_plan(reg, root: ROOT)
      assert_equal "unverified", report.dig("properties", 0, "methods", method)
      assert_match(pattern, report.dig("properties", 0, "method_results", method, "rejection_reasons").join("; "))
    end

    # 4. Unapproved allowed_gaps (missing rationale) becomes unexpected gap
    unapproved_gap = {
      "properties" => [{
        "id" => "p1",
        "description" => "gap without rationale",
        "risks" => { "isolation" => "high" },
        "methods" => { "normal_test" => "passed" },
        "method_evidence" => { "normal_test" => ev.fetch("normal_test") },
        "allowed_gaps" => ["model_check"],
        "gap_rationale" => [""]
      }]
    }
    report = P.verification_plan(unapproved_gap, root: ROOT)
    assert_equal "gaps", report.fetch("status")
    assert_equal ["model_check"], report.dig("properties", 0, "unapproved_gaps")
    assert_equal %w[normal_test model_check], report.dig("properties", 0, "unexpected_gaps")
  end

  def test_fabricated_four_method_plan_cannot_pass_strict_evaluation
    ev = valid_four_method_evidence(prop_id: "auth_balance")
    registry = {
      "properties" => [{
        "id" => "auth_balance",
        "description" => "authorized leave balance update",
        "risks" => { "authorization" => "high", "computation" => "high" },
        "methods" => { "normal_test" => "passed", "pbt" => "passed", "model_check" => "passed", "theorem" => "passed" },
        "method_evidence" => ev
      }]
    }

    # Declaration stage does not assert any execution pass
    decl = P.declare_verification_plan(registry)
    assert_equal "rails_formal_verification_plan_declaration", decl.fetch("kind")
    assert_equal %w[model_check normal_test pbt theorem], decl.dig("properties", 0, "required_methods").sort

    report = P.verification_plan(registry, root: ROOT)
    assert_equal "gaps", report.fetch("status")
    decl.dig("properties", 0, "required_methods").each do |method|
      result = report.dig("properties", 0, "method_results", method)
      assert_equal "unverified", result.fetch("status")
      assert_includes result.fetch("rejection_reasons"), "missing bound live execution"
    end
    assert_equal 1, P.verification_ci(registry, root: ROOT, strict: true).fetch("exit_code")
  end

  def test_lake_files_invalidate_live_request_evidence
    # Load the runner from a disposable copy so its ROOT and the files we
    # change agree. The parent checkout supplies only the Git revision.
    configs = %w[lakefile.toml lake-manifest.json vendor/ruby-lean/ruby-lean/lakefile.toml
                 vendor/ruby-lean/ruby-lean/lake-manifest.json]
    paths = configs + %w[lean-toolchain Rails/RequestCreation.lean Examples/Authorization.lean
                         Examples/PaidLeave.lean lib/rails_formal/rf33_independent_contract.rb
                         lib/rails_formal tools/*.rb rails_example
                         test/rf33_request_contract.lean test/rf33_request_replay_test.rb]
    files, status = Open3.capture2("git", "ls-files", "-z", "--", *paths, chdir: ROOT)
    assert status.success?
    Dir.mktmpdir("rf33-lake-", ROOT) do |dir|
      files.split("\0").each do |path|
        target = File.join(dir, path)
        FileUtils.mkdir_p(File.dirname(target))
        FileUtils.cp(File.join(ROOT, path), target)
      end
      script = <<~'RUBY'
        require_relative "lib/rails_formal/request_portfolio"
        portfolio = RailsFormal::VerificationPortfolio
        registry = portfolio.run_request_portfolio
        check = -> { portfolio.verification_ci(registry, strict: true).fetch("exit_code") }
        results = { "baseline" => check.call }
        oracle_path = "lib/rails_formal/rf33_independent_contract.rb"
        oracle = File.binread(oracle_path)
        File.binwrite(oracle_path, oracle + "\n# input digest mutation\n")
        results["independent_checker_changed"] = check.call
        File.binwrite(oracle_path, oracle)
        results["independent_checker_restored"] = check.call
        ARGV.each do |path|
          bytes = File.binread(path)
          File.binwrite(path, "invalid Lake input\n")
          changed = check.call
          File.delete(path)
          missing = check.call
          File.binwrite(path, bytes)
          results[path] = [changed, missing, check.call]
        end
        puts JSON.generate(results)
      RUBY
      out, err, code = Open3.capture3(RbConfig.ruby, "-e", script, *configs, chdir: dir)
      assert code.success?, err
      observed = JSON.parse(out)
      assert_equal 0, observed.fetch("baseline")
      assert_equal 1, observed.fetch("independent_checker_changed")
      assert_equal 0, observed.fetch("independent_checker_restored")
      assert_equal configs.to_h { |path| [path, [1, 1, 0]] }, observed.except("baseline")
        .except("independent_checker_changed", "independent_checker_restored")
    end
  end

  # Project only the repository-owned live sample. Never splice commands, paths or
  # arbitrary submitted text into the Lean program.
  def lean_request_record(row)
    kind = row.fetch("method_kind")
    assert_equal "request_idempotency", row.fetch("property_id")
    assert_equal "passed", row.fetch("result")
    hashes = row.fetch_values("spec_sha256", "subject_sha256", "artifact_sha256") + [sha_of(row.fetch("path"))]
    hashes.each { |hash| assert_match(/\A[0-9a-f]{64}\z/, hash) }
    counts = lambda do |*keys|
      values = row.fetch_values(*keys)
      assert values.all? { |v| v.is_a?(Integer) && v >= 0 }
      values.join(" ")
    end
    metrics = case kind
              when "normal_test"
                cmd = row.fetch("argv").include?(row.fetch("test_name")) && row.fetch("exit_code").zero?
                ".normalTest #{counts.call("runs", "assertions", "failures", "errors", "skips")} #{cmd}"
              when "pbt"
                ".pbt #{counts.call("trials", "accepted", "failures")} #{row.fetch("seed").is_a?(Integer)}"
              when "model_check"
                done = row.fetch("execution_status") == "completed"
                bound = row.fetch("model_sha256") == hashes.last
                ".modelCheck #{counts.call("states_explored")} #{done} #{bound}"
              when "theorem"
                clean = (row.fetch("axioms") - P::ALLOWED_LEAN_AXIOMS).empty?
                verified = row.fetch("lean_verified").equal?(true) && row.fetch("exit_code").zero?
                bound = Digest::SHA256.hexdigest(row.fetch("statement")) == row.fetch("statement_sha256") &&
                        row.fetch("statement_sha256") == hashes.last
                ".theoremProof #{clean} #{verified} #{bound}"
              when "contract_test"
                ".contractTest #{counts.call("cases_executed", "failures")}"
              when "differential"
                ".differential #{counts.call("cases_executed", "disagreements")}"
              else
                flunk "unexpected method"
              end
    %Q{⟨"request_idempotency", #{hashes.map(&:inspect).join(", ")}, .#{kind}, .passed, #{metrics}⟩}
  end

  def compare_live_closure(registry, required)
    property = registry.fetch("properties").first
    records = property.fetch("method_evidence")
    changes = { "normal_test" => ["skips", 1], "pbt" => ["accepted", 0],
                "model_check" => ["states_explored", 0], "theorem" => ["lean_verified", false],
                "contract_test" => ["cases_executed", 0], "differential" => ["disagreements", 1] }
    assert_equal %w[contract_test differential model_check normal_test pbt], required.sort
    methods = required + ["theorem"]
    assert_equal methods.sort, records.keys.sort
    spec, subject = property.fetch_values("spec_sha256", "subject_sha256")
    [spec, subject].each { |hash| assert_match(/\A[0-9a-f]{64}\z/, hash) }
    lean = File.read(File.join(ROOT, "Rails/VerificationPortfolio.lean"), encoding: "UTF-8")
    lean << "\nopen Rails.VerificationPortfolio\n"
    lean << %Q{def requestPlan : PropertyPlan := ⟨"request_idempotency", "#{spec}", "#{subject}", }
    lean << "[#{required.map { |m| ".#{m}" }.join(", ")}], []⟩\n"
    lean << "def proofPlan : PropertyPlan := { requestPlan with requiredMethods := .theorem :: requestPlan.requiredMethods }\n"
    names = methods.map.with_index do |method, index|
      assert_equal method, records.fetch(method).fetch("method_kind")
      lean << "def receipt#{index} : TypedEvidence := #{lean_request_record(records.fetch(method))}\n"
      "receipt#{index}"
    end
    decision = ->(plan, rows, expected) do
      lean << "example : strictClosurePassed [#{plan}] [#{rows.join(", ")}] = #{expected} := by decide\n"
    end
    decision.call("requestPlan", names, true)
    decision.call("proofPlan", names, true)
    methods.each_with_index do |method, index|
      key, value = changes.fetch(method)
      row = records.fetch(method)
      old = row.fetch(key)
      begin
        row[key] = value
        plan = P.verification_plan(registry, root: ROOT)
        result = plan.fetch("properties").first.fetch("method_results").fetch(method)
        refute result.fetch("evidence_valid")
        assert result.fetch("rejection_reasons").any? { |reason| reason.include?(key) }, result.inspect
        # Ruby also binds the entire live registry, including optional evidence.
        assert_equal 1, P.verification_ci(registry, root: ROOT, strict: true).fetch("exit_code")
        altered = names.dup
        altered[index] = lean_request_record(row)
        decision.call("requestPlan", altered, !required.include?(method))
        decision.call("proofPlan", altered, false)
      ensure
        row[key] = old
      end
    end
    assert_equal 0, P.verification_ci(registry, root: ROOT, strict: true).fetch("exit_code")
    Dir.mktmpdir do |dir|
      path = File.join(dir, "LiveClosure.lean")
      File.binwrite(path, lean)
      out, status = Open3.capture2e("lake", "env", "lean", path, chdir: ROOT)
      assert status.success?, out
      refute_includes out, "sorry"
    end
  end

  def test_request_runner_rejects_contradictory_test_results
    require_relative "../lib/rails_formal/request_portfolio"
    runner = P.const_get(:RequestRunner).new
    success = "1 runs, 4 assertions, 0 failures, 0 errors, 0 skips\n"
    failure = success.sub("0 failures", "1 failures")
    log = success.dup
    runner.define_singleton_method(:run) { |*| [log, {}] }
    assert_equal 4, runner.send(:run_test, "sample", {}).fetch("assertions")
    [failure + success, success + failure, success * 2, success.sub("0 skips", "1 skips")].each do |output|
      log.replace(output)
      assert_raises(P::InvalidPlan) { runner.send(:run_test, "sample", {}) }
    end
  end

  def test_filtered_request_contract_cannot_publish_a_receipt
    Dir.mktmpdir do |dir|
      receipt = File.join(dir, "contract.json")
      env = { "SPEC_OPTS" => '--example "keeps omitted keys optional"', "RF33_CONTRACT_RESULTS" => receipt }
      log, status = Open3.capture2e(env, RbConfig.ruby, "test/rf33_request_replay_test.rb",
                                   "--name", "test_json_key_adapter_contract", "--seed", "33", chdir: ROOT)
      assert_equal 1, status.exitstatus, log
      assert_includes log, "Expected: [15, 0, 0, 0]"
      assert_includes log, "Actual: [1, 0, 0, 0]"
      refute File.exist?(receipt)
    end
  end

  def test_request_replay_timeout_override_is_bounded_for_outer_runner
    require_relative "../lib/rails_formal/request_portfolio"
    runner = P.const_get(:RequestRunner).new
    timeout = ->(raw) { runner.send(:replay_timeout_seconds, raw) }
    assert_equal 240, timeout.call(nil)
    assert_equal 90, timeout.call("90")
    assert_equal 480, timeout.call("480")
    assert_equal 600, timeout.call("600")
    ["", "89", "601", "90.0", "slow"].each do |value|
      assert_raises(P::InvalidPlan) { timeout.call(value) }
    end
  end

  def test_live_request_run_is_bound_to_executed_inputs
    require_relative "../lib/rails_formal/request_portfolio"
    registry = P.run_request_portfolio
    report = P.verification_plan(registry, root: ROOT)
    compare_live_closure(registry, report.dig("properties", 0, "required_methods"))
    saved = JSON.parse(JSON.generate(registry))
    assert_equal 1, P.verification_ci(saved, root: ROOT, strict: true).fetch("exit_code")
    Dir.mktmpdir do |dir|
      assert_equal 1, P.verification_ci(registry, root: dir, strict: true).fetch("exit_code")
    end
    assert_equal "complete", report.fetch("status")
    assert_empty report.fetch("gaps")
    assert_equal %w[contract_test differential normal_test pbt], report.dig("properties", 0, "guarantee_breakdown", "implementation", "passed").sort
    assert_equal %w[model_check], report.dig("properties", 0, "guarantee_breakdown", "model_or_formal", "passed").sort

    assert_equal "passed", report.dig("properties", 0, "methods", "theorem")
    ci = P.verification_ci(registry, root: ROOT, strict: true)
    assert_equal "passed", ci.fetch("status")
    assert_equal 0, ci.fetch("exit_code")

    property = registry.fetch("properties").first
    ev = property.fetch("method_evidence")
    ev.each_value do |item|
      payload = item.reject { |key, _| key == "evidence_sha256" }
      assert_equal Digest::SHA256.hexdigest(JSON.generate(payload)), item.fetch("evidence_sha256")
      assert_equal sha_of("test/rf33_request_contract.lean"), item.fetch("spec_sha256")
      assert_equal sha_of("rails_example/app/controllers/rails_leave_requests_controller.rb"), item.fetch("subject_sha256")
      assert_equal sha_of("rails_example/Gemfile.lock"), item.fetch("dependencies_sha256")
      assert_equal sha_of("rails_example/spec/request_idempotency_property_spec.rb"), item.fetch("generator_sha256")
      assert_equal sha_of("rails_example/quint/request_retries.qnt"), item.fetch("model_sha256")
      refute_empty item.fetch("tool_version")
      assert_equal 33, item.dig("input_scope", "seed")
    end
    assert_match(/Lean/, ev.dig("theorem", "tool_version"))
    assert_includes ev.dig("normal_test", "commands", 0, "argv"), "--example"
    assert_includes ev.dig("pbt", "commands", 0, "argv"), "spec/request_idempotency_property_spec.rb"
    assert_includes ev.dig("model_check", "commands", 1, "argv"), "--max-steps=160"
    ev.fetch("pbt").fetch("commands").each do |cmd|
      refute_empty cmd.fetch("version")
      argv = cmd.fetch("argv")
      argv << "--unexecuted"
      assert_equal 1, P.verification_ci(registry, root: ROOT, strict: true).fetch("exit_code")
      argv.pop
    end
    original_hash = ev.fetch("normal_test").fetch("dependencies_sha256")
    ev.fetch("normal_test")["dependencies_sha256"] = "0" * 64
    assert_equal 1, P.verification_ci(registry, root: ROOT, strict: true).fetch("exit_code")
    ev.fetch("normal_test")["dependencies_sha256"] = original_hash
    assert_equal 0, P.verification_ci(registry, root: ROOT, strict: true).fetch("exit_code")
    adapter = ev.fetch("contract_test")
    assert_equal 15, adapter.fetch("cases_executed")
    assert_equal 15, adapter.fetch("examples").map { |e| e.fetch("id") }.uniq.size
    assert_includes adapter.dig("commands", 0, "argv"), "spec/request_key_json_spec.rb"
    assert_equal sha_of("rails_example/spec/request_key_json_spec.rb"), adapter.fetch("artifact_sha256")
    assert_match(/\A[0-9a-f]{64}\z/, adapter.fetch("report_sha256"))
    refute_equal adapter.fetch("execution_id"), ev.dig("normal_test", "execution_id")
    assert_equal 32, ev.dig("pbt", "accepted")
    assert_equal 160, ev.dig("differential", "cases_executed")
    assert_equal ev.dig("pbt", "rails_trace_sha256"), ev.dig("differential", "rails_trace_sha256")
    assert_equal ev.dig("model_check", "quint_states_sha256"), ev.dig("differential", "quint_states_sha256")
    %w[pbt model_check differential].each do |method|
      observation = ev.dig(method, "independent_observation")
      assert_equal "observations_match", observation.fetch("status")
      assert_equal 160, observation.fetch("calls")
      assert_equal false, observation.fetch("close_allowed")
      assert_equal false, observation.fetch("attestation")
    end
    original = ev.fetch("normal_test")
    ev["normal_test"] = ev.fetch("pbt")
    assert_equal 1, P.verification_ci(registry, root: ROOT, strict: true).fetch("exit_code")
    ev["normal_test"] = original
    assert_equal 0, P.verification_ci(registry, root: ROOT, strict: true).fetch("exit_code")
    proof = property.dig("method_evidence", "theorem")
    assert_equal Digest::SHA256.hexdigest(proof.fetch("statement")), proof.fetch("statement_sha256")
    proof["statement_sha256"] = "0" * 64
    assert_equal 1, P.verification_ci(registry, root: ROOT, strict: true).fetch("exit_code")
    refute P.verification_plan(registry, root: ROOT).dig("properties", 0, "method_results", "theorem", "evidence_valid")
  end
end
