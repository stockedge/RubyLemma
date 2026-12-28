# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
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
    report2 = P.verification_plan(registry, root: ROOT)
    assert_equal "unverified", report2.dig("properties", 1, "methods", "normal_test")
    assert_match(/reused/, report2.dig("properties", 1, "method_results", "normal_test", "rejection_reasons").join("; "))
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

  def test_live_request_run_is_bound_to_executed_inputs
    require_relative "../lib/rails_formal/request_portfolio"
    registry = P.run_request_portfolio
    report = P.verification_plan(registry, root: ROOT)
    saved = JSON.parse(JSON.generate(registry))
    assert_equal 1, P.verification_ci(saved, root: ROOT, strict: true).fetch("exit_code")
    Dir.mktmpdir do |dir|
      assert_equal 1, P.verification_ci(registry, root: dir, strict: true).fetch("exit_code")
    end
    assert_equal "complete", report.fetch("status")
    assert_empty report.fetch("gaps")
    assert_equal %w[differential normal_test pbt], report.dig("properties", 0, "guarantee_breakdown", "implementation", "passed").sort
    assert_equal %w[model_check], report.dig("properties", 0, "guarantee_breakdown", "model_or_formal", "passed").sort

    assert_equal "passed", report.dig("properties", 0, "methods", "theorem")
    ci = P.verification_ci(registry, root: ROOT, strict: true)
    assert_equal "passed", ci.fetch("status")
    assert_equal 0, ci.fetch("exit_code")

    property = registry.fetch("properties").first
    ev = property.fetch("method_evidence")
    assert_equal 32, ev.dig("pbt", "accepted")
    assert_equal 160, ev.dig("differential", "cases_executed")
    assert_equal ev.dig("pbt", "rails_trace_sha256"), ev.dig("differential", "rails_trace_sha256")
    assert_equal ev.dig("model_check", "quint_states_sha256"), ev.dig("differential", "quint_states_sha256")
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
