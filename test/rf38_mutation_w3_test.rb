# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/mutation_evidence"

# RF38.W3 / RF.38.C1: connect real per-method mutation increments and minimal
# witnesses to #199/#47, enforce #84/#95 evidence fields, and reject shared
# wrong oracles, unknown exits, forged matrices, and incomplete witnesses.
class Rf38MutationW3Test < Minitest::Test
  M = RailsFormal::MutationEvidence
  ROOT = File.expand_path("..", __dir__)
  PLAN = File.join(ROOT, "rails_formal/evidence/rf38_w3_plan.json")
  TOOL = File.join(ROOT, "tools/mutation_evidence.rb")
  RUBY = RbConfig.ruby

  def rel(path)
    File.expand_path(path, ROOT).sub("#{ROOT}/", "").tr("\\", "/")
  end

  def plan_document
    JSON.parse(File.read(PLAN, encoding: "utf-8"))
  end

  def deep_copy(value)
    JSON.parse(JSON.generate(value))
  end

  def test_rf38_w3_positive_connects_incremental_detection_minimal_witnesses_199_47_and_95
    report = M.verify(root: ROOT, plan_path: PLAN, timeout_seconds: 120)
    assert_equal "valid", report.fetch("status"),
                 "blockers=#{report['blockers'].inspect} gaps=#{report['gaps'].inspect}"
    assert_equal true, report.fetch("accepted_detection")
    RailsFormal::Validation.mutation_evidence!(report)

    assert_equal 38, report.fetch("issue_id")
    assert_equal "RF38.W3", report.fetch("task_id")
    assert_equal "RF.38.C1", report.fetch("feature_id")
    assert_equal "ruby", report.fetch("language")
    assert_match(/\A[0-9a-f]{40}\z|\Aunknown\z/, report.fetch("commit"))
    assert_empty report.fetch("blockers")
    assert_empty report.fetch("gaps")

    assert_equal 6, report.dig("test_counts", "detected")
    assert_equal 4, report.dig("test_counts", "killed")
    assert_equal 2, report.dig("test_counts", "survived")
    assert_equal 2, report.dig("test_counts", "methods_executed")
    assert_equal 2, report.dig("test_counts", "methods_not_applicable")
    assert_equal 4, report.dig("incremental", "denominators", "known_defect")
    assert_equal 2, report.dig("incremental", "denominators", "holdout")
    assert_equal ["holdout-negative-guard-relaxed"],
                 report.dig("incremental", "unique_by_method", "normal")
    assert_equal ["known-requester-guard-deleted"],
                 report.dig("incremental", "unique_by_method", "pbt")
    assert_equal true, report.dig("incremental", "accepted")

    # Both methods really executed; the not-applicable model/theorem slots are
    # explicit and never counted as detections.
    %w[normal pbt].each do |method|
      assert_equal "executed", report.dig("methods", method, "status")
      assert_operator report.dig("methods", method, "killed"), :>, 0
    end
    %w[model theorem].each do |method|
      assert_equal "not_applicable", report.dig("methods", method, "status")
      refute_empty report.dig("methods", method, "reason")
    end

    # Minimal witnesses are extracted from the real method logs. PBT carries
    # the recorded 1-minimal shrink witness; Minitest is a single assertion
    # observation and does not claim input minimization.
    witness_count = report.fetch("counterexamples").length
    assert_equal 10, witness_count
    report.fetch("counterexamples").each do |witness|
      assert_match(/\A[0-9a-f]{64}\z/, witness.fetch("digest"))
      refute_empty witness.fetch("minimality")
      assert_equal true, witness.fetch("reproduced")
      assert_equal true, witness.fetch("complete")
      assert_includes %w[normal pbt], witness.fetch("method")
    end
    pbt_witness = report.fetch("counterexamples").find do |witness|
      witness["mutant_id"] == "known-requester-guard-deleted" && witness["method"] == "pbt"
    end
    refute_nil pbt_witness
    assert_equal "minimized_property_counterexample", pbt_witness.fetch("kind")
    assert_kind_of Hash, pbt_witness.fetch("input")
    assert_equal "1-minimal_under_measure_order_and_candidates", pbt_witness.fetch("minimality")
    assert_equal true, pbt_witness.fetch("input_minimized")
    normal_witness = report.fetch("counterexamples").find do |witness|
      witness["mutant_id"] == "holdout-negative-guard-relaxed" && witness["method"] == "normal"
    end
    refute_nil normal_witness
    assert_equal "single_assertion_failure", normal_witness.fetch("kind")
    assert_equal false, normal_witness.fetch("input_minimized")
    refute_empty normal_witness.fetch("test")
    refute_empty normal_witness.fetch("location")
    refute_empty normal_witness.fetch("expected")
    refute_empty normal_witness.fetch("observed")

    issue_199 = report.dig("connections", "issue_199")
    assert_equal "connected", issue_199.fetch("status")
    assert_equal 6, issue_199.fetch("mapped_mutants")
    assert_equal "validated", issue_199.dig("catalog_verification", "status")
    binding = issue_199.fetch("bindings").find { |row| row["mutant_id"] == "known-auth-m2" }
    assert_equal ["RF-FEAT-001"], binding.fetch("priority_feature_ids")
    assert_equal ["authorization_omission"], binding.fetch("priority_defect_classes")
    assert_empty binding.fetch("related_defect_ids")
    boundary = issue_199.fetch("bindings").find { |row| row["mutant_id"] == "known-boundary-m3" }
    assert_equal ["RF-FEAT-004"], boundary.fetch("priority_feature_ids")

    issue_47 = report.dig("connections", "issue_47")
    assert_equal "connected", issue_47.fetch("status")
    assert_equal "neutral-approval", issue_47.fetch("app_id")
    assert_equal true, issue_47.dig("source", "matches_mutation_target")
    assert_equal 6, issue_47.dig("holdout", "count")
    assert_equal "executed", issue_47.dig("methods", "normal", "status")
    assert_equal "executed", issue_47.dig("methods", "pbt", "status")
    assert_equal "not_applicable", issue_47.dig("methods", "model", "status")
    assert_equal "not_applicable", issue_47.dig("methods", "theorem", "status")
    assert_includes issue_47.dig("incremental_defects", "pbt"), "known-requester-guard-deleted"
    assert_equal 5, issue_47.dig("methods", "pbt", "mutants_killed")
    assert_equal 5, issue_47.dig("methods", "normal", "mutants_killed")
    assert_equal 6, issue_47.dig("methods", "pbt", "mutants_total")
    refute_empty issue_47.dig("methods", "pbt", "minimal_witnesses")

    assert_equal "not_evaluated_by_this_task", report.dig("connections", "issue_84", "close_eligibility")
    assert_equal true, report.dig("connections", "issue_95", "required_fields_present")
    (M::REQUIRED_REPORT_FIELDS - report.keys).each do |field|
      flunk "missing #95 evidence field #{field}"
    end
    assert_empty report.fetch("axioms")
    assert_equal "not_applicable", report.dig("proof_name_and_type", "status")
    refute_empty report.fetch("assumptions")
    refute_empty report.fetch("TCB")
    refute_empty report.fetch("unmodeled")
    refute_empty report.fetch("limitations")
    report.fetch("input_artifact_hashes").each_value do |digest|
      assert_match(/\A[0-9a-f]{64}\z/, digest)
    end
    report.fetch("output_artifact_hashes").each_value do |digest|
      assert_match(/\A[0-9a-f]{64}\z/, digest)
    end
    probe = report.fetch("commands").find { |row| row["role"] == "independent_expectation_probe" }
    refute_nil probe
    assert_equal 0, probe.fetch("exit_status")
    assert_match(/\A[0-9a-f]{64}\z/, probe.fetch("stdout_sha256"))
    assert(report.fetch("commands").any? { |row| row["role"] == "method_baseline" && row["exit_status"] == 0 })
    assert(report.fetch("commands").any? { |row| row["role"] == "mutation_method" && row["failure_kind"] })
  end

  def test_rf38_w3_rejects_all_methods_sharing_one_wrong_oracle
    Dir.mktmpdir("rf38-w3-shared-", ROOT) do |directory|
      target = File.join(directory, "approval_buggy.rb")
      wrong = File.join(directory, "wrong_oracle.rb")
      normal = File.join(directory, "wrong_normal_test.rb")
      pbt = File.join(directory, "wrong_pbt.rb")
      File.write(target, <<~RUBY)
        module NeutralApproval
          def self.approve?(requester_id:, approver_id:, amount_cents:, limit_cents:, blocked:)
            return false if blocked
            # self-approval guard removed
            return false if amount_cents.negative?

            amount_cents <= limit_cents
          end
        end
      RUBY
      File.write(wrong, <<~RUBY)
        module WrongApproval
          def self.approve?(requester_id:, approver_id:, amount_cents:, limit_cents:, blocked:)
            return false if blocked
            return false if amount_cents.negative?

            amount_cents <= limit_cents
          end
        end
      RUBY
      File.write(normal, <<~RUBY)
        require "minitest/autorun"
        require_relative "approval_buggy"
        require_relative "wrong_oracle"

        class WrongSharedOracleTest < Minitest::Test
          def test_matches_shared_wrong_oracle
            cases = [
              { requester_id: 1, approver_id: 1, amount_cents: 5, limit_cents: 10, blocked: false },
              { requester_id: 1, approver_id: 2, amount_cents: 10, limit_cents: 10, blocked: false },
              { requester_id: 1, approver_id: 2, amount_cents: 5, limit_cents: 10, blocked: true }
            ]
            cases.each do |args|
              assert_equal WrongApproval.approve?(**args), NeutralApproval.approve?(**args)
            end
          end
        end
      RUBY
      File.write(pbt, <<~RUBY)
        require "json"
        require_relative "approval_buggy"
        require_relative "wrong_oracle"

        cases = [
          { requester_id: 1, approver_id: 1, amount_cents: 5, limit_cents: 10, blocked: false },
          { requester_id: 1, approver_id: 2, amount_cents: 10, limit_cents: 10, blocked: false },
          { requester_id: 1, approver_id: 2, amount_cents: 5, limit_cents: 10, blocked: true }
        ]
        failures = cases.filter_map.with_index do |args, index|
          actual = NeutralApproval.approve?(**args)
          expected = WrongApproval.approve?(**args)
          next if actual == expected

          { "args" => args.transform_keys(&:to_s), "result" => actual, "expected" => expected,
            "reproduced" => true, "violation" => "postcondition:0",
            "shrink" => { "minimality" => "1-minimal_under_measure_order_and_candidates",
                          "stop_reason" => "local_minimum", "strictly_decreasing" => true } }
        end
        if failures.empty?
          puts JSON.generate("status" => "passed", "tested" => cases.length)
          exit 0
        else
          puts JSON.generate("status" => "failed", "tested" => cases.length, "failures" => failures)
          exit 1
        end
      RUBY

      document = plan_document
      document["target"]["path"] = rel(target)
      document["target"]["sha256"] = Digest::SHA256.file(target).hexdigest
      document["methods"] = {
        "normal" => {
          "applicable" => true, "adapter" => "minitest", "issue_47_method" => "normal",
          "command" => ["ruby", rel(normal)],
          "provenance" => { "files" => [rel(normal)] },
          "oracle_implementation" => { "id" => "shared-wrong-oracle", "files" => [rel(wrong)] }
        },
        "pbt" => {
          "applicable" => true, "adapter" => "pbt_json", "issue_47_method" => "pbt",
          "command" => ["ruby", rel(pbt)],
          "provenance" => { "files" => [rel(pbt)] },
          "oracle_implementation" => { "id" => "shared-wrong-oracle", "files" => [rel(wrong)] }
        },
        "model" => {
          "applicable" => false, "adapter" => "quint", "issue_47_method" => "model",
          "reason" => "not applicable to the shared-oracle negative fixture"
        },
        "theorem" => {
          "applicable" => false, "adapter" => "lean", "issue_47_method" => "theorem",
          "reason" => "not applicable to the shared-oracle negative fixture"
        }
      }
      document["mutants"] = [{
        "id" => "false-kill-self-guard",
        "kind" => "authorization",
        "cohort" => "holdout",
        "file" => rel(target),
        "from" => "# self-approval guard removed",
        "to" => "return false if requester_id == approver_id",
        "occurrences" => 1,
        "seed" => 38,
        "operator" => "restore_guard",
        "defect_class" => "authorization_guard_deletion",
        "semantic_change" => {
          "defect_class" => "authorization_guard_deletion",
          "description" => "restore the self-approval guard that the shared wrong oracle rejects"
        },
        "applicable_methods" => ["normal", "pbt"]
      }]

      report = M.verify(root: ROOT, plan: document, timeout_seconds: 60)
      assert_equal "rejected", report.fetch("status"), report.fetch("blockers").inspect
      assert_equal false, report.fetch("accepted_detection")
      assert_equal false, report.dig("incremental", "accepted")
      blockers = report.fetch("blockers").join("\n")
      assert_includes blockers, "shared_oracle"
      assert_includes blockers, "independent_expectation_baseline_mismatch"
      # The cohort itself may report a kill against the wrong shared oracle;
      # the evidence report must not accept it as a valid detection.
      assert(report.fetch("gaps").any? { |gap| gap.include?("probe") })
      assert_raises(ArgumentError) { RailsFormal::Validation.mutation_evidence!(report.merge("status" => "valid")) }
    end
  end

  def test_rf38_w3_unknown_exit_is_not_a_killed_or_accepted_detection
    Dir.mktmpdir("rf38-w3-unknown-", ROOT) do |directory|
      script = File.join(directory, "unknown_probe.rb")
      plan_target = "test/fixtures/evaluation/neutral/approval.rb"
      original_sha = Digest::SHA256.file(File.join(ROOT, plan_target)).hexdigest
      File.write(script, <<~RUBY)
        require "digest"
        path = File.expand_path(ARGV.fetch(0))
        exit(Digest::SHA256.file(path).hexdigest == #{original_sha.inspect} ? 0 : 77)
      RUBY

      document = plan_document
      document["methods"]["unknown"] = {
        "applicable" => true, "adapter" => "generic",
        "command" => ["ruby", rel(script), plan_target],
        "provenance" => { "files" => [rel(script)] },
        "oracle_implementation" => { "id" => "rf38-unknown-exit-probe", "files" => [rel(script)] }
      }
      document["mutants"] = document.fetch("mutants").select do |mutant|
        %w[known-auth-m2 holdout-negative-guard-relaxed].include?(mutant["id"])
      end
      document["mutants"].each { |mutant| mutant["applicable_methods"] << "unknown" }

      report = M.verify(root: ROOT, plan: document, timeout_seconds: 60)
      assert_equal "incomplete", report.fetch("status"), report.fetch("blockers").inspect
      assert_equal false, report.fetch("accepted_detection")
      assert_equal false, report.dig("incremental", "accepted")
      assert(report.fetch("gaps").any? { |gap| gap.include?("non_detection_unknown") })
      assert_equal [], report.dig("incremental", "killed_by_method", "unknown")
      assert_operator report.dig("methods", "unknown", "unknown"), :>=, 1
      unknown_observation = report.dig("native_observations", "methods", "unknown").first
      assert_equal 77, unknown_observation.fetch("exit_status")
      assert_equal "unknown", unknown_observation.fetch("classification")
    end
  end

  def test_rf38_w3_rejects_forged_detection_matrix_and_forged_metrics
    document = plan_document
    method_specs = M.resolved_method_specs(document, M.declared_applicable_methods(document))
    cohort = M.run_cohort(root: ROOT, document: document, method_specs: method_specs, timeout_seconds: 120)
    forged = deep_copy(cohort)
    forged["detection_matrix"]["normal"]["known-auth-m2"] = "survived"
    forged["metrics"]["methods"]["normal"]["detected"] = 0

    report = M.verify(root: ROOT, plan: document, cohort: forged, timeout_seconds: 120)
    assert_equal "rejected", report.fetch("status"), report.fetch("blockers").inspect
    assert_equal false, report.fetch("accepted_detection")
    blockers = report.fetch("blockers").join("\n")
    assert_includes blockers, "forged_detection_matrix"
    assert_includes blockers, "forged_or_inconsistent_method_metric"
  end

  def test_rf38_w3_cli_help_valid_incomplete_and_rejected_exit_codes
    help_out, help_err, help_status = Open3.capture3(RbConfig.ruby, TOOL, "--help", chdir: ROOT)
    assert_equal 0, help_status.exitstatus
    assert_includes help_out, "ruby tools/mutation_evidence.rb verify"
    assert_empty help_err

    Dir.mktmpdir("rf38-w3-cli-", ROOT) do |directory|
      output = File.join(directory, "evidence.json")
      out, err, status = Open3.capture3(
        RbConfig.ruby, TOOL, "verify", "--root", ROOT, "--plan", PLAN,
        "--output", output, "--timeout", "120", chdir: ROOT
      )
      assert_equal 0, status.exitstatus, "#{out}\n#{err}"
      document = JSON.parse(File.read(output, encoding: "utf-8"))
      assert_equal "valid", document.fetch("status")
      assert_equal "RF.38.C1", document.fetch("criterion_id")
      RailsFormal::Validation.mutation_evidence!(document)

      _out, _err, unknown_status = Open3.capture3(RbConfig.ruby, TOOL, "bogus", chdir: ROOT)
      assert_equal 2, unknown_status.exitstatus

      _out, _err, option_status = Open3.capture3(
        RbConfig.ruby, TOOL, "verify", "--timeout", "nope", chdir: ROOT
      )
      assert_equal 2, option_status.exitstatus

      bad_out, bad_err, bad_status = Open3.capture3(
        RbConfig.ruby, TOOL, "verify", "--root", ROOT,
        "--plan", File.join(directory, "missing-plan.json"), chdir: ROOT
      )
      assert_equal 2, bad_status.exitstatus
      assert_equal "rejected", JSON.parse(bad_out.lines.first).fetch("status")
      refute_empty bad_err
    end
  end
end
