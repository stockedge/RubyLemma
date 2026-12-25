# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/shared_misconception"

# AXON-03: independent Rails authorization scenario for shared misconceptions.
class SharedMisconceptionTest < Minitest::Test
  SM = RailsFormal::SharedMisconception
  ROOT = File.expand_path("..", __dir__)
  PLAN = File.join(ROOT, "test/fixtures/axon03/neutral_rails_authorization/plan.json")
  EVIDENCE = File.join(ROOT, "rails_formal/evidence/axon_03_g1.json")
  STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze

  def self.report
    @report ||= SM.verify(root: ROOT, plan_path: PLAN)
  end

  def report
    self.class.report
  end

  def plan_document
    JSON.parse(File.read(PLAN, encoding: "utf-8"))
  end

  def deep_copy(value)
    JSON.parse(JSON.generate(value))
  end

  def rel(path)
    File.expand_path(path, ROOT).sub("#{ROOT}/", "").tr("\\", "/")
  end

  def test_c1_dependency_graph_records_origin_version_hashes_and_independence
    graph = SM.dependency_graph(ROOT, plan_document)
    refute_empty graph.fetch("nodes")
    refute_empty graph.fetch("edges")
    graph.fetch("nodes").each do |node|
      refute_empty node.fetch("version")
      refute_empty node.fetch("origin")
      refute_empty node.fetch("generator_id")
      refute_empty node.fetch("artifact_hashes")
      node.fetch("artifact_hashes").each do |entry|
        assert_match(/\A[0-9a-f]{64}\z/, entry.fetch("sha256"))
      end
    end
    independence = graph.fetch("expectation_independence")
    assert_equal true, independence.fetch("independent"), independence.inspect
    assert_equal true, independence.fetch("fixed_before_spec")
    assert_operator independence.fetch("expectation_authoring_order"), :<,
                    independence.fetch("spec_authoring_order")
    assert_includes independence.fetch("derived_from"), "normative_requirement"
    refute_includes independence.fetch("forbidden_ancestors_found"), "spec"
    refute_includes independence.fetch("forbidden_ancestors_found"), "implementation"
    refute_includes independence.fetch("forbidden_ancestors_found"), "proof"

    expectation = JSON.parse(File.read(File.join(ROOT, plan_document.dig("expectation", "path")), encoding: "utf-8"))
    assert_equal true, expectation.fetch("fixed_before_spec_generation")
    refute_empty expectation.dig("origin", "generator_id")
    refute_empty expectation.dig("origin", "requirement_version")
  end

  def test_minitest_hash_diff_preserves_expected_and_observed_values
    output = <<~OUTPUT
      1) Failure:
      Example#test_case_tenant [test/example.rb:12]:
      case=tenant input={"role":"admin"}.
      --- expected
      +++ actual
      @@ -1 +1 @@
      -{"allowed" => false, "db_writes" => 0}
      +{"allowed" => true, "db_writes" => 1}

      1 runs, 1 assertions, 1 failures, 0 errors, 0 skips
    OUTPUT
    failure = SM.parse_minitest_failures(output).fetch(0)
    assert_equal '{"allowed" => false, "db_writes" => 0}', failure.fetch("expected_text")
    assert_equal '{"allowed" => true, "db_writes" => 1}', failure.fetch("actual_text")
    assert_equal({ "allowed" => false, "db_writes" => 0 }, SM.parse_observation_hash(failure.fetch("expected_text")))
    assert_equal({ "allowed" => true, "db_writes" => 1 }, SM.parse_observation_hash(failure.fetch("actual_text")))
  end

  def test_c1_expectation_derived_from_spec_or_same_generator_is_not_independent
    derived = plan_document
    node = derived.fetch("dependencies").find { |item| item["kind"] == "expectation" }
    node["derived_from"] = ["implementation"]
    graph = SM.dependency_graph(ROOT, derived)
    assert_equal false, graph.dig("expectation_independence", "independent")
    assert_includes graph.dig("expectation_independence", "forbidden_ancestors_found"), "implementation"

    shared_generator = plan_document
    node = shared_generator.fetch("dependencies").find { |item| item["id"] == "independent_expectation" }
    node["generator_id"] = "spec-author-v1"
    graph = SM.dependency_graph(ROOT, shared_generator)
    assert_equal false, graph.dig("expectation_independence", "independent")
    assert_includes graph.dig("expectation_independence", "shared_generators_with_spec_impl_proof"), "spec"

    reordered = plan_document
    node = reordered.fetch("dependencies").find { |item| item["id"] == "independent_expectation" }
    node["authoring_order"] = 99
    graph = SM.dependency_graph(ROOT, reordered)
    assert_equal false, graph.dig("expectation_independence", "independent")
    assert graph.dig("expectation_independence", "reasons").join(" ").include?("ordered/fixed")
  end

  def test_c1_rejects_expectation_not_fixed_before_spec_generation
    Dir.mktmpdir("axon03-expectation-", ROOT) do |directory|
      document = JSON.parse(File.read(File.join(ROOT, plan_document.dig("expectation", "path")), encoding: "utf-8"))
      document["fixed_before_spec_generation"] = false
      path = File.join(directory, "forged_expectations.json")
      File.write(path, JSON.generate(document), encoding: "utf-8")
      plan = plan_document
      plan["expectation"]["path"] = rel(path)
      blockers = []
      input_hashes = {}
      SM.load_expectation(ROOT, plan, input_hashes, blockers)
      assert(blockers.any? { |message| message.include?("fixed before spec generation") }, blockers.inspect)
    end
  end

  def test_c2_shared_tenant_removal_proof_passes_but_independent_expectation_fails
    assert_equal "recorded_pending_clean_checkout_commit_and_independent_review", report.fetch("status")
    c2 = report.dig("criteria_detail", "AXON-03.C2")
    assert_equal true, c2.fetch("passed"), c2.inspect
    baseline = report.dig("native_observations", "baseline", "independent_probe", "observations")
    assert_equal 4, baseline.length
    assert_equal({ "allowed" => true, "db_writes" => 1 }, baseline.find { |row| row["id"] == "same_tenant_admin_allowed" }["observed"])
    assert_equal({ "allowed" => false, "db_writes" => 0 }, baseline.find { |row| row["id"] == "different_tenant_admin_denied" }["observed"])
    assert_equal({ "allowed" => false, "db_writes" => 0 }, baseline.find { |row| row["id"] == "regular_user_same_tenant_denied" }["observed"])

    rows = report.dig("native_observations", "mutants").to_h { |row| [row["id"], row] }
    shared = rows.fetch("shared_tenant_condition_removed")
    assert_equal "detected", shared.fetch("status")
    assert_equal "passed", shared.dig("actual_outcome", "proof_check")
    assert_equal "failed", shared.dig("actual_outcome", "independent_test")
    witness = shared.fetch("minimal_witness")
    assert_equal "different_tenant_admin_denied", witness.fetch("case_id")
    assert_equal({ "role" => "admin", "actor_tenant_id" => "tenant-a", "resource_tenant_id" => "tenant-b" }, witness.fetch("input"))
    assert_equal({ "allowed" => false, "db_writes" => 0 }, witness.fetch("expected"))
    assert_equal({ "allowed" => true, "db_writes" => 1 }, witness.fetch("observed"))
    assert_equal true, witness.fetch("reproduced")
    assert_equal true, witness.fetch("complete")

    impl_only = rows.fetch("tenant_condition_removed_implementation_only")
    assert_equal "detected", impl_only.fetch("status")
    assert_equal "failed", impl_only.dig("actual_outcome", "proof_check")
    assert_equal "failed", impl_only.dig("actual_outcome", "independent_test")
    assert_equal true, impl_only.fetch("expectation_matches")
  end

  def test_c3_contradictory_precondition_and_observation_deletion_are_detected_separately
    c3 = report.dig("criteria_detail", "AXON-03.C3")
    assert_equal true, c3.fetch("passed"), c3.inspect
    rows = report.dig("native_observations", "mutants").to_h { |row| [row["id"], row] }

    contradiction = rows.fetch("contradictory_precondition")
    assert_equal "detected", contradiction.fetch("status")
    assert_equal "failed", contradiction.dig("actual_outcome", "proof_check")
    assert_equal "passed", contradiction.dig("actual_outcome", "independent_test")
    assert_includes contradiction.fetch("witnesses").map { |witness| witness["violation"] }, "unsatisfiable_precondition"
    assert_equal 0, contradiction.fetch("minimal_witness").dig("input", "satisfying_assignments")
    assert_equal 2, contradiction.fetch("minimal_witness").dig("input", "assignments_checked")

    observation = rows.fetch("observation_target_deleted")
    assert_equal "detected", observation.fetch("status")
    assert_equal "failed", observation.dig("actual_outcome", "proof_check")
    assert_equal "passed", observation.dig("actual_outcome", "independent_test")
    assert_includes observation.fetch("witnesses").map { |witness| witness["violation"] }, "observation_target_dropped"
    assert_equal ["db_writes"], observation.fetch("minimal_witness").dig("input", "missing_observations")

    denial_write = rows.fetch("denial_db_write_only")
    assert_equal "detected", denial_write.fetch("status")
    assert_equal "passed", denial_write.dig("actual_outcome", "proof_check")
    assert_equal "failed", denial_write.dig("actual_outcome", "independent_test")
    witness = denial_write.fetch("minimal_witness")
    assert_equal false, witness.dig("expected", "allowed")
    assert_equal false, witness.dig("observed", "allowed")
    assert_equal 0, witness.dig("expected", "db_writes")
    assert_equal 1, witness.dig("observed", "db_writes")
    assert_equal true, witness.fetch("decision_matches_on_witness")

    combined = rows.fetch("observation_target_deleted_with_denial_db_write")
    assert_equal "detected", combined.fetch("status")
    assert_equal "failed", combined.dig("actual_outcome", "proof_check")
    assert_equal "failed", combined.dig("actual_outcome", "independent_test")
    assert(combined.fetch("witnesses").any? { |item| item["decision_matches_on_witness"] == true })
  end

  def test_c4_distinguishes_all_statuses_and_records_residual_search_range_or_witness
    c4 = report.dig("criteria_detail", "AXON-03.C4")
    assert_equal true, c4.fetch("passed"), c4.inspect
    counts = report.dig("test_counts", "classification_counts")
    SM::STATUSES.each do |status|
      assert_operator counts.fetch(status), :>, 0, "missing classification status #{status}"
    end
    rows = report.dig("native_observations", "mutants").to_h { |row| [row["id"], row] }

    detected = rows.fetch("shared_tenant_condition_removed")
    assert_equal "detected", detected.fetch("status")
    assert_equal "smallest_failing_fixed_expectation_case", detected.dig("minimal_witness", "minimality")

    equivalent = rows.fetch("equivalent_conjunction_reorder")
    assert_equal "equivalent", equivalent.fetch("status")
    validation = equivalent.dig("equivalence", "validation")
    assert_equal true, validation.fetch("valid")
    assert_equal "lean_proof", validation.fetch("basis")
    assert_equal "Rails.SharedMisconception.evalPredicate_and_comm", validation.fetch("theorem")
    assert_equal "checked", validation.dig("lean", "status")
    assert_empty validation.fetch("axioms") - STANDARD_AXIOMS

    undecided = rows.fetch("case_insensitive_admin_unproven_equivalence")
    assert_equal "undecided", undecided.fetch("status")
    assert_includes undecided.fetch("audit_reason"), "unsupported_equivalence_basis"
    refute_empty undecided.fetch("audit_reason")
    assert_kind_of Hash, undecided.fetch("search_range")
    refute_empty undecided.fetch("search_range").fetch("expectation_cases")

    undetected = rows.fetch("out_of_domain_role_behavior")
    assert_equal "undetected", undetected.fetch("status")
    assert_includes undetected.fetch("audit_reason"), "role=guest"
    assert_kind_of Hash, undetected.fetch("search_range")
    assert_equal 4, undetected.fetch("search_range").fetch("case_count")

    not_run = rows.fetch("not_run_role_equality_variant")
    assert_equal "not_run", not_run.fetch("status")
    assert_includes not_run.fetch("audit_reason"), "deferred"
    assert_kind_of Hash, not_run.fetch("search_range")
    assert_equal "not_run", not_run.dig("method_classifications", "independent_test")
  end

  def test_equivalence_validation_rejects_unproven_or_tampered_claims
    mutant = {
      "equivalent" => true,
      "equivalence" => { "basis" => "self_declared", "reverified" => true,
                         "artifact" => { "path" => "Rails/SharedMisconception.lean", "sha256" => "0" * 64 } }
    }
    result = SM.equivalence_evidence_check(ROOT, mutant, {})
    assert_equal false, result.fetch("valid")
    assert_includes result.fetch("reason"), "unsupported_equivalence_basis"

    artifact_abs = File.join(ROOT, "Rails/SharedMisconception.lean")
    tampered = {
      "equivalent" => true,
      "equivalence" => {
        "basis" => "lean_proof", "reverified" => true,
        "theorem" => "Rails.SharedMisconception.evalPredicate_and_comm",
        "artifact" => { "path" => "Rails/SharedMisconception.lean", "sha256" => "0" * 64 }
      }
    }
    result = SM.equivalence_evidence_check(ROOT, tampered, {})
    assert_equal false, result.fetch("valid")
    assert_equal "equivalence_artifact_digest_mismatch", result.fetch("reason")
    assert_equal 64, SM.file_sha256(artifact_abs).length
  end

  def test_proof_oracle_negative_cases_return_structured_failures_and_witnesses
    Dir.mktmpdir("axon03-proof-", ROOT) do |directory|
      base = rel(directory)
      policy_dir = File.join(directory, "app")
      spec_dir = File.join(directory, "spec")
      Dir.mkdir(policy_dir)
      Dir.mkdir(spec_dir)
      policy = File.join(policy_dir, "policy.rb")
      spec = File.join(spec_dir, "spec.json")
      proof = File.join(directory, "proof.json")
      File.write(policy, <<~RUBY)
        module TmpPolicy
          def self.eval_expression(role_is_admin, actor_tenant_id, resource_tenant_id)
            role_is_admin && actor_tenant_id == resource_tenant_id
          end
        end
      RUBY
      File.write(spec, JSON.generate({
        "expression" => "role_is_admin and actor_tenant_id == resource_tenant_id"
      }), encoding: "utf-8")
      write_proof = lambda do |precondition:, observations:, impl_line:|
        File.write(policy, <<~RUBY)
          module TmpPolicy
            def self.eval_expression(role_is_admin, actor_tenant_id, resource_tenant_id)
              #{impl_line}
            end
          end
        RUBY
        File.write(proof, JSON.generate({
          "schema_version" => 1,
          "kind" => "axon03_spec_implementation_proof_config",
          "precondition" => precondition,
          "observations" => observations,
          "spec_path" => "#{base}/spec/spec.json",
          "implementation_path" => "#{base}/app/policy.rb"
        }), encoding: "utf-8")
      end
      plan = deep_copy(plan_document)
      plan["proof_config"]["path"] = rel(proof)
      plan["required_observations"] = %w[allowed db_writes]

      write_proof.call(
        precondition: "role_is_admin and not role_is_admin",
        observations: %w[allowed db_writes],
        impl_line: "role_is_admin && actor_tenant_id == resource_tenant_id"
      )
      document = SM.proof_check(ROOT, plan)
      assert_equal "failed", document.fetch("status")
      assert_includes document.fetch("failures").map { |failure| failure["violation"] }, "unsatisfiable_precondition"

      write_proof.call(
        precondition: "true",
        observations: ["allowed"],
        impl_line: "role_is_admin && actor_tenant_id == resource_tenant_id"
      )
      document = SM.proof_check(ROOT, plan)
      assert_equal "failed", document.fetch("status")
      assert_includes document.fetch("failures").map { |failure| failure["violation"] }, "observation_target_dropped"

      write_proof.call(
        precondition: "true",
        observations: %w[allowed db_writes],
        impl_line: "role_is_admin"
      )
      document = SM.proof_check(ROOT, plan)
      assert_equal "failed", document.fetch("status")
      failure = document.fetch("failures").find { |item| item["violation"] == "spec_implementation_mismatch" }
      refute_nil failure
      assert_equal true, failure.fetch("reproduced")
      refute_nil failure.dig("args", "witness_assignment")
      refute_nil failure.dig("args", "witness_spec")
      refute_nil failure.dig("args", "witness_implementation")
    end
  end

  def test_lean_kernel_theorems_use_only_standard_axioms_and_no_sorry
    lean = report.dig("native_observations", "lean_kernel_audit")
    assert_equal "checked", lean.fetch("status"), lean.inspect
    assert_equal true, lean.fetch("result")
    assert_empty lean.fetch("axioms") - STANDARD_AXIOMS
    refute_includes lean.fetch("axioms"), "sorryAx"
    assert_equal SM::LEAN_THEOREMS.keys.sort, lean.fetch("theorems").sort
    lean.fetch("axioms_by_theorem").each_value do |axioms|
      assert_empty axioms - STANDARD_AXIOMS
    end
  end

  def test_g1_evidence_records_required_fields_pending_clean_checkout_and_review
    (SM::REQUIRED_REPORT_FIELDS - report.keys).each do |field|
      flunk "missing #95 required evidence field #{field}"
    end
    assert_equal 208, report.fetch("issue_id")
    assert_equal "AXON-03", report.fetch("task_id")
    assert_match(/\A[0-9a-f]{40}\z|\Aunknown\z/, report.fetch("commit"))
    assert_empty report.fetch("blockers")
    refute_empty report.fetch("assumptions")
    refute_empty report.fetch("TCB")
    refute_empty report.fetch("unmodeled")
    report.fetch("input_artifact_hashes").each_value do |digest|
      assert_match(/\A[0-9a-f]{64}\z/, digest)
    end
    report.fetch("output_artifact_hashes").each_value do |digest|
      assert_match(/\A[0-9a-f]{64}\z/, digest)
    end
    g1 = report.dig("criteria_detail", "AXON-03.G1")
    assert_equal "recorded_pending_clean_checkout_commit_and_independent_review", g1.fetch("status")
    assert_equal false, g1.fetch("passed")
    assert_equal "not_run", g1.dig("clean_checkout_reproduction", "status")
    assert_equal "not_run", g1.dig("independent_review", "status")
    assert_equal true, g1.dig("independent_review", "required")

    evidence = JSON.parse(File.read(EVIDENCE, encoding: "utf-8"))
    assert_equal 208, evidence.fetch("issue_id")
    assert_equal SM::REPORT_KIND, evidence.fetch("kind")
    assert_equal "recorded_pending_clean_checkout_commit_and_independent_review", evidence.fetch("status")
    %w[AXON-03.C1 AXON-03.C2 AXON-03.C3 AXON-03.C4 AXON-03.G1].each do |criterion|
      assert evidence.dig("criteria_detail", criterion), "evidence missing #{criterion}"
    end
    assert_equal report.dig("test_counts", "classification_counts"),
                 evidence.dig("test_counts", "classification_counts")
  end

  def test_cli_help_verify_graph_proof_check_and_error_exit_codes
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, "tools/shared_misconception.rb", "--help", chdir: ROOT)
    assert status.success?, stderr
    assert_includes stdout, "Usage:"
    assert_includes stdout, "verify"

    stdout, stderr, status = Open3.capture3(RbConfig.ruby, "tools/axon03_proof_oracle.rb", "--help", chdir: ROOT)
    assert status.success?, stderr
    assert_includes stdout, "Usage:"

    stdout, _stderr, status = Open3.capture3(
      RbConfig.ruby, "tools/shared_misconception.rb", "proof-check", "--plan", rel(PLAN), chdir: ROOT
    )
    assert status.success?, stdout
    assert_equal "passed", JSON.parse(stdout).fetch("status")

    _stdout, _stderr, status = Open3.capture3(
      RbConfig.ruby, "tools/shared_misconception.rb", "graph",
      "--plan", "test/fixtures/axon03/neutral_rails_authorization/missing.json", chdir: ROOT
    )
    assert_equal 2, status.exitstatus

    Dir.mktmpdir("axon03-cli-") do |directory|
      output = File.join(directory, "report.json")
      _stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "tools/shared_misconception.rb", "verify",
        "--plan", rel(PLAN), "--output", output, chdir: ROOT
      )
      assert status.success?, stderr
      document = JSON.parse(File.read(output, encoding: "utf-8"))
      assert_equal "recorded_pending_clean_checkout_commit_and_independent_review", document.fetch("status")
      assert_equal true, document.dig("criteria_detail", "AXON-03.C4", "passed")
    end
  end
end
