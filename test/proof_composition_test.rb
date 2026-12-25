# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require_relative "../lib/rails_formal/architecture"
require_relative "../lib/rails_formal/proof_composition"

class ProofCompositionTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  MANIFEST = File.join(ROOT, "rails_formal/proof_composition.json")
  CREATE_APPROVE_SPEC = "rails_formal/create_approve_spec.json"
  EVIDENCE = File.join(ROOT, "rails_formal/evidence/create_approve_dual_path.json")
  P = RailsFormal::ProofComposition
  A = RailsFormal::Architecture
  KEY = "issue-49-test-attestation-key"

  def self.real_report
    @real_report ||= P.report(MANIFEST, root: ROOT)
  end

  def manifest
    P.load(MANIFEST)
  end

  def copy(document)
    JSON.parse(JSON.generate(document))
  end

  def real_report
    self.class.real_report
  end

  def lake_available?
    system("lake", "--version", out: File::NULL, err: File::NULL)
  end

  def fake_binding_checker(document, overrides: {})
    bindings = document.fetch("theorem_bindings")
    witness_count = bindings.sum do |_theorem, binding|
      binding["input_domain"] ? binding["input_domain"].fetch("witnesses").length : 0
    end
    checks = bindings.each_with_object({}) do |(theorem, binding), rows|
      rows[theorem] = overrides[theorem] || {
        "statement" => binding.fetch("statement"),
        "axioms" => binding.fetch("axioms")
      }
    end
    lambda do |_body, root:|
      {
        "status" => "passed",
        "checks" => checks,
        "witnesses" => { "count" => witness_count },
        "command" => ["fake-lean"],
        "exit_status" => 0,
        "output_sha256" => Digest::SHA256.hexdigest(JSON.generate(checks)),
        "output_tail" => ""
      }
    end
  end

  def validate_with_fake(document, binding_checker: nil)
    P.validate!(
      document,
      root: ROOT,
      binding_checker: binding_checker || fake_binding_checker(document)
    )
  end

  def assert_invalid(document, pattern, binding_checker: nil)
    error = assert_raises(P::InvalidComposition) do
      validate_with_fake(document, binding_checker: binding_checker)
    end
    assert_match(pattern, error.message)
  end

  def fixed_clock
    -> { "2026-12-12T00:00:00.000000Z" }
  end

  def fake_runner
    lambda do |id, _config, vectors, _root|
      results = vectors.map do |vector|
        if vector["precondition"]
          { "id" => vector.fetch("id"), "error" => vector.dig("precondition", "error"),
            "message" => "declared precondition failure" }
        else
          { "id" => vector.fetch("id"), "value" => vector.fetch("expected") }
        end
      end
      {
        "status" => "ok",
        "results" => results,
        "command" => ["fake-runner", id],
        "exit_status" => 0,
        "stdout_sha256" => Digest::SHA256.hexdigest(JSON.generate(results)),
        "stderr_sha256" => Digest::SHA256.hexdigest("")
      }
    end
  end

  def fake_lean_runner
    lambda do |path, root:|
      {
        "status" => "passed",
        "exit_status" => 0,
        "command" => ["fake-lean", File.basename(path)],
        "stdout_sha256" => Digest::SHA256.hexdigest("lean-stdout"),
        "stderr_sha256" => Digest::SHA256.hexdigest("lean-stderr"),
        "first_error" => nil
      }
    end
  end

  def signed_dual(spec_path: "test/fixtures/evaluation/bidirectional/authorization.json",
                  key: KEY, run_id: "test-run")
    spec = P.load(File.join(ROOT, spec_path))
    A.dual_path(
      spec,
      root: ROOT,
      spec_path: spec_path,
      attestation_key: key,
      run_id: run_id,
      clock: fixed_clock,
      runner: fake_runner,
      lean_runner: fake_lean_runner
    )
  end

  def verify_signed(dual, spec_path: "test/fixtures/evaluation/bidirectional/authorization.json",
                    key: KEY, manifest_report: nil, reexecute: false, executor: nil)
    options = {
      spec_path: spec_path,
      dual_report: dual,
      root: ROOT,
      reexecute: reexecute,
      attestation_key: key
    }
    options[:manifest] = manifest_report if manifest_report
    options[:trusted_executor] = executor if executor
    P.verify_specification!(**options)
  end

  # ---------------------------------------------------------------- structure

  def test_manifest_names_every_layer_and_reports_boundaries_explicitly
    report = validate_with_fake(manifest)
    assert_equal "bounded_with_contracts", report.fetch("status")
    assert_equal P::LAYER_ORDER, report.fetch("layers").map { |layer| layer.fetch("id") }
    assert_equal 7, report.fetch("layers").length
    assert_operator report.fetch("links").length, :>=, 8
    assert_equal 3, report.fetch("properties").length
    assert(report.fetch("links").any? { |link| link.fetch("status") == "proved_in_kernel" && link["theorem"] })
    assert(report.fetch("links").any? { |link| link.fetch("status") == "tested_differential" })
    assert(report.fetch("links").any? { |link| %w[contract unverifiable].include?(link.fetch("status")) })
    assert_equal "not_measured", report.dig("comprehension", "status")
    assert_equal true, report.dig("comprehension", "external_evidence_required")
    assert_equal false, report.dig("claim", "new_whole_program_equivalence")
    assert_equal false, report.dig("claim", "whole_program_equivalence_claimed")
    assert_equal false, report.dig("assurance", "compiler_free", "is_proof")
    assert_includes report.dig("claim", "proof_origin"), "Effect.Program"
    assert_equal "tested_replay", report.dig("claim", "real_ruby_correspondence", "kind")
    assert_operator report.fetch("unsupported").length, :>=, 6
    assert_includes report.fetch("unsupported").map { |entry| entry.fetch("id") }, "sql-engine"
    assert_includes report.fetch("unsupported").map { |entry| entry.fetch("id") }, "gem-ffi"
    assert_includes report.fetch("unsupported").map { |entry| entry.fetch("id") }, "ruby-mri"
    assert_operator report.dig("boundary_output", "contract_count"), :>=, 1
    assert_operator report.dig("boundary_output", "unverifiable_count"), :>=, 1
    assert_operator report.dig("boundary_output", "fail_closed_count"), :>=, 1
    assert_operator report.dig("boundary_output", "precondition_count"), :>=, 1
    assert_equal "explicit", report.dig("boundary_output", "status")
    assert_equal false, report.dig("boundary_output", "whole_program_equivalence")
    assert_equal "fail_closed", report.dig("dependencies", "gate")
    assert_operator report.fetch("theorem_bindings").length, :>=, 20
    assert_operator report.dig("lean_check", "witness_count"), :>=, 8
    assert_equal "closed_over_declared_boundaries", report.dig("assumption_closure", "status")
    assert(report.fetch("unverified_segments").any?)
    markdown = P.render_markdown(report)
    assert_includes markdown, "Unsupported / unverifiable boundaries"
    assert_includes markdown, "Comprehension"
    assert_includes markdown, "Dependencies"
    refute_equal "verified_bounded", report.fetch("status")
  end

  # ------------------------------------------------------- R2 real Lean binding

  def test_r2_real_lean_binds_types_axioms_and_nonempty_input_domains
    skip "lake is not on PATH" unless lake_available?

    report = real_report
    assert_equal "bounded_with_contracts", report.fetch("status")
    assert_equal "passed", report.dig("lean_check", "status")
    assert_equal 23, report.dig("lean_check", "theorem_count")
    assert_equal 8, report.dig("lean_check", "witness_count")
    %w[
      Rails.ProofComposition.limitedSubset_trace_composition
      Rails.ProofComposition.createProgram_end_to_end_safety
      Rails.ProofComposition.approveProgram_end_to_end_safety
    ].each do |theorem|
      binding = report.fetch("theorem_bindings").fetch(theorem)
      assert_includes report.dig("lean_check", "theorems"), theorem
      assert_equal %w[Classical.choice Quot.sound propext], binding.fetch("axioms").sort
      assert_match(/WithinBalance|TraceSafe/, binding.fetch("statement"))
      assert_operator binding.dig("input_domain", "witnesses").length, :>=, 1
    end
    refute_match(/sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler/, report.dig("lean_check", "output_tail"))
  end

  def test_r2_missing_binding_wrong_kind_and_empty_input_domain_are_rejected
    missing = copy(manifest)
    missing.fetch("theorem_bindings").delete("Rails.ProofComposition.createProgram_end_to_end_safety")
    assert_invalid(missing, /theorem_bindings is missing/)

    wrong_kind = copy(manifest)
    wrong_kind.fetch("theorem_bindings").fetch("Rails.ProofComposition.createProgram_end_to_end_safety")["declaration_kind"] = "axiom"
    assert_invalid(wrong_kind, /unknown declaration_kind/)

    empty_domain = copy(manifest)
    empty_domain.fetch("link_segments").find { |link| link["id"] == "create-end-to-end" }.fetch("input_domain")["witnesses"] = []
    assert_invalid(empty_domain, /at least one witness/)
  end

  def test_r2_irrelevant_theorem_and_axiom_closure_are_rejected
    irrelevant = copy(manifest)
    link = irrelevant.fetch("link_segments").find { |row| row.fetch("id") == "create-effect-program-to-concrete-transition" }
    old = link.fetch("theorem")
    link["theorem"] = "Nat.add_comm"
    binding = irrelevant.fetch("theorem_bindings").delete(old)
    binding["theorem"] = "Nat.add_comm"
    binding["conclusion_markers"] = ["Nat.add_comm"]
    irrelevant.fetch("theorem_bindings")["Nat.add_comm"] = binding
    assert_invalid(irrelevant, /not declared as theorem|does not preserve|is missing|does not contain/)

    sorry = copy(manifest)
    checker = fake_binding_checker(
      sorry,
      overrides: {
        "Rails.ProofComposition.createProgram_end_to_end_safety" => {
          "statement" => sorry.dig("theorem_bindings", "Rails.ProofComposition.createProgram_end_to_end_safety", "statement"),
          "axioms" => ["sorryAx"]
        }
      }
    )
    assert_invalid(sorry, /disallowed axioms|sorryAx/, binding_checker: checker)

    reduce = copy(manifest)
    checker = fake_binding_checker(
      reduce,
      overrides: {
        "Rails.ProofComposition.createProgram_end_to_end_safety" => {
          "statement" => reduce.dig("theorem_bindings", "Rails.ProofComposition.createProgram_end_to_end_safety", "statement"),
          "axioms" => ["Lean.ofReduceBool"]
        }
      }
    )
    assert_invalid(reduce, /disallowed axioms|do not match binding/, binding_checker: checker)
  end

  def test_r2_unproved_premise_is_not_accepted_as_discharged
    unproved = copy(manifest)
    link = unproved.fetch("link_segments").first
    link.fetch("assumptions") << {
      "id" => "fake-proved-premise",
      "kind" => "proved",
      "status" => "discharged",
      "text" => "A premise that is actually a definition, not a theorem.",
      "theorem" => "Rails.ProofComposition.WithinBalance",
      "source" => "Rails/ProofComposition.lean"
    }
    statement = "Rails.ProofComposition.WithinBalance (totalDays : Nat) (s : ConcreteState totalDays) : Prop"
    unproved.fetch("theorem_bindings")["Rails.ProofComposition.WithinBalance"] = {
      "theorem" => "Rails.ProofComposition.WithinBalance",
      "source" => "Rails/ProofComposition.lean",
      "declaration_kind" => "theorem",
      "statement" => statement,
      "statement_sha256" => Digest::SHA256.hexdigest(statement),
      "axioms" => [],
      "conclusion_markers" => ["WithinBalance"]
    }
    assert_invalid(unproved, /not declared as theorem/)
  end

  def test_r2_statement_type_and_hash_mismatch_are_rejected
    missing_assumption = copy(manifest)
    missing_assumption.fetch("theorem_bindings")
                       .fetch("Rails.ProofComposition.createProgram_end_to_end_safety")
                       .fetch("assumption_markers") << "not-a-real-premise"
    assert_invalid(missing_assumption, /does not contain its assumption/)

    wrong_statement = copy(manifest)
    binding = wrong_statement.fetch("theorem_bindings").fetch("Rails.ProofComposition.createProgram_end_to_end_safety")
    binding["statement"] = binding.fetch("statement").sub("WithinBalance", "True")
    assert_invalid(wrong_statement, /stale statement_sha256/)

    stable = copy(manifest)
    binding = stable.fetch("theorem_bindings").fetch("Rails.ProofComposition.createProgram_end_to_end_safety")
    binding["statement_sha256"] = Digest::SHA256.hexdigest(binding.fetch("statement"))
    checker = fake_binding_checker(
      stable,
      overrides: {
        "Rails.ProofComposition.createProgram_end_to_end_safety" => {
          "statement" => "Nat.add_comm : Nat → Nat → Prop",
          "axioms" => ["propext"]
        }
      }
    )
    assert_invalid(stable, /does not match its manifest binding/, binding_checker: checker)
  end

  # ------------------------------------------------------------- same spec R1

  def test_r3_fake_dual_report_without_execution_evidence_is_rejected
    report = validate_with_fake(manifest)
    fake = {
      "spec_id" => report.dig("same_specification", "spec_id"),
      "paths" => {
        "compiler_free" => { "status" => "ok" },
        "compiler_backed" => { "status" => "ok" }
      },
      "runtime" => { "status" => "equivalent" },
      "lean" => { "status" => "passed" }
    }
    error = assert_raises(P::InvalidComposition) do
      P.verify_same_specification!(report, fake, root: ROOT, reexecute: false, attestation_key: KEY)
    end
    assert_match(/no spec binding|no execution attestation/, error.message)
  end

  def test_r1_signed_attestation_binds_spec_properties_input_artifacts_results_and_hashes
    manifest_report = validate_with_fake(manifest)
    dual = signed_dual
    verified = P.verify_same_specification!(
      manifest_report, dual, root: ROOT, reexecute: false, attestation_key: KEY
    )
    assert_equal "same_spec_verified", verified.fetch("status")
    assert_equal "signed_attestation", verified.fetch("mode")
    assert_equal "equivalent", verified.dig("runtime", "status")
    assert_equal "passed", verified.dig("lean", "status")
    assert_equal %w[compiler_free compiler_backed], verified.fetch("paths")
    P::PATH_IDS.each do |id|
      attestation = verified.fetch("attestations").fetch(id)
      assert_equal "verified", attestation.fetch("signature")
      assert_match(/\A[0-9a-f]{64}\z/, attestation.fetch("results_sha256"))
      assert_match(/\A[0-9a-f]{64}\z/, attestation.fetch("output_sha256"))
      assert(attestation.fetch("command").any?)
    end
    refute_equal verified.dig("attestations", "compiler_free", "run_id"),
                 verified.dig("attestations", "compiler_backed", "run_id")
  end

  def test_r3_negative_dual_reports_are_rejected
    manifest_report = validate_with_fake(manifest)
    dual = signed_dual
    P.verify_same_specification!(manifest_report, dual, root: ROOT, reexecute: false, attestation_key: KEY)

    mutations = {
      "unlinked theorem" => ->(row) { row.dig("paths", "compiler_backed", "theorem_links")["header_linked"] = false },
      "invented theorem" => ->(row) { row.dig("paths", "compiler_backed", "theorem_links")["required"] = ["False.claim"] },
      "unrelated command" => ->(row) { row.dig("paths", "compiler_free")["command"] = ["echo", "ok"] },
      "reported failure" => ->(row) { row.dig("paths", "compiler_free")["exit_status"] = 1 },
      "different parent run" => ->(row) { row["run_id"] = "another-run" },
      "different report commit" => ->(row) { row["repository"]["commit"] = "0" * 40 },
      "fabricated count" => ->(row) { row["runtime"]["vectors_checked"] = 0 },
      "unrelated claim" => ->(row) { row["claim"] = { "property" => "whole-program equivalence" } },
      "changed target" => ->(row) { row["spec"]["property_theorems"] = ["False.claim"] },
      "missing execution" => ->(row) { row.fetch("paths").fetch("compiler_free").delete("execution") },
      "missing signature" => ->(row) { row.dig("paths", "compiler_free", "execution").delete("signature") },
      "failed path" => ->(row) { row.fetch("paths").fetch("compiler_free")["status"] = "unknown" },
      "failed lean" => ->(row) { row.fetch("lean")["status"] = "failed" },
      "tampered result" => ->(row) { row.dig("paths", "compiler_free", "results", 0)["value"] = "tampered" },
      "reused run id" => lambda do |row|
        row.dig("paths", "compiler_backed", "execution")["run_id"] =
          row.dig("paths", "compiler_free", "execution", "run_id")
      end,
      "different input set" => lambda do |row|
        row.dig("paths", "compiler_free", "execution", "input_domain")["vector_ids"] =
          row.dig("paths", "compiler_free", "execution", "input_domain", "vector_ids").drop(1)
      end,
      "different commit" => ->(row) { row.dig("paths", "compiler_free", "execution", "repository")["commit"] = "0" * 40 },
      "different artifact" => lambda do |row|
        row.dig("paths", "compiler_backed", "execution", "implementation")["sha256"] = "0" * 64
      end,
      "different spec content" => ->(row) { row.fetch("spec")["sha256"] = "1" * 64 },
      "wrong spec id" => ->(row) { row["spec_id"] = "another-spec" }
    }
    mutations.each do |name, mutation|
      broken = copy(dual)
      mutation.call(broken)
      assert_raises(P::InvalidComposition, "#{name} should be rejected") do
        P.verify_same_specification!(manifest_report, broken, root: ROOT, reexecute: false, attestation_key: KEY)
      end
    end
  end

  def test_r3_ambiguous_result_rows_are_not_evidence
    vector = { "id" => "example", "expected" => nil }
    validate = ->(v, row) { P.validate_execution_results!({}, "compiler_free", { "results" => [row] }, [v]) }
    validate.call(vector, { "id" => "example", "value" => nil })
    assert_raises(P::InvalidComposition) { validate.call(vector, { "id" => "example" }) }
    assert_raises(P::InvalidComposition) do
      validate.call(vector.merge("expected" => 1), { "id" => "example", "value" => 1.0 })
    end
    pre = { "id" => "example", "precondition" => { "error" => "ArgumentError" } }
    assert_raises(P::InvalidComposition) { validate.call(pre, { "id" => "example", "error" => "NotArgumentError" }) }
  end

  def test_r3_same_spec_id_with_different_spec_content_is_rejected
    directory = Dir.mktmpdir("proof-composition-spec-", ROOT)
    begin
      modified_path = File.join(directory, "authorization_modified.json")
      modified = P.load(File.join(ROOT, "test/fixtures/evaluation/bidirectional/authorization.json"))
      modified.fetch("vectors").first["expected"] = !modified.fetch("vectors").first.fetch("expected")
      File.write(modified_path, JSON.pretty_generate(modified) + "\n")
      relative = modified_path.delete_prefix("#{ROOT}/")
      modified_dual = signed_dual(spec_path: relative)
      error = assert_raises(P::InvalidComposition) do
        P.verify_specification!(
          spec_path: "test/fixtures/evaluation/bidirectional/authorization.json",
          dual_report: modified_dual,
          root: ROOT,
          reexecute: false,
          attestation_key: KEY
        )
      end
      assert_match(/spec content hash|spec file hash|different spec/, error.message)
    ensure
      FileUtils.remove_entry(directory) if File.directory?(directory)
    end
  end

  def test_r1_trusted_reexecution_compares_a_fresh_run_and_rejects_reuse
    manifest_report = validate_with_fake(manifest)
    dual = signed_dual(run_id: "reported")
    executor = lambda do |spec, root:, spec_path:, attestation_key:|
      A.dual_path(spec, root: root, spec_path: spec_path, attestation_key: attestation_key,
                  run_id: "fresh", clock: fixed_clock, runner: fake_runner, lean_runner: fake_lean_runner)
    end
    verified = P.verify_same_specification!(
      manifest_report, dual, root: ROOT, trusted_executor: executor, attestation_key: KEY
    )
    assert_equal "trusted_reexecution", verified.fetch("mode")
    assert_equal "same_spec_verified", verified.fetch("status")
    assert_equal "verified", verified.dig("attestations", "compiler_free", "signature")
    bad = copy(dual)
    bad.dig("paths", "compiler_free", "execution", "signature")["value"] = "a" * 64
    assert_raises(P::InvalidComposition) do
      P.verify_same_specification!(manifest_report, bad, root: ROOT, trusted_executor: executor, attestation_key: KEY)
    end
    replay_only = P.verify_same_specification!(manifest_report, bad, root: ROOT, trusted_executor: executor)
    assert_equal "not_checked", replay_only.dig("attestations", "compiler_free", "signature")

    changed = copy(dual)
    path = changed.fetch("paths").fetch("compiler_free")
    path["command"] = path.fetch("execution")["command"] = ["echo", "not the recorded harness"]
    error = assert_raises(P::InvalidComposition) do
      P.verify_same_specification!(manifest_report, changed, root: ROOT, trusted_executor: executor)
    end
    assert_match(/command/, error.message)

    reuse = lambda do |_spec, root:, spec_path:, attestation_key:|
      A.dual_path(P.load(File.join(root, spec_path)), root: root, spec_path: spec_path,
                  attestation_key: attestation_key, run_id: "reported", clock: fixed_clock,
                  runner: fake_runner, lean_runner: fake_lean_runner)
    end
    error = assert_raises(P::InvalidComposition) do
      P.verify_same_specification!(
        manifest_report, dual, root: ROOT, trusted_executor: reuse, attestation_key: KEY
      )
    end
    assert_match(/reused the reported run id/, error.message)
  end

  def test_r1_missing_attestation_key_and_unsigned_attestation_are_rejected
    manifest_report = validate_with_fake(manifest)
    dual = signed_dual
    error = assert_raises(P::InvalidComposition) do
      P.verify_same_specification!(manifest_report, dual, root: ROOT, reexecute: false)
    end
    assert_match(/trusted re-execution or a nonempty attestation key/, error.message)

    unsigned = signed_dual(key: nil)
    error = assert_raises(P::InvalidComposition) do
      P.verify_same_specification!(manifest_report, unsigned, root: ROOT, reexecute: false, attestation_key: KEY)
    end
    assert_match(/unsigned/, error.message)

    tampered = copy(dual)
    tampered.dig("paths", "compiler_free", "execution", "signature")["value"] = "0" * 64
    error = assert_raises(P::InvalidComposition) do
      P.verify_same_specification!(manifest_report, tampered, root: ROOT, reexecute: false, attestation_key: KEY)
    end
    assert_match(/signature is invalid/, error.message)
  end

  def test_r1_real_same_specification_reexecutes_both_paths_with_real_lean
    skip "lake is not on PATH" unless lake_available?

    manifest_report = real_report
    spec_path = manifest_report.dig("same_specification", "spec_path")
    spec = P.load(File.join(ROOT, spec_path))
    dual = A.dual_path(spec, root: ROOT, spec_path: spec_path)
    verified = P.verify_same_specification!(manifest_report, dual, root: ROOT, reexecute: true)
    assert_equal "same_spec_verified", verified.fetch("status")
    assert_equal "trusted_reexecution", verified.fetch("mode")
    assert_equal %w[compiler_backed compiler_free], verified.fetch("paths").sort
    assert(verified.dig("compiler_backed", "theorem_links", "header_linked"))
    assert_empty verified.dig("compiler_free", "theorem_links", "required")
    assert_equal false, manifest_report.dig("assurance", "compiler_free", "is_proof")
  end

  # ------------------------------------------------------------- R4 evidence

  def test_r4_limited_create_approve_flow_runs_both_paths_with_real_lean
    skip "lake is not on PATH" unless lake_available?

    spec = P.load(File.join(ROOT, CREATE_APPROVE_SPEC))
    dual = A.dual_path(spec, root: ROOT, spec_path: CREATE_APPROVE_SPEC)
    assert_equal "verified_bounded", dual.fetch("status")
    assert_equal "equivalent", dual.dig("runtime", "status")
    assert_equal "passed", dual.dig("lean", "status")
    assert_equal [201, 0], dual.dig("paths", "compiler_backed", "results", 0, "value")
    assert_equal [200, 3], dual.dig("paths", "compiler_free", "results", 3, "value")

    verified = P.verify_specification!(
      spec_path: CREATE_APPROVE_SPEC,
      dual_report: dual,
      root: ROOT,
      reexecute: true
    )
    assert_equal "same_spec_verified", verified.fetch("status")
    assert_equal "trusted_reexecution", verified.fetch("mode")
    refute verified.dig("compiler_free", "theorem_links", "proved")
    assert(verified.dig("compiler_backed", "theorem_links", "header_linked"))

    evidence = P.load(EVIDENCE)
    assert_equal "rails_formal_create_approve_dual_path_evidence", evidence.fetch("kind")
    assert_equal verified.fetch("spec_document_sha256"), evidence.dig("spec", "document_sha256")
    assert_equal "same_spec_verified", evidence.dig("same_specification", "status")
    assert_equal false, evidence.dig("manifest", "compiler_free_is_proof")
    assert_equal "tested_replay", evidence.dig("manifest", "real_ruby_correspondence", "kind")
    assert_equal "passed", evidence.dig("rails_replay", "status")
    assert_rails_observations(JSON.parse(evidence.dig("rails_replay", "stdout_tail").lines.last))
    assert_equal "fail_closed", evidence.dig("manifest", "dependency_gate")
    assert_operator evidence.dig("proof_chain", "conditional_assumptions").length, :>, 0
  end

  def test_r4_real_rails_replay_of_limited_create_approve_flow_when_bundle_available
    skip "Rails bundle is not installed" unless rails_bundle_available?

    actions = [
      { "type" => "create_request", "actor_id" => 1, "employee_id" => 1, "request_id" => 1,
        "days" => 3, "idempotency_key" => "proof-composition-r4",
        "expected_status" => 201, "expected_used" => 0,
        "expected_effects" => %w[
          employee_read transaction_begin employee_read request_read request_insert
          audit_insert transaction_commit
        ] },
      { "type" => "approve", "actor_id" => 10, "request_id" => 1, "days" => 3,
        "expected_status" => 200, "expected_used" => 3 }
    ]
    stdout, stderr, status = Open3.capture3(
      rails_environment, RbConfig.ruby, "-rbundler/setup", "rails_example/test/replay_rails_scenario.rb",
      "--actions", JSON.generate(actions), "--total", "10", chdir: ROOT
    )
    assert status.success?, "#{stdout}\n#{stderr}"
    result = JSON.parse(stdout.lines.last)
    assert_rails_observations(result)
  end

  def assert_rails_observations(result)
    assert_equal "rails_replayed", result.fetch("result")
    assert_equal 2, result.fetch("steps")
    spec = P.load(File.join(ROOT, CREATE_APPROVE_SPEC))
    vectors = spec.fetch("vectors").to_h { |v| [v.fetch("id"), v] }
    expected = vectors.values_at("create-fits", "approve-fits")
    assert_equal [[10, 0, 3], [10, 0, 3, false]], expected.map { |v| v.fetch("args") }
    rows = result.fetch("runtime_observations")
    assert_equal %w[create_request approve], rows.map { |r| r.fetch("operation") }
    assert_equal expected.map { |v| v.fetch("expected") }, rows.map { |r| r.values_at("status", "used") }
    assert_equal [[], [1]], rows.map { |r| r.fetch("approved_request_ids") }
    assert_equal [nil, 10], rows.map { |r| r.fetch("request_rows").first.fetch("approved_by_id") }
    rows.each do |row|
      assert_equal false, row.fetch("transaction_open")
      assert_equal "transaction_commit", row.fetch("effects").last
      assert_equal [[1, 1, 3]], row.fetch("request_rows").map { |req| req.values_at("id", "employee_id", "requested_days") }
    end
    assert_equal %w[leave_requested leave_approved], result.fetch("audit_events")
    assert_equal expected.last.fetch("expected"), result.values_at("last_status", "used")
  end

  # ------------------------------------------------------------ R5 boundaries

  def test_r5_dependencies_are_judged_individually_and_fail_closed
    report = validate_with_fake(manifest)
    assert_equal P::DEPENDENCY_IDS, report.dig("dependencies", "issues").map { |row| row.fetch("id") }
    assert_equal "fail_closed", report.dig("dependencies", "gate")
    refute_empty report.dig("dependencies", "open_ids")

    not_closed = copy(manifest)
    not_closed.fetch("dependencies").fetch("7")["fail_closed"] = false
    assert_invalid(not_closed, /must fail closed/)

    fake_resolved = copy(manifest)
    fake_resolved.fetch("dependencies").fetch("7")["status"] = "resolved"
    assert_invalid(fake_resolved, /needs a pinned evidence artifact/)

    removed = copy(manifest)
    removed.fetch("dependencies").delete("53")
    assert_invalid(removed, /dependencies is missing/)

    unknown = copy(manifest)
    unknown.fetch("dependencies").fetch("44")["status"] = "unknown"
    unknown.fetch("dependencies").fetch("44")["fail_closed"] = true
    assert_equal "bounded_with_contracts", validate_with_fake(unknown).fetch("status")
  end

  def test_r5_evidence_verification_mutations_and_whole_program_claims_are_rejected
    no_pin = copy(manifest)
    no_pin.fetch("layers").first.fetch("artifacts").first.delete("sha256")
    assert_invalid(no_pin, /must pin a sha256 digest/)

    string_artifact = copy(manifest)
    string_artifact.fetch("layers").first.fetch("artifacts")[0] =
      string_artifact.fetch("layers").first.fetch("artifacts")[0].fetch("path")
    assert_invalid(string_artifact, /must pin a sha256 digest/)

    stale = copy(manifest)
    stale.fetch("layers").first.fetch("artifacts").first["sha256"] = "0" * 64
    assert_invalid(stale, /missing or stale artifacts/)

    no_boundary = copy(manifest)
    no_boundary.fetch("link_segments").first.fetch("assumptions").first.delete("boundary")
    assert_invalid(no_boundary, /must name its boundary/)

    wrong_boundary = copy(manifest)
    wrong_boundary.fetch("properties").first.fetch("assumptions").first["boundary"] = "ruby-mri"
    assert_invalid(wrong_boundary, /does not match boundary/)

    no_domain = copy(manifest)
    no_domain.fetch("properties").first.delete("input_domain")
    assert_invalid(no_domain, /needs a nonempty input_domain/)

    overclaim = copy(manifest)
    overclaim.fetch("claim")["new_whole_program_equivalence"] = true
    assert_invalid(overclaim, /may not claim whole-program equivalence/)

    free_proof = copy(manifest)
    free_proof.fetch("assurance").fetch("compiler_free")["is_proof"] = true
    assert_invalid(free_proof, /must not claim is_proof=true/)

    predeclared = copy(manifest)
    predeclared.fetch("same_specification")["status"] = "same_spec_verified"
    assert_invalid(predeclared, /must not predeclare same_spec_verified/)
  end

  # -------------------------------------------------------- optional replays

  def test_real_action_pack_replay_reaches_generated_cores
    skip "rails_example is missing" unless File.directory?(File.join(ROOT, "rails_example"))
    skip "Bundler/Rails gems are not installed" unless File.file?(File.join(ROOT, "rails_example/Gemfile.lock"))

    stdout, stderr, status = Open3.capture3(
      rails_environment, RbConfig.ruby, "-rbundler/setup", "rails_example/test/action_pack_test.rb",
      chdir: ROOT
    )
    unless status.success?
      combined = "#{stdout}\n#{stderr}"
      skip "Rails bundle unavailable: #{combined.lines.first.to_s.strip}" if
        combined.match?(/Bundler::GemNotFound|Bundler::GemfileNotFound|Could not find .* in locally installed gems|cannot load such file -- action_controller/)
      flunk "Rails Action Pack replay failed:\n#{combined}"
    end
    assert_includes stdout, "ACTION PACK REQUEST TESTS PASSED"
  end

  def test_real_postgresql_relational_replay_when_configured
    dsn = ENV["RAILS_FORMAL_POSTGRES_DSN"].to_s
    skip "RAILS_FORMAL_POSTGRES_DSN is not set" if dsn.empty?
    assert system(RbConfig.ruby, "-e", "require 'pg'", out: File::NULL, err: File::NULL),
           "PostgreSQL was configured but the pg driver is unavailable"

    environment = ENV.to_h
    %w[BUNDLE_PATH BUNDLE_APP_CONFIG BUNDLE_FROZEN BUNDLE_FORCE_RUBY_PLATFORM].each { |name| environment.delete(name) }
    environment.delete("BUNDLE_GEMFILE")
    environment.delete("RUBYOPT")
    stdout, stderr, status = Open3.capture3(
      environment, RbConfig.ruby, "rails_example/test/postgres_active_record_differential.rb",
      chdir: ROOT
    )
    result = JSON.parse(stdout)
    refute_equal "blocked_external", result.fetch("status"), result["reason"]
    assert status.success?, "#{stdout}\n#{stderr}"
    assert_equal "passed", result.fetch("status")
    assert_equal false, result.fetch("cross_backend_inference")
    fixture = JSON.parse(File.read(File.join(ROOT, "test/fixtures/contracts/rails_sql_differential.json")))
    expected = fixture.fetch("queries")
    assert_includes expected.map { |q| q.fetch("name") }, "text_keys_preserve_type"
    assert_equal expected.map { |q| q.fetch("name") }.sort, result.fetch("queries").keys.sort
    expected.each do |query|
      name = query.fetch("name")
      observed = result.fetch("queries").fetch(name)
      assert query.fetch("expected").eql?(observed.fetch("rows")), "#{name}: #{observed.inspect}"
      assert_equal true, observed.fetch("match"), name
    end
    assert_equal({ "primary_key_duplicate" => "23505", "unique_request_key_duplicate" => "23505",
                   "foreign_key_violation" => "23503" },
                 result.fetch("constraints").transform_values { |item| item.fetch("sqlstate") })
  end

  private

  def rails_environment
    environment = ENV.to_h
    %w[BUNDLE_PATH BUNDLE_APP_CONFIG BUNDLE_FROZEN BUNDLE_FORCE_RUBY_PLATFORM].each { |name| environment.delete(name) }
    environment["BUNDLE_GEMFILE"] = File.join(ROOT, "rails_example/Gemfile")
    ruby_bin = File.dirname(RbConfig.ruby)
    environment["PATH"] = [ruby_bin, environment["PATH"]].compact.join(File::PATH_SEPARATOR)
    if Gem.win_platform? && File.directory?("C:/Ruby34-x64/msys64/ucrt64/bin")
      environment["PATH"] = ["C:/Ruby34-x64/msys64/ucrt64/bin", environment["PATH"]].join(File::PATH_SEPARATOR)
    end
    environment
  end

  def rails_bundle_available?
    _stdout, _stderr, status = Open3.capture3(
      rails_environment, RbConfig.ruby, "-rbundler/setup", "-e", "require 'action_controller'", chdir: ROOT
    )
    status.success?
  end
end
