# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/external_verification"

class ExternalVerificationTest < Minitest::Test
  EV = RailsFormal::ExternalVerification
  PC = RailsFormal::PolicyCertificate
  COMP = RailsFormal::PolicyComposition
  ROOT = File.expand_path("..", __dir__)
  TYPES = { "a" => "bool", "b" => "bool" }.freeze
  STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze

  UNSAT_QUERY = <<~SMT
    (set-logic QF_LIA)
    (declare-const x Int)
    (assert (> x 0))
    (assert (< x 0))
    (check-sat)
  SMT
  SAT_QUERY = <<~SMT
    (set-logic QF_LIA)
    (declare-const x Int)
    (assert (= x 5))
    (check-sat)
    (get-model)
  SMT
  UNKNOWN_QUERY = <<~SMT
    (set-option :rlimit 1)
    (set-logic QF_BV)
    (declare-const x (_ BitVec 32))
    (declare-const y (_ BitVec 32))
    (define-fun v2 () (_ BitVec 32) (bvmul x (_ bv13 32)))
    (define-fun v3 () (_ BitVec 32) (bvadd v2 y))
    (define-fun v4 () (_ BitVec 32) (bvxor v3 (_ bv37 32)))
    (assert (distinct v4 (bvxor (bvadd (bvmul x (_ bv13 32)) y) (_ bv37 32))))
    (check-sat)
  SMT

  def lake_available?
    system("lake --version", out: File::NULL, err: File::NULL)
  end

  def z3_executable
    ENV["Z3_BIN"].to_s.empty? ? "z3" : ENV["Z3_BIN"]
  end

  def z3_available?
    system(z3_executable, "--version", out: File::NULL, err: File::NULL)
  end

  def node(id, depends_on: [], axioms: [], assumptions: [], contracts: [], unresolved_assumptions: [],
           unresolved_contracts: [])
    {
      "id" => id,
      "verification_type" => "lean_kernel",
      "axioms" => axioms,
      "assumptions" => assumptions,
      "discharged_assumptions" => [],
      "contracts" => contracts,
      "unresolved_assumptions" => unresolved_assumptions,
      "unresolved_contracts" => unresolved_contracts,
      "depends_on" => depends_on
    }
  end

  def test_c1_inventory_covers_all_types_versions_and_inspectability
    inventory = EV.inventory(tool_versions: {
      "lean" => "leanprover/lean4:v4.36.0",
      "ruby" => "4.0.10",
      "z3" => "5.1.0"
    })
    assert_equal "rails_formal_verification_inventory", inventory.fetch("kind")
    assert_equal EV::INVENTORY_KIND, inventory.fetch("kind")

    types = inventory.fetch("entries").map { |entry| entry.fetch("verification_type") }.uniq
    %w[lean_kernel smt_proof smt_countermodel external_checker execution_evidence].each do |type|
      assert_includes types, type
    end

    entries = inventory.fetch("entries").to_h { |entry| [entry.fetch("id"), entry] }
    lean = entries.fetch("lean-kernel-policy-translation")
    assert_equal "leanprover/lean4:v4.36.0", lean.fetch("version")
    assert_equal "lean_kernel", lean.fetch("verification_type")
    assert_equal true, lean.dig("inspection", "independent_checker")
    assert_equal true, lean.dig("inspection", "certificate_independently_checked")
    refute_empty lean.dig("inspection", "inspectable_fields")

    smt = entries.fetch("z3-smt-proof")
    assert_equal "5.1.0", smt.fetch("version")
    assert_equal false, smt.dig("inspection", "independent_checker")
    assert_equal false, smt.dig("inspection", "proof_externally_checked")
    assert_equal true, smt.dig("inspection", "externally_trusted")

    countermodel = entries.fetch("z3-smt-countermodel")
    assert_equal true, countermodel.dig("inspection", "witness_recheckable")
    assert_includes countermodel.dig("inspection", "inspectable_fields"), "model_sha256"

    native = entries.fetch("external-checker-native-attestation")
    assert_equal "external_checker", native.fetch("verification_type")
    assert_equal false, native.dig("inspection", "proof_externally_checked")
    assert_includes native.dig("inspection", "source_keys").first.fetch("allowed_tools"), "cbmc"

    execution = entries.fetch("execution-evidence-record")
    assert_includes execution.dig("inspection", "inspectable_fields"), "log_sha256"

    assert_match(/\A[0-9a-f]{64}\z/, inventory.fetch("inventory_sha256"))
    assert_equal EV.digest_json(inventory.fetch("entries")), inventory.fetch("inventory_sha256")
    assert_equal "5.1.0", inventory.dig("tool_versions", "z3")
  end

  def test_c2_missing_certificate_is_explicit_external_trust_never_proof
    optional = EV.verify_certificate(nil, expected_proposition: "some proposition", required: false)
    assert_equal "external_trust_unchecked", optional.fetch("status")
    assert_equal false, optional.fetch("check")
    assert_equal false, optional.fetch("proof_proved")
    assert_equal false, optional.fetch("certificate_present")
    refute_empty optional.fetch("external_trust")
    assert_equal "external_trust_only", optional.fetch("guarantee")

    required = EV.verify_certificate(nil, expected_proposition: "some proposition", required: true)
    assert_equal "rejected", required.fetch("status")
    assert_equal "missing_certificate", required.fetch("reason")
    assert_equal false, required.fetch("proof_proved")
    assert_equal false, required.fetch("certificate_present")
    refute_empty required.fetch("external_trust")
  end

  def test_c2_transitive_tcb_closure_and_cycle_rejection
    nodes = [
      node("upstream", axioms: ["propext"], assumptions: ["a1"], contracts: ["c1"]),
      node("downstream", depends_on: ["upstream"], axioms: ["Quot.sound", "propext"],
           assumptions: ["a2"], contracts: ["c2"])
    ]
    tcb = EV.compute_tcb(nodes, toolchain: ["lean=4.36.0", "ruby=4.0.10"])
    assert_equal "closed", tcb.fetch("status")
    assert_equal %w[Quot.sound propext], tcb.fetch("axioms")
    assert_equal %w[a1 a2], tcb.fetch("assumptions")
    assert_equal %w[c1 c2], tcb.fetch("contracts")
    assert_equal %w[lean=4.36.0 ruby=4.0.10], tcb.fetch("toolchain")
    assert_match(/\A[0-9a-f]{64}\z/, tcb.fetch("tcb_sha256"))

    cyclic = EV.compute_tcb_report([
      node("a", depends_on: ["b"]),
      node("b", depends_on: ["a"])
    ])
    assert_equal "rejected", cyclic.fetch("status")
    assert_equal "dependency_cycle", cyclic.fetch("reason")

    unsafe = EV.compute_tcb([node("a", axioms: ["sorryAx"])])
    assert_equal "unsafe", unsafe.fetch("status")
    assert_includes unsafe.fetch("disallowed_axioms"), "sorryAx"
    error = assert_raises(EV::CheckError) { EV.ensure_tcb_closed!(unsafe) }
    assert_equal "sorry_or_unapproved_axiom", error.reason
  end

  def test_c2_policy_translation_certificate_verifies_with_real_lean_and_closes_tcb
    skip "lake is not installed" unless lake_available?

    document = PC.build("a and not(b)", types: TYPES)
    certificate = EV.build_policy_translation_certificate(document)
    proposition = EV.proposition_for_policy_translation(document)
    artifact = EV.artifact_sha_for_policy_translation(document)
    report = EV.verify_certificate(
      certificate,
      expected_proposition: proposition,
      expected_artifact_sha256: artifact,
      toolchain: ["lean=4.36.0", "ruby=4.0.10"]
    )
    assert_equal "verified", report.fetch("status"), report.inspect
    assert_equal true, report.fetch("check")
    assert_equal true, report.fetch("proof_proved")
    assert_equal true, report.fetch("certificate_present")
    assert_equal "ast_evaluators_only", report.fetch("guarantee")
    assert_equal false, report.fetch("machine_guarantee")
    assert_equal "checked", report.dig("real_toolchain", "lean", "status")
    assert_equal STANDARD_AXIOMS.sort, report.dig("real_toolchain", "lean", "axioms")

    tcb = report.fetch("tcb")
    assert_equal "closed", tcb.fetch("status")
    assert_equal STANDARD_AXIOMS.sort, tcb.fetch("axioms")
    assert_includes tcb.fetch("assumptions").join(" "), "Eligible environments satisfy"
    assert_includes tcb.fetch("contracts").join(" "), "MRI"
    assert_equal %w[lean=4.36.0 ruby=4.0.10], tcb.fetch("toolchain")
    refute_empty report.fetch("external_trust")
    refute_includes report.fetch("external_trust").join(" "), "no independent certificate"
  end

  def test_c2_policy_composition_certificate_verifies_with_real_lean
    skip "lake is not installed" unless lake_available?

    path = COMP.build_path("not(not(a)) and b", types: TYPES)
    certificate = EV.build_policy_composition_certificate(path)
    proposition = EV.proposition_for_policy_composition(path)
    artifact = EV.artifact_sha_for_policy_composition(path)
    report = EV.verify_certificate(certificate,
                                   expected_proposition: proposition,
                                   expected_artifact_sha256: artifact)
    assert_equal "verified", report.fetch("status"), report.inspect
    assert_equal true, report.fetch("proof_proved")
    assert_equal "checked", report.dig("real_toolchain", "lean", "status")
    assert_includes report.dig("real_toolchain", "lean", "theorems"), "Rails.PolicyComposition.composite_sound"
    tcb = report.fetch("tcb")
    assert_equal "closed", tcb.fetch("status")
    assert_includes tcb.fetch("assumptions").join(" "), "printer, Ripper readback"
    assert_includes tcb.fetch("contracts").join(" "), "MRI Ruby runtime"
  end

  def test_c3_different_proposition_artifact_and_mutated_proof_are_rejected
    document = PC.build("a and b", types: TYPES)
    certificate = EV.build_policy_translation_certificate(document)
    proposition = EV.proposition_for_policy_translation(document)
    artifact = EV.artifact_sha_for_policy_translation(document)

    wrong_prop = EV.verify_certificate(certificate,
                                       expected_proposition: "#{proposition} ",
                                       expected_artifact_sha256: artifact)
    assert_equal "rejected", wrong_prop.fetch("status")
    assert_equal "proposition_mismatch", wrong_prop.fetch("reason")

    wrong_artifact = EV.verify_certificate(certificate,
                                           expected_proposition: proposition,
                                           expected_artifact_sha256: "0" * 64)
    assert_equal "rejected", wrong_artifact.fetch("status")
    assert_equal "artifact_mismatch", wrong_artifact.fetch("reason")

    mutated = JSON.parse(JSON.generate(certificate))
    mutated["policy_certificate"]["derivation"] = {
      "rule" => "and",
      "left" => { "rule" => "var", "name" => "a" },
      "right" => { "rule" => "var", "name" => "missing" }
    }
    mutated_result = EV.verify_certificate(mutated,
                                           expected_proposition: proposition,
                                           expected_artifact_sha256: artifact)
    assert_equal "rejected", mutated_result.fetch("status"), mutated_result.inspect
    assert_equal "invalid_reference", mutated_result.fetch("reason")

    source = "theorem axon_179_sample : (1 + 1 : Nat) = 2 := rfl"
    lean_prop = "(1 + 1 : Nat) = 2"
    lean_certificate = EV.build_lean_theorem_certificate(
      proof_source: source,
      theorem: "axon_179_sample",
      proposition: lean_prop,
      axioms: []
    )
    changed_source = "theorem axon_179_sample : True := trivial"
    changed = JSON.parse(JSON.generate(lean_certificate))
    changed["proof_source"] = changed_source
    artifact_mismatch = EV.verify_certificate(changed, expected_proposition: lean_prop)
    assert_equal "rejected", artifact_mismatch.fetch("status")
    assert_equal "artifact_mismatch", artifact_mismatch.fetch("reason")

    changed["artifact"]["sha256"] = EV.sha256_text(changed_source)
    digest_mismatch = EV.verify_certificate(changed, expected_proposition: lean_prop)
    assert_equal "rejected", digest_mismatch.fetch("status")
    assert_equal "proof_digest_mismatch", digest_mismatch.fetch("reason")
  end

  def test_c3_real_lean_kernel_rejects_mutated_proof_and_wrong_proposition
    skip "lake is not installed" unless lake_available?

    source = "theorem axon_179_sample : (1 + 1 : Nat) = 2 := rfl"
    proposition = "(1 + 1 : Nat) = 2"
    certificate = EV.build_lean_theorem_certificate(
      proof_source: source,
      theorem: "axon_179_sample",
      proposition: proposition,
      axioms: []
    )
    report = EV.verify_certificate(certificate, expected_proposition: proposition)
    assert_equal "verified", report.fetch("status"), report.inspect
    assert_equal true, report.fetch("proof_proved")
    assert_equal [], report.dig("real_toolchain", "lean", "axioms")
    assert_equal "closed", report.dig("tcb", "status")

    wrong_type_source = "theorem axon_179_sample : True := trivial"
    wrong_type = JSON.parse(JSON.generate(certificate))
    wrong_type["proof_source"] = wrong_type_source
    wrong_type["artifact"]["sha256"] = EV.sha256_text(wrong_type_source)
    wrong_type["proof"]["proof_source_sha256"] = EV.sha256_text(wrong_type_source)
    wrong_type_result = EV.verify_certificate(wrong_type, expected_proposition: proposition)
    assert_equal "rejected", wrong_type_result.fetch("status"), wrong_type_result.inspect
    assert_equal "proposition_mismatch", wrong_type_result.fetch("reason")

    broken_source = "theorem axon_179_sample : (1 + 1 : Nat) = 3 := rfl"
    broken = JSON.parse(JSON.generate(certificate))
    broken["proof_source"] = broken_source
    broken["artifact"]["sha256"] = EV.sha256_text(broken_source)
    broken["proof"]["proof_source_sha256"] = EV.sha256_text(broken_source)
    broken_result = EV.verify_certificate(broken, expected_proposition: proposition)
    assert_equal "rejected", broken_result.fetch("status"), broken_result.inspect
    assert_equal "lean_toolchain_rejected", broken_result.fetch("reason")
  end

  def test_c3_cycle_unresolved_assumptions_and_missing_dependency_are_rejected
    document = PC.build("a and b", types: TYPES)
    certificate = EV.build_policy_translation_certificate(document)
    proposition = EV.proposition_for_policy_translation(document)

    unresolved = JSON.parse(JSON.generate(certificate))
    unresolved["proof"]["assumptions"] = ["missing_external_lemma"]
    unresolved["proof"]["unresolved_assumptions"] = ["missing_external_lemma"]
    unresolved_result = EV.verify_certificate(unresolved, expected_proposition: proposition)
    assert_equal "rejected", unresolved_result.fetch("status")
    assert_equal "unresolved_assumption", unresolved_result.fetch("reason")

    unresolved_contract = JSON.parse(JSON.generate(certificate))
    unresolved_contract["proof"]["contracts"] = ["unresolved external contract"]
    unresolved_contract["proof"]["unresolved_contracts"] = ["unresolved external contract"]
    contract_result = EV.verify_certificate(unresolved_contract, expected_proposition: proposition)
    assert_equal "rejected", contract_result.fetch("status")
    assert_equal "unresolved_contract", contract_result.fetch("reason")

    cyclic = JSON.parse(JSON.generate(certificate))
    cyclic["proof"]["depends_on"] = ["dep_a"]
    cyclic["dependencies"] = [
      node("dep_a", depends_on: ["dep_b"]),
      node("dep_b", depends_on: ["dep_a"])
    ]
    cyclic_result = EV.verify_certificate(cyclic, expected_proposition: proposition)
    assert_equal "rejected", cyclic_result.fetch("status")
    assert_equal "dependency_cycle", cyclic_result.fetch("reason")

    missing = JSON.parse(JSON.generate(certificate))
    missing["proof"]["depends_on"] = ["dep_missing"]
    missing_result = EV.verify_certificate(missing, expected_proposition: proposition)
    assert_equal "rejected", missing_result.fetch("status")
    assert_equal "unknown_dependency", missing_result.fetch("reason")

    unknown_rule_result = EV.verify_certificate(
      certificate.merge("verification_type" => "mystery_checker"),
      expected_proposition: proposition
    )
    assert_equal "rejected", unknown_rule_result.fetch("status")
    assert_equal "unknown_verification_type", unknown_rule_result.fetch("reason")
  end

  def test_c2_c3_smt_proof_countermodel_and_unknown_with_real_z3
    skip "z3 is not installed" unless z3_available?

    unsat_certificate = EV.build_smt_certificate(query: UNSAT_QUERY, mode: "unsat")
    unsat_prop = EV.smt_proposition_canonical(UNSAT_QUERY, "unsat")
    unsat_artifact = EV.smt_artifact_sha(UNSAT_QUERY)
    unsat_report = EV.verify_certificate(unsat_certificate,
                                         expected_proposition: unsat_prop,
                                         expected_artifact_sha256: unsat_artifact)
    assert_equal "external_trust_only", unsat_report.fetch("status"), unsat_report.inspect
    assert_equal true, unsat_report.fetch("check")
    assert_equal false, unsat_report.fetch("proof_proved")
    assert_equal "unsat", unsat_report.dig("real_toolchain", "z3", "verdict")
    assert_equal false, unsat_report.dig("real_toolchain", "z3", "proof_independently_checked")
    refute_empty unsat_report.fetch("external_trust")
    assert_includes unsat_report.dig("tcb", "contracts").join(" "), "no independent proof checker"

    sat_certificate = EV.build_smt_certificate(query: SAT_QUERY, mode: "sat")
    sat_prop = EV.smt_proposition_canonical(SAT_QUERY, "sat")
    sat_artifact = EV.smt_artifact_sha(SAT_QUERY)
    sat_report = EV.verify_certificate(sat_certificate,
                                       expected_proposition: sat_prop,
                                       expected_artifact_sha256: sat_artifact)
    assert_equal "countermodel_recorded", sat_report.fetch("status"), sat_report.inspect
    assert_equal false, sat_report.fetch("proof_proved")
    assert_equal "sat", sat_report.dig("real_toolchain", "z3", "verdict")
    assert_includes sat_report.dig("real_toolchain", "z3", "model"), "define-fun"
    refute_empty sat_report.fetch("external_trust")

    unknown_certificate = EV.build_smt_certificate(query: UNKNOWN_QUERY, mode: "unsat",
                                                  timeout_seconds: 10)
    unknown_prop = EV.smt_proposition_canonical(UNKNOWN_QUERY, "unsat")
    unknown_artifact = EV.smt_artifact_sha(UNKNOWN_QUERY)
    unknown_result = EV.verify_certificate(unknown_certificate,
                                           expected_proposition: unknown_prop,
                                           expected_artifact_sha256: unknown_artifact)
    assert_equal "rejected", unknown_result.fetch("status"), unknown_result.inspect
    assert_equal "solver_unknown", unknown_result.fetch("reason")

    mutated_query = JSON.parse(JSON.generate(unsat_certificate))
    mutated_query["smt_query"] = UNSAT_QUERY.sub("> x 0", "> x 1")
    mutated_result = EV.verify_certificate(mutated_query,
                                           expected_proposition: unsat_prop,
                                           expected_artifact_sha256: unsat_artifact)
    assert_equal "rejected", mutated_result.fetch("status")
    assert_equal "proposition_artifact_mismatch", mutated_result.fetch("reason")
  end

  def test_c3_external_checker_and_execution_evidence_never_promote_to_proof
    checker = EV.build_external_checker_certificate(
      tool: "z3",
      version: "5.1.0",
      command: "z3 -smt2 query.smt2",
      output: "unsat\n",
      exit_code: 0,
      proposition: "placeholder"
    )
    checker_prop = EV.external_checker_proposition_canonical(checker.fetch("checker_report"))
    checker_report = EV.verify_certificate(checker, expected_proposition: checker_prop)
    assert_equal "external_trust_only", checker_report.fetch("status"), checker_report.inspect
    assert_equal true, checker_report.fetch("check")
    assert_equal false, checker_report.fetch("proof_proved")
    refute_empty checker_report.fetch("external_trust")
    assert_equal "closed", checker_report.dig("tcb", "status")

    failed_checker = EV.build_external_checker_certificate(
      tool: "z3",
      version: "5.1.0",
      command: "z3 -smt2 query.smt2",
      output: "error\n",
      exit_code: 1,
      proposition: "placeholder"
    )
    failed_prop = EV.external_checker_proposition_canonical(failed_checker.fetch("checker_report"))
    failed_report = EV.verify_certificate(failed_checker, expected_proposition: failed_prop)
    assert_equal "rejected", failed_report.fetch("status")
    assert_equal "external_checker_failed", failed_report.fetch("reason")

    execution = {
      "command" => "ruby -w test/example.rb",
      "exit_code" => 0,
      "timed_out" => false,
      "skipped" => false,
      "tool_versions" => { "ruby" => "4.0.10" },
      "commit" => "a" * 40,
      "seed" => 179,
      "input_artifact_sha256" => "b" * 64,
      "output_artifact_sha256" => "c" * 64,
      "log" => "PASS\n"
    }
    execution_prop = EV.execution_proposition_canonical(execution)
    execution_certificate = EV.build_execution_evidence_certificate(
      command: execution.fetch("command"),
      exit_code: execution.fetch("exit_code"),
      timed_out: execution.fetch("timed_out"),
      skipped: execution.fetch("skipped"),
      tool_versions: execution.fetch("tool_versions"),
      commit: execution.fetch("commit"),
      seed: execution.fetch("seed"),
      input_artifact_sha256: execution.fetch("input_artifact_sha256"),
      output_artifact_sha256: execution.fetch("output_artifact_sha256"),
      log: execution.fetch("log"),
      proposition: execution_prop
    )
    execution_report = EV.verify_certificate(execution_certificate,
                                             expected_proposition: execution_prop)
    assert_equal "execution_recorded", execution_report.fetch("status"), execution_report.inspect
    assert_equal false, execution_report.fetch("proof_proved")
    refute_empty execution_report.fetch("external_trust")

    %w[skipped timed_out].each do |flag|
      invalid_execution = execution.merge(flag => true)
      invalid_prop = EV.execution_proposition_canonical(invalid_execution)
      invalid_cert = EV.build_execution_evidence_certificate(
        command: invalid_execution.fetch("command"),
        exit_code: invalid_execution.fetch("exit_code"),
        timed_out: invalid_execution.fetch("timed_out"),
        skipped: invalid_execution.fetch("skipped"),
        tool_versions: invalid_execution.fetch("tool_versions"),
        commit: invalid_execution.fetch("commit"),
        seed: invalid_execution.fetch("seed"),
        input_artifact_sha256: invalid_execution.fetch("input_artifact_sha256"),
        output_artifact_sha256: invalid_execution.fetch("output_artifact_sha256"),
        log: invalid_execution.fetch("log"),
        proposition: invalid_prop
      )
      invalid_report = EV.verify_certificate(invalid_cert, expected_proposition: invalid_prop)
      assert_equal "rejected", invalid_report.fetch("status"), invalid_report.inspect
      expected_reason = flag == "skipped" ? "execution_skipped" : "execution_timeout"
      assert_equal expected_reason, invalid_report.fetch("reason")
    end
  end

  def test_axon_179_a1_two_individually_valid_stages_with_different_intermediate_ast_rejected
    first_path = COMP.build_path("not(not(a)) and b", types: TYPES)
    second_path = COMP.build_path("not(not(a)) or b", types: TYPES)
    first_stage = first_path.fetch("stages").fetch(0)
    second_stage = second_path.fetch("stages").fetch(1)

    assert_equal "policy_ir_normalize", COMP.check_stage!(first_stage, 0).fetch("stage_id")
    assert_equal "ruby_ast_convert", COMP.check_stage!(second_stage, 1).fetch("stage_id")
    refute_equal first_stage.fetch("output_sha256"), second_stage.fetch("input_sha256")

    certificate = EV.build_policy_composition_certificate(first_path)
    proposition = EV.proposition_for_policy_composition(first_path)
    artifact = EV.artifact_sha_for_policy_composition(first_path)
    combined = JSON.parse(JSON.generate(first_path))
    combined["stages"] = [first_stage, second_stage]
    bad_certificate = JSON.parse(JSON.generate(certificate))
    bad_certificate["policy_path"] = combined

    result = EV.verify_certificate(bad_certificate,
                                   expected_proposition: proposition,
                                   expected_artifact_sha256: artifact)
    assert_equal "rejected", result.fetch("status"), result.inspect
    assert_equal "intermediate_digest_mismatch", result.fetch("reason")
  end

  def test_axon_179_a1_upstream_axiom_semantics_and_contract_changes_invalidate_and_recompute_tcb
    document = COMP.build_path("not(not(a)) and b", types: TYPES)
    model = EV.build_invalidation_model(document, toolchain: ["lean=4.36.0", "ruby=4.0.10"])
    baseline_tcb = model.fetch("tcb")
    assert_equal "closed", baseline_tcb.fetch("status")
    baseline_outputs = model.fetch("nodes").to_h do |entry|
      [entry.fetch("id"), entry["artifact_sha256"]]
    end

    normalize_node = model.fetch("nodes").find { |entry| entry.fetch("id") == "policy_ir_normalize" }
    changes = {
      "axioms" => [*STANDARD_AXIOMS, "Axon179.unapproved_axiom"],
      "semantics_version" =>
        EV.canonical_json({
          "source_version" => "rails.policy_expression.boolean.v1",
          "target_version" => "rails.policy_expression.boolean.normalized.v2"
        }),
      "external_contract" => normalize_node.fetch("external_contract") + ["Axon179 additional external contract"]
    }
    expected_reasons = {
      "axioms" => "upstream_axioms_changed",
      "semantics_version" => "upstream_semantics_version_changed",
      "external_contract" => "upstream_external_contract_changed"
    }

    changes.each do |field, value|
      report = EV.apply_upstream_change(model, node_id: "policy_ir_normalize",
                                               field: field, value: value)
      assert_equal "evaluated", report.fetch("status"), "#{field}: #{report.inspect}"
      assert_equal true, report.fetch("downstream_outputs_unchanged"), field
      assert_equal 3, report.dig("counts", "invalidated"), field
      assert_equal 0, report.dig("counts", "reusable"), field
      assert_equal true, report.fetch("tcb_recomputed"), field
      assert_equal true, report.fetch("tcb_changed"), field
      refute_equal baseline_tcb.fetch("tcb_sha256"), report.dig("tcb", "tcb_sha256"), field
      assert_equal baseline_outputs,
                   report.fetch("downstream_outputs").transform_values { |entry| entry.fetch("output_sha256") },
                   field

      by_id = report.fetch("invalidated").to_h { |entry| [entry.fetch("id"), entry] }
      normalize_reasons = by_id.fetch("policy_ir_normalize_evidence")
                                 .fetch("reasons").map { |entry| entry.fetch("reason") }
      assert_includes normalize_reasons, expected_reasons.fetch(field), field
      convert_reasons = by_id.fetch("ruby_ast_convert_evidence")
                             .fetch("reasons").map { |entry| entry.fetch("reason") }
      assert_includes convert_reasons, "dependency_invalidated", field
      composition_reasons = by_id.fetch("policy_path_composition_evidence")
                                 .fetch("reasons").map { |entry| entry.fetch("reason") }
      assert_includes composition_reasons, "dependency_invalidated", field

      case field
      when "axioms"
        assert_includes report.fetch("tcb_axioms"), "Axon179.unapproved_axiom"
        assert_includes report.fetch("disallowed_axioms"), "Axon179.unapproved_axiom"
        assert_equal "unsafe", report.fetch("tcb_status")
      when "semantics_version"
        assert_includes report.fetch("tcb_semantics_versions"),
                        EV.canonical_json({
                          "source_version" => "rails.policy_expression.boolean.v1",
                          "target_version" => "rails.policy_expression.boolean.normalized.v2"
                        })
      when "external_contract"
        assert_includes report.fetch("tcb_contracts"), "Axon179 additional external contract"
      end
    end

    stage2_change = EV.apply_upstream_change(
      model,
      node_id: "ruby_ast_convert",
      field: "axioms",
      value: [*STANDARD_AXIOMS, "Axon179.stage2_axiom"]
    )
    assert_equal ["policy_ir_normalize_evidence"],
                 stage2_change.fetch("reusable").map { |entry| entry.fetch("id") }
    assert_equal %w[policy_path_composition_evidence ruby_ast_convert_evidence],
                 stage2_change.fetch("invalidated").map { |entry| entry.fetch("id") }.sort
    assert_includes stage2_change.fetch("tcb_axioms"), "Axon179.stage2_axiom"
  end

  def test_cli_help_inventory_closure_and_invalidation
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, "tools/external_verification.rb", "--help", chdir: ROOT)
    assert status.success?, stderr
    assert_includes stdout, "Usage:"

    inventory_out, inventory_err, inventory_status =
      Open3.capture3(RbConfig.ruby, "tools/external_verification.rb", "inventory", chdir: ROOT)
    assert inventory_status.success?, inventory_err
    assert_equal EV::INVENTORY_KIND, JSON.parse(inventory_out).fetch("kind")

    Dir.mktmpdir("axon179-cli") do |directory|
      document = PC.build("a and b", types: TYPES)
      certificate = EV.build_policy_translation_certificate(document)
      certificate_path = File.join(directory, "certificate.json")
      File.write(certificate_path, JSON.generate(certificate), encoding: "utf-8")
      rejected_out, rejected_err, rejected_status = Open3.capture3(
        RbConfig.ruby, "tools/external_verification.rb", "verify",
        "--certificate", certificate_path, "--proposition", "wrong", chdir: ROOT
      )
      assert_equal 1, rejected_status.exitstatus, rejected_err
      rejected_report = JSON.parse(rejected_out)
      assert_equal "rejected", rejected_report.fetch("status")
      assert_equal "proposition_mismatch", rejected_report.fetch("reason")

      closure_path = File.join(directory, "closure.json")
      File.write(
        closure_path,
        JSON.generate({ "nodes" => [node("a", depends_on: ["b"]), node("b", depends_on: ["a"])] }),
        encoding: "utf-8"
      )
      closure_out, closure_err, closure_status = Open3.capture3(
        RbConfig.ruby, "tools/external_verification.rb", "closure",
        "--document", closure_path, chdir: ROOT
      )
      assert_equal 1, closure_status.exitstatus, closure_err
      closure_report = JSON.parse(closure_out)
      assert_equal "rejected", closure_report.fetch("status")
      assert_equal "dependency_cycle", closure_report.fetch("reason")

      path = COMP.build_path("not(not(a)) and b", types: TYPES)
      path_file = File.join(directory, "path.json")
      model_file = File.join(directory, "model.json")
      File.write(path_file, JSON.generate(path), encoding: "utf-8")
      _model_out, model_err, model_status = Open3.capture3(
        RbConfig.ruby, "tools/external_verification.rb", "model",
        "--path", path_file, "--output", model_file, chdir: ROOT
      )
      assert model_status.success?, model_err

      invalidated_out, invalidated_err, invalidated_status = Open3.capture3(
        RbConfig.ruby, "tools/external_verification.rb", "invalidate",
        "--model", model_file, "--node", "policy_ir_normalize", "--field", "axioms",
        "--value", JSON.generate([*STANDARD_AXIOMS, "Axon179.cli_axiom"]), chdir: ROOT
      )
      assert invalidated_status.success?, invalidated_err
      invalidated_report = JSON.parse(invalidated_out)
      assert_equal "evaluated", invalidated_report.fetch("status")
      assert_equal true, invalidated_report.fetch("tcb_changed")
      assert_equal 3, invalidated_report.dig("counts", "invalidated")
    end
  end

  def test_g1_evidence_records_pending_review_honestly
    path = File.join(ROOT, "rails_formal/evidence/axon_179_g1.json")
    evidence = JSON.parse(File.read(path, encoding: "utf-8"))
    assert_equal "rails_formal_axon_179_g1_evidence", evidence.fetch("kind")
    assert_equal 179, evidence.fetch("issue_id")
    %w[USAP-18.C1 USAP-18.C2 USAP-18.C3 USAP-18.G1 AXON.179.A1].each do |criterion|
      assert_includes evidence.fetch("criteria"), criterion
    end
    assert_equal "not_run", evidence.dig("independent_review", "status")
    assert_equal true, evidence.dig("independent_review", "required")
    refute_equal "passed", evidence.fetch("status")
    Array(evidence["commands"]).each do |command|
      next unless command["status"] == "not_run"

      assert_nil command["exit_code"]
    end
  end
end
