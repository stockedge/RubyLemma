# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require_relative "../lib/rails_formal/domain_synthesis"

# #31 R1-R5 preservation regressions. These tests use the canonical IR and the
# independent checker; the real Quint/Veil execution lives in
# test/updr_veil_test.rb. A red test here must not be repaired by changing an
# expected status: the checker itself is the subject.
class UpdrPreservationTest < Minitest::Test
  D = RailsFormal::DomainSynthesis
  U = D::UpdrSynthesis
  ROOT = File.expand_path("..", __dir__)
  FULL = File.join(ROOT, "rails_example/quint/updr_strengthening.qnt")
  REDUCED = File.join(ROOT, "test/fixtures/quint/updr_strengthening_reduced_refined.qnt")

  def sha(path) = Digest::SHA256.file(path).hexdigest

  def action(id, guard, updates)
    { "id" => id, "composition" => [], "branches" => [{ "guard" => guard, "updates" => updates }] }
  end

  def machine(variables:, init_guard:, init_updates:, actions:, property:, property_id: "p")
    init = { "id" => "init", "composition" => [], "branches" => [{ "guard" => init_guard, "updates" => init_updates }] }
    entries = [init]
    entries << { "id" => "step", "composition" => actions.map { _1.fetch("id") }, "branches" => [] } unless actions.empty?
    entries.concat(actions)
    U::CanonicalTransitionSystem.build(
      variables:, actions: entries,
      properties: [{ "id" => property_id, "expression" => property }]
    )
  end

  def mapping(state_variables:, actions: [], erased: [], erased_actions: [], properties: [%w[p p]], **extra)
    {
      "state_variables" => state_variables,
      "erased" => erased,
      "erased_justification" => erased.map { "erased #{_1} does not change the target property" },
      "actions" => actions,
      "erased_actions" => erased_actions,
      "erased_actions_justification" => erased_actions.map { "erased #{_1} is an allowed abstract stutter" },
      "properties" => properties
    }.merge(extra)
  end

  def property(id = "p", expression = "x <= 1")
    { "id" => id, "kind" => "safety", "expression" => expression }
  end

  # A certificate-shaped input with command/artifact/output/tool/version
  # bindings. It is deliberately accepted by certificate_status so the tests
  # can prove that an otherwise valid reduced certificate cannot override a
  # failed simulation obligation.
  def valid_result(model:, property:, theorem: "demo.machine.ic3_safe", output: "Certified: theorem demo.machine.ic3_safe, on the axioms propext, Classical.choice, Quot.sound; kernel-checked, standard axioms only.\n[ok] Found an inductive invariant\n")
    artifact = { "path" => "artifacts/demo.log", "sha256" => Digest::SHA256.hexdigest(output) }
    command = ["veil", "verify", "demo.qnt", "--backend=veil"]
    certificate = {
      "kernel_checked" => true,
      "standard_axioms_only" => true,
      "axioms" => %w[propext Classical.choice Quot.sound],
      "model_sha256" => model["sha256"] || model["source_sha256"],
      "property" => property.fetch("expression"),
      "property_sha256" => U.property_sha256(property),
      "theorem" => theorem,
      "inductive_invariant" => "true",
      "output_sha256" => Digest::SHA256.hexdigest(output),
      "command" => command,
      "artifact" => artifact,
      "tool_version" => "0.35.0",
      "path" => nil
    }
    certificate["binding_sha256"] = U.certificate_binding_sha256(certificate)
    execution = {
      "adapter" => "quint_veil", "command" => command, "exit_status" => 0, "timed_out" => false,
      "output_sha256" => Digest::SHA256.hexdigest(output), "output" => output, "artifact" => artifact,
      "tool_version" => "0.35.0"
    }
    {
      "exit_status" => 0, "output" => output, "classification" => "invariant_found",
      "certificate" => certificate, "execution" => execution, "inductive_invariant" => "true"
    }
  end

  def obligations_evidence
    U::OBLIGATIONS.map do |name|
      output = "obligation #{name}: No violation found"
      {
        "name" => name, "status" => "passed", "basis" => "veil_inductive_check",
        "exit_status" => 0, "output_sha256" => Digest::SHA256.hexdigest(output),
        "command" => ["veil", "verify", "demo.qnt", "--backend=veil", "--inductive-invariant=#{name}"],
        "artifact" => { "path" => "artifacts/#{name}.log", "sha256" => Digest::SHA256.hexdigest(output) },
        "tool_version" => "0.35.0"
      }
    end
  end

  def canonical(path)
    U::CanonicalTransitionSystem.from_quint(File.read(path), path: path)
  end

  def test_r1_positive_initial_simulation_and_property_implication
    full = machine(
      variables: [{ "name" => "x", "type" => "int", "domain" => [0, 1] }],
      init_guard: "x == 0", init_updates: { "x" => "x" },
      actions: [action("tick", "true", { "x" => "1" })], property: "x <= 1"
    )
    reduced = machine(
      variables: [{ "name" => "x", "type" => "int", "domain" => [0, 1] }],
      init_guard: "x == 0", init_updates: { "x" => "x" },
      actions: [action("tick", "true", { "x" => "1" })], property: "x <= 1"
    )
    report = U::PreservationChecker.check(
      full:, reduced:, abstraction: mapping(state_variables: [%w[x x]], actions: [%w[tick tick]]),
      property: property
    )
    assert_equal "preserved", report.fetch("status"), report.inspect
    assert_equal "safety_preservation_for_declared_finite_domains", report.fetch("guarantee")
    assert_equal %w[initial_correspondence simulation property_implication],
                 report.fetch("obligations").keys
    assert report.fetch("obligations").values.all? { _1.fetch("status") == "passed" }
    assert_equal true, report.dig("proof_scope", "complete")
    assert_equal "exhaustive_finite_state", report.dig("proof_scope", "method")
    assert_equal 2, report.dig("state_space", "full", "size")
    assert_match(/\A[0-9a-f]{64}\z/, report.dig("alpha", "digest"))
  end

  def test_r2_structural_mapping_with_a_valid_reduced_proof_is_only_structural
    full_model = { "path" => "full.qnt", "sha256" => "a" * 64,
                   "state_variables" => %w[x], "actions" => %w[tick], "properties" => %w[p] }
    reduced_model = { "path" => "reduced.qnt", "sha256" => "b" * 64,
                      "state_variables" => %w[x], "actions" => %w[tick], "properties" => %w[p] }
    target = property
    reduced_result = valid_result(model: reduced_model, property: target)
    report = U::ReducedModelPreservation.audit(
      full_model:, reduced_model:,
      mapping: mapping(state_variables: [%w[x x]], actions: [%w[tick tick]]),
      property: target, reduced_result:, require_proof: true
    )
    assert_equal "structural_only", report.fetch("status"), report.inspect
    assert_equal false, report.fetch("proof_checked")
    assert_equal true, report.fetch("structural_only")
    assert_nil report.fetch("semantic_check")
    assert_equal "none", report.fetch("guarantee")
    assert_equal "structural_mapping_only", report.dig("proof_scope", "method")
  end

  def test_r2_synthesis_promotes_only_the_semantically_checked_finite_reduction
    full_ir = machine(
      variables: [{ "name" => "x", "type" => "int", "domain" => [0, 1] }],
      init_guard: "x == 0", init_updates: { "x" => "x" },
      actions: [action("tick", "true", { "x" => "1" })], property: "x <= 1"
    )
    reduced_ir = machine(
      variables: [{ "name" => "x", "type" => "int", "domain" => [0, 1] }],
      init_guard: "x == 0", init_updates: { "x" => "x" },
      actions: [action("tick", "true", { "x" => "1" })], property: "x <= 1"
    )
    full_model = { "path" => "full.qnt", "sha256" => full_ir.fetch("source_sha256"),
                   "state_variables" => %w[x], "actions" => %w[tick], "properties" => %w[p] }
    reduced_model = { "path" => "reduced.qnt", "sha256" => reduced_ir.fetch("source_sha256"),
                      "state_variables" => %w[x], "actions" => %w[tick], "properties" => %w[p] }
    target = property("p", "x <= 1").merge(
      "approval" => { "status" => "accepted", "reviewer" => "reviewer", "reason" => "approved" }
    )
    report = U.synthesize(
      properties: [target], model: full_model,
      runner: ->(model:, property:) { valid_result(model:, property:) },
      obligations: obligations_evidence, reduced_model:, mapping: mapping(state_variables: [%w[x x]], actions: [%w[tick tick]]),
      reduced_runner: ->(model:, property:) { valid_result(model:, property:) },
      full_ir:, reduced_ir:
    )
    result = report.fetch("results").first
    assert_equal "proved", result.fetch("status"), result.inspect
    assert_equal "preserved", result.dig("preservation", "status")
    assert_equal "exhaustive_finite_state", result.dig("preservation", "proof_scope", "method")
  end

  def test_r2_state_space_limit_is_unknown_not_a_general_preservation_claim
    vars = [
      { "name" => "x", "type" => "int", "domain" => (0..100).to_a },
      { "name" => "y", "type" => "int", "domain" => (0..100).to_a }
    ]
    full = machine(variables: vars, init_guard: "x == 0 and y == 0", init_updates: { "x" => "x", "y" => "y" },
                   actions: [], property: "x == 0")
    report = U::PreservationChecker.check(
      full:, reduced: full,
      abstraction: mapping(state_variables: [%w[x x], %w[y y]], properties: [%w[p p]]),
      property: property("p", "x == 0")
    )
    assert_equal "unknown", report.fetch("status"), report.inspect
    assert_equal "scope_limit", report.fetch("failure_kind")
    assert_equal "none", report.fetch("guarantee")
    assert_equal false, report.dig("proof_scope", "complete")
  end

  def test_r2_unsupported_property_syntax_is_not_preserved
    full = machine(
      variables: [{ "name" => "x", "type" => "int", "domain" => [0, 1] }],
      init_guard: "x == 0", init_updates: { "x" => "x" }, actions: [],
      property: "x + 1 == 1"
    )
    report = U::PreservationChecker.check(
      full:, reduced: full, abstraction: mapping(state_variables: [%w[x x]]),
      property: property("p", "x + 1 == 1")
    )
    assert_equal "unsupported", report.fetch("status"), report.inspect
    assert_equal "unsupported_syntax", report.fetch("failure_kind")
    assert_equal false, report.dig("proof_scope", "complete")
    assert_equal "none", report.fetch("guarantee")
  end

  def test_r3_full_x0_to_1_reduced_x0_to_0_is_rejected_even_with_a_valid_reduced_certificate
    full = machine(
      variables: [{ "name" => "x", "type" => "int", "domain" => [0, 1] }],
      init_guard: "x == 0", init_updates: { "x" => "x" },
      actions: [action("tick", "true", { "x" => "1" })], property: "x == 0"
    )
    reduced = machine(
      variables: [{ "name" => "x", "type" => "int", "domain" => [0, 1] }],
      init_guard: "x == 0", init_updates: { "x" => "x" },
      actions: [action("tick", "true", { "x" => "0" })], property: "x == 0"
    )
    target = property("p", "x == 0")
    reduced_certificate = valid_result(model: reduced, property: target)
    report = U::PreservationChecker.check(
      full:, reduced:, abstraction: mapping(state_variables: [%w[x x]], actions: [%w[tick tick]]),
      property: target, reduced_proof: reduced_certificate, require_reduced_proof: true
    )
    assert_equal "not_preserved", report.fetch("status"), report.inspect
    assert_equal "simulation_failure", report.fetch("failure_kind")
    assert_equal "valid", report.dig("reduced_proof", "status")
    assert_equal "failed", report.dig("obligations", "simulation", "status")
    assert(report.dig("obligations", "simulation", "failures").any? { _1.include?("tick") })
  end

  def test_r3_synthesis_does_not_promote_a_valid_reduced_certificate_when_simulation_fails
    full_ir = machine(
      variables: [{ "name" => "x", "type" => "int", "domain" => [0, 1] }],
      init_guard: "x == 0", init_updates: { "x" => "x" },
      actions: [action("tick", "true", { "x" => "1" })], property: "x == 0"
    )
    reduced_ir = machine(
      variables: [{ "name" => "x", "type" => "int", "domain" => [0, 1] }],
      init_guard: "x == 0", init_updates: { "x" => "x" },
      actions: [action("tick", "true", { "x" => "0" })], property: "x == 0"
    )
    full_model = { "path" => "full.qnt", "sha256" => full_ir.fetch("source_sha256"),
                   "state_variables" => %w[x], "actions" => %w[tick], "properties" => %w[p] }
    reduced_model = { "path" => "reduced.qnt", "sha256" => reduced_ir.fetch("source_sha256"),
                      "state_variables" => %w[x], "actions" => %w[tick], "properties" => %w[p] }
    target = property("p", "x == 0").merge(
      "approval" => { "status" => "accepted", "reviewer" => "reviewer", "reason" => "approved" }
    )
    result = U.synthesize(
      properties: [target], model: full_model,
      runner: ->(model:, property:) { valid_result(model:, property:) },
      obligations: obligations_evidence, reduced_model:,
      mapping: mapping(state_variables: [%w[x x]], actions: [%w[tick tick]]),
      reduced_runner: ->(model:, property:) { valid_result(model:, property:) },
      full_ir:, reduced_ir:
    ).fetch("results").first
    assert_equal "not_preserved", result.fetch("status"), result.inspect
    assert_equal "not_preserved", result.dig("preservation", "status")
    assert_equal "simulation_failure", result.dig("preservation", "failure_kind")
    assert_equal "valid", result.dig("preservation", "reduced_certificate", "status")
    refute_equal "proved", result.fetch("status")
  end

  def test_r3_both_models_safe_but_not_simulating_is_rejected
    full = machine(
      variables: [{ "name" => "x", "type" => "int", "domain" => [0, 1] }],
      init_guard: "x == 0", init_updates: { "x" => "x" },
      actions: [action("tick", "true", { "x" => "1" })], property: "x <= 1"
    )
    reduced = machine(
      variables: [{ "name" => "x", "type" => "int", "domain" => [0, 1] }],
      init_guard: "x == 0", init_updates: { "x" => "x" },
      actions: [action("tick", "true", { "x" => "0" })], property: "x <= 1"
    )
    report = U::PreservationChecker.check(
      full:, reduced:, abstraction: mapping(state_variables: [%w[x x]], actions: [%w[tick tick]]),
      property: property
    )
    assert_equal "not_preserved", report.fetch("status"), report.inspect
    assert_equal "simulation_failure", report.fetch("failure_kind")
    assert_equal "passed", report.dig("obligations", "property_implication", "status")
  end

  def test_r3_initial_state_mismatch_is_rejected
    full = machine(
      variables: [{ "name" => "x", "type" => "int", "domain" => [0, 1] }],
      init_guard: "x == 0", init_updates: { "x" => "x" }, actions: [], property: "x <= 1"
    )
    reduced = machine(
      variables: [{ "name" => "x", "type" => "int", "domain" => [0, 1] }],
      init_guard: "x == 1", init_updates: { "x" => "x" }, actions: [], property: "x <= 1"
    )
    report = U::PreservationChecker.check(
      full:, reduced:, abstraction: mapping(state_variables: [%w[x x]]), property: property
    )
    assert_equal "not_preserved", report.fetch("status"), report.inspect
    assert_equal "initial_state_mismatch", report.fetch("failure_kind")
    assert_equal "failed", report.dig("obligations", "initial_correspondence", "status")
  end

  def test_r3_guard_change_is_rejected
    full = machine(
      variables: [{ "name" => "x", "type" => "int", "domain" => [0, 1] }],
      init_guard: "x == 0", init_updates: { "x" => "x" },
      actions: [action("tick", "true", { "x" => "1" })], property: "x <= 1"
    )
    reduced = machine(
      variables: [{ "name" => "x", "type" => "int", "domain" => [0, 1] }],
      init_guard: "x == 0", init_updates: { "x" => "x" },
      actions: [action("tick", "x == 1", { "x" => "1" })], property: "x <= 1"
    )
    report = U::PreservationChecker.check(
      full:, reduced:, abstraction: mapping(state_variables: [%w[x x]], actions: [%w[tick tick]]),
      property: property
    )
    assert_equal "not_preserved", report.fetch("status"), report.inspect
    assert_equal "simulation_failure", report.fetch("failure_kind")
    assert(report.dig("obligations", "simulation", "failures").any? { _1.include?("not matched") })
  end

  def test_r3_erased_variable_that_affects_the_property_is_rejected
    full = machine(
      variables: [
        { "name" => "x", "type" => "bool" },
        { "name" => "y", "type" => "bool" }
      ],
      init_guard: "x == false and y == true", init_updates: { "x" => "x", "y" => "y" },
      actions: [], property: "not(y)"
    )
    reduced = machine(
      variables: [{ "name" => "x", "type" => "bool" }],
      init_guard: "x == false", init_updates: { "x" => "x" },
      actions: [], property: "true"
    )
    report = U::PreservationChecker.check(
      full:, reduced:,
      abstraction: mapping(state_variables: [%w[x x]], erased: %w[y], properties: [%w[p p]]),
      property: property("p", "not(y)")
    )
    assert_equal "not_preserved", report.fetch("status"), report.inspect
    assert_equal "property_implication_failure", report.fetch("failure_kind")
    assert(report.dig("obligations", "property_implication", "failures").any? { _1.include?("full property is false") })
  end

  def test_r3_wrong_stutter_that_changes_the_abstract_state_is_rejected
    full = machine(
      variables: [{ "name" => "x", "type" => "bool" }],
      init_guard: "x == false", init_updates: { "x" => "x" },
      actions: [action("jump", "true", { "x" => "true" })], property: "x == false or x == true"
    )
    report = U::PreservationChecker.check(
      full:, reduced: full,
      abstraction: mapping(state_variables: [%w[x x]], erased_actions: %w[jump]),
      property: property("p", "x == false or x == true")
    )
    assert_equal "not_preserved", report.fetch("status"), report.inspect
    assert_equal "simulation_failure", report.fetch("failure_kind")
    assert(report.dig("obligations", "simulation", "failures").any? { _1.include?("changes the abstract state") })
  end

  def test_r3_certificate_for_a_different_property_is_rejected
    full = machine(
      variables: [{ "name" => "x", "type" => "int", "domain" => [0, 1] }],
      init_guard: "x == 0", init_updates: { "x" => "x" },
      actions: [action("tick", "true", { "x" => "1" })], property: "x <= 1"
    )
    wrong_certificate = valid_result(model: full, property: property("p", "x == 0"))
    report = U::PreservationChecker.check(
      full:, reduced: full, abstraction: mapping(state_variables: [%w[x x]], actions: [%w[tick tick]]),
      property: property, reduced_proof: wrong_certificate, require_reduced_proof: true
    )
    assert_equal "unverified", report.fetch("status"), report.inspect
    assert_equal "reduced_proof_unverified", report.fetch("failure_kind")
    assert_equal "invalid", report.dig("reduced_proof", "status")
    assert(report.dig("reduced_proof", "certificate", "issues").any? { _1.include?("property digest") })
  end

  def test_r4_preservation_failure_is_distinct_from_cti_reachable_unknown_and_unsupported
    valid_certificate = { "status" => "valid", "issues" => [] }
    passed_obligations = { "status" => "passed", "missing_or_failed" => [] }
    preservation_failure = { "status" => "not_preserved", "issues" => ["simulation failure"] }
    assert_equal "not_preserved",
                 U.unproved_status("invariant_found", valid_certificate, passed_obligations, preservation_failure)
    assert_match(/preservation failed/, U.unproved_reason("invariant_found", valid_certificate,
                                                          passed_obligations, preservation_failure))
    assert_equal "cti", U.unproved_status("cti", valid_certificate, passed_obligations, { "status" => "not_checked" })
    assert_equal "reachable_violation",
                 U.unproved_status("reachable_violation", valid_certificate, passed_obligations, { "status" => "not_checked" })
    assert_equal "unknown", U.unproved_status("unknown", valid_certificate, passed_obligations, { "status" => "not_checked" })
    assert_equal "unsupported",
                 U.unproved_status("unsupported", valid_certificate, passed_obligations, { "status" => "not_checked" })
    assert_equal "unknown",
                 U.unproved_status("invariant_found", valid_certificate, passed_obligations, { "status" => "unknown", "issues" => [] })
    assert_equal "unsupported",
                 U.unproved_status("invariant_found", valid_certificate, passed_obligations,
                                   { "status" => "structural_only", "issues" => [] })
  end

  def test_r4_conflicting_or_incomplete_obligation_evidence_is_not_proof
    text = File.read(File.join(__dir__, "fixtures/updr/veil_updr_obligations.txt"))
    [[nil, text], [0, text + "error: invalid proof\n"], [0, text.lines.drop(1).join],
     [0, "[ok] No violation found\n" + text]].each do |code, output|
      parsed = U.parse_obligation_output(code, output)
      refute_equal "obligations_passed", parsed.fetch("classification")
    end
    obligations = obligations_evidence
    duplicate = obligations.first.merge("status" => "failed")
    refute_equal "passed", U.obligation_status([duplicate, *obligations]).fetch("status")
    run = valid_result(model: { "sha256" => "d" * 64 }, property: property)
    assert U.execution_evidence?(run, obligations)
    obligations.first["artifact"]["sha256"] = "a" * 64
    refute U.execution_evidence?(run, obligations)
  end

  def test_r4_reduced_proof_requires_complete_successful_execution
    model = { "sha256" => "d" * 64 }
    target = property
    result = valid_result(model:, property: target)
    checker = U::PreservationChecker
    [{ "exit_status" => 1 }, { "exit_status" => nil }, { "timed_out" => true },
     { "signal" => 9 }, { "output" => nil }].each do |mutation|
      changed = result.merge("execution" => result.fetch("execution").merge(mutation))
      proof = checker.reduced_proof_evidence(changed, model, property: target, require: true)
      assert_equal "invalid", proof.fetch("status"), mutation.inspect
    end
    log = result.fetch("output")
    [log.sub("Quot.sound", "Quot.sound, sorryAx"), log.sub("demo.machine.ic3_safe", "other.ic3_safe"),
     log + "reachable violation\n",
     log + "counterexample to induction\n", log + "timed out\n"].each do |output|
      # Recompute all digests so only the semantic inconsistency can reject the claim.
      changed = valid_result(model:, property: target, output:)
      proof = checker.reduced_proof_evidence(changed, model, property: target, require: true)
      assert_equal "invalid", proof.fetch("status"), output
    end
  end

  def test_r4_self_declared_reused_and_modified_certificates_are_rejected
    model = { "path" => "demo.qnt", "sha256" => "d" * 64 }
    target = property
    valid = valid_result(model:, property: target)
    certificate = valid.fetch("certificate")
    execution = valid.fetch("execution")
    assert_equal "valid",
                 U.certificate_status(certificate, model:, property: target, execution:, require_binding: true).fetch("status")

    self_declared = Marshal.load(Marshal.dump(certificate))
    self_declared.delete("binding_sha256")
    status = U.certificate_status(self_declared, model:, property: target, execution: nil, require_binding: true)
    assert_equal "invalid", status.fetch("status")
    assert(status.fetch("issues").any? { _1.include?("binding digest") || _1.include?("execution evidence") })

    reused = U.certificate_status(certificate, model: model.merge("sha256" => "e" * 64), property: target,
                                  execution:, require_binding: true)
    assert_equal "invalid", reused.fetch("status")
    assert(reused.fetch("issues").any? { _1.include?("model digest") })

    modified = Marshal.load(Marshal.dump(certificate))
    modified["theorem"] = "demo.machine.other_theorem"
    modified_status = U.certificate_status(modified, model:, property: target, execution:, require_binding: true)
    assert_equal "invalid", modified_status.fetch("status")
    assert(modified_status.fetch("issues").any? { _1.include?("modified") })

    altered_output = Marshal.load(Marshal.dump(execution))
    altered_output["output_sha256"] = "f" * 64
    altered = U.certificate_status(certificate, model:, property: target, execution: altered_output, require_binding: true)
    assert_equal "invalid", altered.fetch("status")
    assert(altered.fetch("issues").any? { _1.include?("output digest") })
  end

  def test_r5_real_fixture_mutation_that_erases_cleanup_is_detected
    full = canonical(FULL)
    reduced = canonical(REDUCED)
    target = property("mutually_exclusive", "not(committed and aborted)")
    positive_mapping = {
      "state_variables" => [%w[committed committed], %w[aborted aborted]],
      "erased" => %w[active],
      "erased_justification" => ["active is not observed by the property"],
      "actions" => [%w[commit commit], %w[cleanup cleanup], %w[abort abort]],
      "erased_actions" => %w[start],
      "erased_actions_justification" => ["start only changes the erased active variable"],
      "properties" => [%w[mutually_exclusive mutually_exclusive]]
    }
    positive = U::PreservationChecker.check(full:, reduced:, abstraction: positive_mapping, property: target)
    assert_equal "preserved", positive.fetch("status"), positive.inspect

    mutated = Marshal.load(Marshal.dump(positive_mapping))
    mutated["actions"] = mutated.fetch("actions").reject { |full_action, _| full_action == "cleanup" }
    mutated["erased_actions"] = Array(mutated["erased_actions"]) + ["cleanup"]
    mutated["erased_actions_justification"] = Array(mutated["erased_actions_justification"]) + ["mutation claim"]
    negative = U::PreservationChecker.check(full:, reduced:, abstraction: mutated, property: target)
    assert_equal "not_preserved", negative.fetch("status"), negative.inspect
    assert_equal "simulation_failure", negative.fetch("failure_kind")
    assert(negative.dig("obligations", "simulation", "failures").any? { _1.include?("cleanup") })
  end
end
