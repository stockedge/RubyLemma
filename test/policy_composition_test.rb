# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/policy_composition"

class PolicyCompositionTest < Minitest::Test
  COMP = RailsFormal::PolicyComposition
  PC = RailsFormal::PolicyCertificate
  PE = RailsFormal::PolicyExpression
  ROOT = File.expand_path("..", __dir__)
  TYPES = { "a" => "bool", "b" => "bool" }.freeze
  STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze

  def with_singleton_override(mod, name, replacement)
    original = mod.method(name)
    previous_verbose = $VERBOSE
    $VERBOSE = nil
    mod.define_singleton_method(name) { |*args, **kwargs, &block| replacement.call(*args, **kwargs, &block) }
    yield
  ensure
    $VERBOSE = nil
    mod.define_singleton_method(name, original) if original
    $VERBOSE = previous_verbose
  end

  def build_positive(expression = "not(not(a)) and b", stage2_direction: "equiv")
    COMP.build_path(expression, types: TYPES, stage2_direction: stage2_direction)
  end

  def test_c1_stage_and_composition_records_contracts_digests_direction_and_observations
    document = build_positive
    guard = lambda do |*args, **kwargs, &block|
      flunk "checker called a generator: #{args.inspect} #{kwargs.inspect}"
    end
    result = nil
    with_singleton_override(COMP, :normalize_ast, guard) do
      with_singleton_override(COMP, :build_path, guard) do
        with_singleton_override(PC, :build, guard) do
          result = COMP.check_document(document)
        end
      end
    end

    assert_equal "accepted", result.fetch("status"), result.inspect
    assert_equal true, result.fetch("check")
    assert_equal "equiv", result.fetch("relation_direction")
    assert_equal true, result.fetch("reverse_proved")
    assert_equal "ast_evaluators_only", result.fetch("guarantee")
    assert_equal false, result.fetch("machine_guarantee")

    stages = result.fetch("stages")
    assert_equal %w[policy_ir_normalize ruby_ast_convert], stages.map { |stage| stage.fetch("stage_id") }
    stages.each do |stage|
      refute_empty stage.fetch("preconditions")
      refute_empty stage.fetch("postconditions")
      assert_match(/\A[0-9a-f]{64}\z/, stage.fetch("input_sha256"))
      assert_match(/\A[0-9a-f]{64}\z/, stage.fetch("output_sha256"))
      assert_equal %w[source_version target_version].sort, stage.fetch("semantics").keys.sort
      assert_equal 2, stage.fetch("observation_map").fetch("pairs").length
      assert_includes %w[equiv forward_refinement], stage.fetch("relation_direction")
      assert_equal "kernel_theorem", stage.dig("proof", "basis")
    end
    assert_equal stages[0].fetch("output_sha256"), stages[1].fetch("input_sha256")
    assert_equal stages[0].fetch("output_sha256"), result.dig("intermediate_artifact", "sha256")
    assert_equal true, result.dig("intermediate_artifact", "matches_next_input")

    normalized = result.dig("intermediate_artifact", "ast")
    assert_equal "and", normalized.fetch("kind")
    assert_equal({ "kind" => "var", "name" => "a" }, normalized.fetch("left"))
    assert_equal({ "kind" => "var", "name" => "b" }, normalized.fetch("right"))

    assert_equal true, result.fetch("observations_preserved")
    obs = result.fetch("observation_map")
    assert_equal %w[policy_ir.bool.value policy_ir.bool.definedness], obs.fetch("source")
    assert_equal %w[ruby_ast.bool.value ruby_ast.bool.definedness], obs.fetch("target")
    assert_equal "ruby_ast.bool.definedness",
                 obs.dig("lookup", "policy_ir.bool.definedness")

    transitive = result.fetch("transitive_proof")
    assert_equal STANDARD_AXIOMS.sort, transitive.fetch("axioms")
    assert_includes transitive.fetch("theorems"), "Rails.PolicyComposition.normalize_evalBool"
    assert_includes transitive.fetch("theorems"), "Rails.PolicyCertificate.check_sound_eq"
    assert_includes transitive.fetch("assumptions").join(" "), "Eligible environments satisfy"
    assert_includes transitive.fetch("assumptions").join(" "), "printer, Ripper readback"
    assert_includes transitive.fetch("external_dependencies").join(" "), "Rails.PolicyExpression.evalBool"
    assert_includes transitive.fetch("external_dependencies").join(" "), "MRI Ruby runtime"
  end

  def test_c1_unsupported_syntax_and_forged_fields_are_rejected
    error = assert_raises(COMP::CheckError) { COMP.build_path("a == b", types: TYPES) }
    assert_equal "unsupported_syntax", error.reason

    base = build_positive
    cases = {
      "fake status" => [base.merge("status" => "proved"), "fake_success_flag"],
      "unexpected finite observations" => [base.merge("finite_observations" => [{ "a" => false, "b" => false }]),
                                           "unexpected_field"],
      "semantics mismatch" => [
        base.merge("stages" => [base["stages"][0].merge(
          "semantics" => base["stages"][0]["semantics"].merge("target_version" => "stale.v0")
        ), base["stages"][1]]),
        "semantics_version_mismatch"
      ],
      "input digest mismatch" => [
        base.merge("stages" => [base["stages"][0].merge("input_sha256" => "0" * 64), base["stages"][1]]),
        "input_digest_mismatch"
      ]
    }
    cases.each do |label, (document, expected_reason)|
      report = COMP.check_document(document)
      assert_equal "rejected", report.fetch("status"), "#{label}: #{report.inspect}"
      assert_equal false, report.fetch("check"), label
      assert_equal expected_reason, report.fetch("reason"), "#{label}: #{report.inspect}"
    end
  end

  def test_c2_lean_kernel_proves_composition_direction_and_observation_theorems
    skip "lake is not installed" unless system("lake --version", out: File::NULL, err: File::NULL)

    source = <<~LEAN
      import Rails.PolicyComposition
      #check Rails.PolicyComposition.normalize_evalBool
      #check Rails.PolicyComposition.compose_forward
      #check Rails.PolicyComposition.compose_equiv
      #check Rails.PolicyComposition.compose_equiv_forward
      #check Rails.PolicyComposition.compose_forward_equiv
      #check Rails.PolicyComposition.composeDirection_eq_equiv_iff
      #check Rails.PolicyComposition.forward_refinement_is_not_equivalent
      #check Rails.PolicyComposition.unresolved_without_precondition_bridge
      #check Rails.PolicyComposition.composeObservationMap_none_of_dropped
      #check Rails.PolicyComposition.check_sound_forward
      #check Rails.PolicyComposition.composite_sound
      #check Rails.PolicyComposition.composite_sound_eq
      #print axioms Rails.PolicyComposition.normalize_evalBool
      #print axioms Rails.PolicyComposition.compose_forward
      #print axioms Rails.PolicyComposition.compose_equiv
      #print axioms Rails.PolicyComposition.forward_refinement_is_not_equivalent
      #print axioms Rails.PolicyComposition.unresolved_without_precondition_bridge
      #print axioms Rails.PolicyComposition.composeObservationMap_none_of_dropped
      #print axioms Rails.PolicyComposition.check_sound_forward
      #print axioms Rails.PolicyComposition.composite_sound
      #print axioms Rails.PolicyComposition.composite_sound_eq
    LEAN
    output, status = PC.run_lean_source(source)
    assert status.success?, output
    refute_match(/sorry/i, output)
    names = %w[
      Rails.PolicyComposition.normalize_evalBool
      Rails.PolicyComposition.compose_forward
      Rails.PolicyComposition.compose_equiv
      Rails.PolicyComposition.forward_refinement_is_not_equivalent
      Rails.PolicyComposition.unresolved_without_precondition_bridge
      Rails.PolicyComposition.composeObservationMap_none_of_dropped
      Rails.PolicyComposition.check_sound_forward
      Rails.PolicyComposition.composite_sound
      Rails.PolicyComposition.composite_sound_eq
    ]
    names.each do |name|
      axioms = PC.axiom_closure(output, name)
      refute_nil axioms, "#{name}: #{output}"
      assert_empty axioms - STANDARD_AXIOMS, "#{name}: #{axioms.inspect}"
    end

    document = build_positive
    lean = COMP.check_with_lean(document)
    assert_equal "checked", lean.fetch("status"), lean.inspect
    assert_equal true, lean.fetch("result")
    assert_equal "equiv", lean.fetch("relation_direction")
    assert_includes lean.fetch("theorems"), "Rails.PolicyComposition.composite_sound"
    assert_includes lean.fetch("theorems"), "Rails.PolicyComposition.normalize_evalBool"
    assert_includes lean.fetch("theorems"), "Rails.PolicyCertificate.check_sound_eq"
    assert_empty lean.fetch("axioms") - STANDARD_AXIOMS
    refute_includes lean.fetch("axioms"), "sorryAx"
    assert_includes lean.fetch("lean_source"), "#eval decide (normalize axonCaseInput = axonCaseNormalized)"
    assert_equal false, lean.fetch("machine_guarantee")
  end

  def test_c3_two_valid_stages_with_different_intermediate_ast_are_rejected
    first_path = build_positive("not(not(a)) and b")
    second_path = build_positive("not(not(a)) or b")
    first_stage = first_path.fetch("stages").fetch(0)
    second_stage = second_path.fetch("stages").fetch(1)

    # Each stage is independently valid against its own bound input/output.
    assert_equal "policy_ir_normalize", COMP.check_stage!(first_stage, 0).fetch("stage_id")
    assert_equal "ruby_ast_convert", COMP.check_stage!(second_stage, 1).fetch("stage_id")
    refute_equal first_stage.fetch("output_sha256"), second_stage.fetch("input_sha256")

    combined = {
      "schema_version" => COMP::SCHEMA_VERSION,
      "kind" => COMP::PATH_KIND,
      "path_id" => "mismatched_middle",
      "required_observations" => first_path.fetch("required_observations"),
      "stages" => [first_stage, second_stage]
    }
    rejected = COMP.check_document(combined)
    assert_equal "rejected", rejected.fetch("status"), rejected.inspect
    assert_equal false, rejected.fetch("check")
    assert_equal "intermediate_digest_mismatch", rejected.fetch("reason")

    # Matching the middle from the same path is accepted.
    accepted = COMP.check_document(build_positive("not(not(a)) and b"))
    assert_equal "accepted", accepted.fetch("status"), accepted.inspect
  end

  def test_c3_observation_drop_and_finite_test_only_evidence_are_rejected
    base = build_positive

    stage2 = base["stages"][1]
    dropped_obs = {
      "source" => ["policy_ir_normalized.bool.value"],
      "target" => ["ruby_ast.bool.value"],
      "pairs" => [{ "source" => "policy_ir_normalized.bool.value", "target" => "ruby_ast.bool.value" }]
    }
    dropped_doc = base.merge(
      "stages" => [base["stages"][0], stage2.merge("observation_map" => dropped_obs)]
    )
    dropped = COMP.check_document(dropped_doc)
    assert_equal "rejected", dropped.fetch("status"), dropped.inspect
    assert_equal "observation_dropped", dropped.fetch("reason")

    finite_stage2 = stage2.merge(
      "proof" => stage2.fetch("proof").merge("basis" => "finite_tests")
    )
    finite_doc = base.merge("stages" => [base["stages"][0], finite_stage2])
    finite = COMP.check_document(finite_doc)
    assert_equal "rejected", finite.fetch("status"), finite.inspect
    assert_equal "finite_evidence_only", finite.fetch("reason")

    finite_obs_inside_stage = base.merge(
      "stages" => [
        base["stages"][0].merge("finite_observations" => [{ "a" => false, "b" => false }]),
        stage2
      ]
    )
    unexpected = COMP.check_document(finite_obs_inside_stage)
    assert_equal "rejected", unexpected.fetch("status"), unexpected.inspect
    assert_equal "unexpected_field", unexpected.fetch("reason")

    # AND and OR agree on (false, false), but finite rows are never proof evidence.
    assert_equal [false], [false && false]
    assert_equal [false], [false || false]
    assert_equal "rejected", COMP.check_document(
      base.merge("finite_observations" => [{ "a" => false, "b" => false }])
    ).fetch("status")
  end

  def test_c3_reverse_refinement_is_propagated_and_never_promoted_to_equiv
    forward_doc = build_positive("a and b", stage2_direction: "forward_refinement")
    forward = COMP.check_document(forward_doc)
    assert_equal "accepted", forward.fetch("status"), forward.inspect
    assert_equal "forward_refinement", forward.fetch("relation_direction")
    assert_equal false, forward.fetch("reverse_proved")
    assert_equal "Rails.PolicyComposition.check_sound_forward",
                 forward.fetch("stages").fetch(1).dig("proof", "theorem")

    stage2 = forward_doc["stages"][1]
    mislabeled = forward_doc.merge(
      "stages" => [
        forward_doc["stages"][0],
        stage2.merge("relation_direction" => "equiv")
      ]
    )
    rejected = COMP.check_document(mislabeled)
    assert_equal "rejected", rejected.fetch("status"), rejected.inspect
    assert_equal "reverse_refinement_as_equiv", rejected.fetch("reason")

    # Equivalent stages remain equivalent and record the bidirectional theorem.
    equiv_doc = build_positive("a and b")
    equiv = COMP.check_document(equiv_doc)
    assert_equal "equiv", equiv.fetch("relation_direction")
    assert_equal true, equiv.fetch("reverse_proved")
    assert_equal "Rails.PolicyCertificate.check_sound_eq",
                 equiv.fetch("stages").fetch(1).dig("proof", "theorem")
  end

  def test_c4_invalidation_on_intermediate_artifact_and_reuse_of_independent_branch
    document = build_positive
    independent_input = COMP.artifact_sha("neutral auxiliary input")
    independent_output = COMP.artifact_sha("neutral auxiliary output")
    bundle = COMP.build_evidence_bundle(
      document,
      extra_artifacts: {
        "aux_input" => independent_input,
        "aux_output" => independent_output
      },
      extra_evidence: [{
        "id" => "independent_branch_evidence",
        "branch" => "independent",
        "input_artifact" => "aux_input",
        "input_sha256" => independent_input,
        "output_artifact" => "aux_output",
        "output_sha256" => independent_output,
        "depends_on_evidence" => []
      }]
    )

    baseline = COMP.invalidate_evidence(bundle)
    assert_equal "evaluated", baseline.fetch("status"), baseline.inspect
    assert_equal 0, baseline.dig("counts", "invalidated")
    assert_equal 4, baseline.dig("counts", "reusable")

    changed_middle = COMP.invalidate_evidence(
      bundle,
      changed_artifacts: { "policy_ir_normalized" => COMP.artifact_sha("changed intermediate AST") }
    )
    assert_equal "evaluated", changed_middle.fetch("status"), changed_middle.inspect
    invalidated_ids = changed_middle.fetch("invalidated").map { |entry| entry.fetch("id") }
    reusable_ids = changed_middle.fetch("reusable").map { |entry| entry.fetch("id") }
    assert_equal %w[
      policy_ir_normalize_evidence
      ruby_ast_convert_evidence
      policy_path_composition_evidence
    ].sort, invalidated_ids.sort
    assert_equal ["independent_branch_evidence"], reusable_ids
    by_id = changed_middle.fetch("invalidated").to_h { |entry| [entry.fetch("id"), entry] }
    assert_includes by_id.fetch("policy_ir_normalize_evidence").fetch("reasons").map { |r| r.fetch("reason") },
                    "output_artifact_changed"
    assert_includes by_id.fetch("ruby_ast_convert_evidence").fetch("reasons").map { |r| r.fetch("reason") },
                    "input_artifact_changed"
    assert_includes by_id.fetch("policy_path_composition_evidence").fetch("reasons").map { |r| r.fetch("reason") },
                    "dependency_invalidated"

    changed_input = COMP.invalidate_evidence(
      bundle,
      changed_artifacts: { "policy_ir_input" => COMP.artifact_sha("changed original input AST") }
    )
    changed_input_invalid = changed_input.fetch("invalidated").map { |entry| entry.fetch("id") }.sort
    changed_input_reusable = changed_input.fetch("reusable").map { |entry| entry.fetch("id") }.sort
    assert_equal %w[policy_ir_normalize_evidence policy_path_composition_evidence].sort,
                 changed_input_invalid
    assert_equal %w[independent_branch_evidence ruby_ast_convert_evidence].sort,
                 changed_input_reusable

    wrong_artifact = COMP.invalidate_evidence(bundle, changed_artifacts: { "missing" => "1" * 64 })
    assert_equal "rejected", wrong_artifact.fetch("status")
    assert_equal "unknown_artifact", wrong_artifact.fetch("reason")
  end

  def test_g1_trust_boundary_and_cli_help_generate_check_and_invalidate
    result = COMP.check_document(build_positive)
    boundary = result.fetch("trust_boundary").join(" ")
    assert_includes boundary, "printer"
    assert_includes boundary, "Ripper"
    assert_includes boundary, "MRI"
    assert_includes boundary, "#179"
    assert_includes boundary, "Finite observations"
    assert_equal false, result.fetch("machine_guarantee")

    stdout, stderr, status = Open3.capture3(RbConfig.ruby, "tools/policy_composition.rb", "--help", chdir: ROOT)
    assert status.success?, stderr
    assert_includes stdout, "Usage:"

    Dir.mktmpdir("axon-policy-composition-cli") do |directory|
      document_path = File.join(directory, "path.json")
      types = JSON.generate(TYPES)
      _out, err, generated = Open3.capture3(
        RbConfig.ruby, "tools/policy_composition.rb", "generate",
        "--expr", "not(not(a)) and b", "--types", types, "--output", document_path, chdir: ROOT
      )
      assert generated.success?, err

      checked_out, checked_err, checked = Open3.capture3(
        RbConfig.ruby, "tools/policy_composition.rb", "check",
        "--document", document_path, "--lean", chdir: ROOT
      )
      assert checked.success?, checked_err
      checked_report = JSON.parse(checked_out)
      assert_equal "accepted", checked_report.fetch("status")
      assert_equal "checked", checked_report.dig("lean", "status")
      assert_equal "equiv", checked_report.fetch("relation_direction")

      rejected_out, _rejected_err, rejected = Open3.capture3(
        RbConfig.ruby, "tools/policy_composition.rb", "check",
        "--document", File.join(directory, "missing.json"), chdir: ROOT
      )
      assert_equal 2, rejected.exitstatus
      assert_empty rejected_out

      bundle_path = File.join(directory, "bundle.json")
      # Build a bundle with the same neutral independent branch through the library,
      # then exercise the CLI invalidation mode.
      document = JSON.parse(File.read(document_path, encoding: "utf-8"))
      aux_in = COMP.artifact_sha("cli neutral auxiliary input")
      aux_out = COMP.artifact_sha("cli neutral auxiliary output")
      bundle = COMP.build_evidence_bundle(
        document,
        extra_artifacts: { "aux_input" => aux_in, "aux_output" => aux_out },
        extra_evidence: [{
          "id" => "cli_independent_branch",
          "branch" => "independent",
          "input_artifact" => "aux_input",
          "input_sha256" => aux_in,
          "output_artifact" => "aux_output",
          "output_sha256" => aux_out,
          "depends_on_evidence" => []
        }]
      )
      File.write(bundle_path, JSON.generate(bundle), encoding: "utf-8")
      changed = JSON.generate("policy_ir_normalized" => COMP.artifact_sha("cli changed intermediate"))
      invalidated_out, invalidated_err, invalidated = Open3.capture3(
        RbConfig.ruby, "tools/policy_composition.rb", "invalidate",
        "--bundle", bundle_path, "--changed", changed, chdir: ROOT
      )
      assert invalidated.success?, invalidated_err
      invalidated_report = JSON.parse(invalidated_out)
      assert_equal "evaluated", invalidated_report.fetch("status")
      assert_equal ["cli_independent_branch"],
                   invalidated_report.fetch("reusable").map { |entry| entry.fetch("id") }
      assert_includes invalidated_report.fetch("invalidated").map { |entry| entry.fetch("id") },
                      "ruby_ast_convert_evidence"
    end
  end
end
