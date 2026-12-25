# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/policy_certificate"

class PolicyCertificateTest < Minitest::Test
  PC = RailsFormal::PolicyCertificate
  PE = RailsFormal::PolicyExpression
  B = RailsFormal::PolicyExpressionBackends
  ROOT = File.expand_path("..", __dir__)
  TYPES = { "a" => "bool", "b" => "bool" }.freeze
  STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze

  def hand_written_positive
    {
      "schema_version" => 1,
      "kind" => PC::CERTIFICATE_KIND,
      "input_ast" => {
        "kind" => "and",
        "left" => { "kind" => "var", "name" => "a" },
        "right" => { "kind" => "not", "operand" => { "kind" => "var", "name" => "b" } }
      },
      "output_ast" => {
        "kind" => "and",
        "left" => { "kind" => "var", "name" => "a" },
        "right" => { "kind" => "not", "operand" => { "kind" => "var", "name" => "b" } }
      },
      "type_env" => [
        { "name" => "a", "type" => "bool" },
        { "name" => "b", "type" => "bool" }
      ],
      "derivation" => {
        "rule" => "and",
        "left" => { "rule" => "var", "name" => "a" },
        "right" => { "rule" => "not", "operand" => { "rule" => "var", "name" => "b" } }
      }
    }
  end

  def test_c1_independent_checker_accepts_positive_without_calling_generators
    document = hand_written_positive
    guard = lambda do |*args, **kwargs, &block|
      flunk "checker called a generator: #{args.inspect} #{kwargs.inspect}"
    end
    with_singleton_override(PC, :build, guard) do
      with_singleton_override(PC, :target_ast_json, guard) do
        with_singleton_override(B, :to_ruby, guard) do
          result = PC.check_document(document)
          assert_equal "accepted", result.fetch("status"), result.inspect
          assert_equal true, result.fetch("check")
          assert_equal "ast_evaluators_only", result.fetch("guarantee")
          assert_equal "not_proved", result.fetch("real_ruby_runtime")
          assert_equal "Rails.PolicyCertificate.check_sound", result.fetch("lean_theorem")
          %w[input_ast_sha256 output_ast_sha256 type_env_sha256 derivation_sha256].each do |key|
            assert_match(/\A[0-9a-f]{64}\z/, result.dig("digests", key), key)
          end
        end
      end
    end
  end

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

  def test_c1_unsupported_syntax_unknown_rule_and_invalid_references_are_rejected
    base = PC.build("a and b", types: TYPES)

    cases = {
      "cmp input" => [base.merge("input_ast" => { "kind" => "cmp", "op" => "eq",
                                                 "left" => { "kind" => "var", "name" => "a" },
                                                 "right" => { "kind" => "var", "name" => "b" } }),
                      "unsupported_syntax"],
      "int literal output" => [base.merge("output_ast" => { "kind" => "litInt", "value" => 1 }),
                               "unsupported_syntax"],
      "set input" => [base.merge("input_ast" => { "kind" => "set", "elements" => [] }),
                      "unsupported_syntax"],
      "unknown input node" => [base.merge("input_ast" => { "kind" => "mystery" }), "unknown_node"],
      "unknown output node" => [base.merge("output_ast" => { "kind" => "mystery" }), "unknown_node"],
      "unknown rule" => [base.merge("derivation" => { "rule" => "mystery_rule" }), "unknown_rule"],
      "invalid reference" => [base.merge("derivation" => {
        "rule" => "and",
        "left" => { "rule" => "var", "name" => "missing" },
        "right" => { "rule" => "var", "name" => "b" }
      }), "invalid_reference"],
      "non-bool type" => [base.merge("type_env" => [
        { "name" => "a", "type" => "int" }, { "name" => "b", "type" => "bool" }
      ]), "unsupported_type"],
      "duplicate type" => [base.merge("type_env" => [
        { "name" => "a", "type" => "bool" }, { "name" => "a", "type" => "bool" },
        { "name" => "b", "type" => "bool" }
      ]), "duplicate_type_entry"]
    }

    cases.each do |label, (document, expected_reason)|
      result = PC.check_document(document)
      assert_equal "rejected", result.fetch("status"), "#{label}: #{result.inspect}"
      assert_equal false, result.fetch("check"), label
      assert_equal expected_reason, result.fetch("reason"), "#{label}: #{result.inspect}"
    end
  end

  def test_c4_and_to_or_and_different_input_certificates_are_rejected
    and_document = PC.build("a and b", types: TYPES)
    or_ast = PC.target_ast_json(PC.input_ast_json(PE.parse("a or b")))

    and_to_or = and_document.merge("output_ast" => or_ast)
    rejected = PC.check_document(and_to_or)
    assert_equal "rejected", rejected.fetch("status"), rejected.inspect
    assert_equal "rule_mismatch", rejected.fetch("reason")

    forged_derivation = and_document.merge("output_ast" => or_ast,
                                           "derivation" => { "rule" => "or",
                                                             "left" => { "rule" => "var", "name" => "a" },
                                                             "right" => { "rule" => "var", "name" => "b" } })
    assert_equal "rule_mismatch", PC.check_document(forged_derivation).fetch("reason")

    # The certificate is bound to the exact input AST: it cannot be reused for
    # an expression with the same variables/type environment.
    wrong_input = PC.check_document(and_document,
                                    expected_input: PC.input_ast_json(PE.parse("a or b")))
    assert_equal "rejected", wrong_input.fetch("status")
    assert_equal "input_binding_mismatch", wrong_input.fetch("reason")

    # Mutating the bound input while keeping the old derivation also fails.
    mutated_input = and_document.merge("input_ast" => PC.input_ast_json(PE.parse("a or b")))
    assert_equal "rule_mismatch", PC.check_document(mutated_input).fetch("reason")

    wrong_output = PC.check_document(and_document, expected_output: or_ast)
    assert_equal "output_binding_mismatch", wrong_output.fetch("reason")

    wrong_types = PC.check_document(and_document, expected_types: { "a" => "bool" })
    assert_equal "type_env_binding_mismatch", wrong_types.fetch("reason")
  end

  def test_c4_fake_success_flags_are_rejected_even_with_a_valid_certificate
    document = PC.build("a and b", types: TYPES)
    [
      document.merge("status" => "proved"),
      document.merge("ok" => true),
      document.merge("verified" => true),
      document.merge("derivation" => document.fetch("derivation").merge("success" => true))
    ].each do |forged|
      result = PC.check_document(forged)
      assert_equal "rejected", result.fetch("status"), result.inspect
      assert_equal "fake_success_flag", result.fetch("reason"), result.inspect
    end

    # Unknown extra fields are rejected too rather than ignored.
    extra = PC.check_document(document.merge("finite_observations" => [{ "a" => false, "b" => false }]))
    assert_equal "rejected", extra.fetch("status")
    assert_equal "unexpected_field", extra.fetch("reason")
  end

  def test_c4_finite_agreement_does_not_promote_and_to_or
    # AND and OR happen to agree on the single row (false, false), but the
    # certificate checker still rejects the translation without a matching rule,
    # and no finite observation field can turn that into acceptance.
    values = [{ "a" => false, "b" => false }]
    assert_equal values.map { false && false }, values.map { false || false }

    and_document = PC.build("a and b", types: TYPES)
    mutated = and_document.merge(
      "output_ast" => PC.target_ast_json(PC.input_ast_json(PE.parse("a or b"))),
      "finite_observations" => values
    )
    result = PC.check_document(mutated)
    assert_equal "rejected", result.fetch("status")
    assert_equal "unexpected_field", result.fetch("reason")
  end

  def test_c3_generated_ruby_artifact_is_reloaded_and_bound
    expression = "a and not(b)"
    report = PC.bind_artifact(expression, types: TYPES)

    assert_equal "accepted", report.fetch("status"), report.inspect
    assert_equal "accepted", report.dig("certificate", "status")
    assert_equal "structural_match", report.dig("artifact", "readback_status")
    assert_equal false, report.fetch("machine_guarantee")
    assert_equal "ast_evaluators_only", report.fetch("guarantee")
    assert_includes report.fetch("trust_boundary").join(" "), "printer"
    assert_includes report.fetch("trust_boundary").join(" "), "Ripper"
    assert_includes report.fetch("trust_boundary").join(" "), "MRI"

    artifact = report.dig("artifact", "generated_source")
    assert_includes artifact, "&&"
    assert_match(/\A[0-9a-f]{64}\z/, report.dig("artifact", "artifact_sha256"))

    # The actual generated artifact is re-parsed by the existing readback into
    # the same canonical AST that the certificate binds.
    reloaded = B::RubyReadback.read(artifact)
    assert_equal PE.parse(expression), reloaded
    assert_equal PC.input_ast_json(PE.parse(expression)),
                 report.dig("artifact", "readback_ast")

    # Tampering with the generated Ruby breaks the binding, even though the
    # certificate itself is still structurally well-formed.
    mutated = artifact.sub("&&", "||")
    refute_equal artifact, mutated
    tampered = PC.bind_artifact(expression, types: TYPES, artifact: mutated)
    assert_equal "artifact_mismatch", tampered.fetch("status"), tampered.inspect
    assert_equal "mismatch", tampered.dig("artifact", "readback_status")
    assert_equal "accepted", tampered.dig("certificate", "status")
    refute_equal "accepted", tampered.fetch("status")

    # A certificate whose target was mutated to OR never reaches artifact binding.
    bad_certificate = PC.build(expression, types: TYPES)
    bad_certificate["output_ast"] = { "kind" => "or",
                                      "left" => { "kind" => "var", "name" => "a" },
                                      "right" => { "kind" => "not", "operand" => { "kind" => "var", "name" => "b" } } }
    rejected = PC.bind_artifact(expression, types: TYPES,
                                            artifact: artifact, certificate: bad_certificate)
    assert_equal "rejected", rejected.fetch("status")
    assert_equal "output_binding_mismatch", rejected.dig("certificate", "reason")
    assert_equal "rule_mismatch", PC.check_document(bad_certificate).fetch("reason")
  end

  def test_c3_scope_records_short_circuit_exceptions_undefined_and_nontermination
    scope = PC.semantics_scope
    assert_includes scope.fetch("fragment").fetch("input"), "short_circuit_and"
    assert_includes scope.fetch("eligible_environment"), "EnvCompatible"
    assert_includes scope.fetch("short_circuit"), "does not evaluate the right operand"
    assert_includes scope.fetch("exception"), "UnboundVariable"
    assert_includes scope.fetch("undefined"), "none"
    assert_includes scope.fetch("nontermination"), "outside the fragment"
    assert_includes scope.fetch("out_of_scope").join(" "), "MRI"
    assert_includes scope.fetch("trust_boundary").join(" "), "Finite observations"
  end

  def test_parser_and_printer_are_bound_but_not_claimed_as_proved
    report = PC.bind_artifact("true or (a and false)", types: TYPES)
    assert_equal "accepted", report.fetch("status"), report.inspect
    artifact = report.dig("artifact", "generated_source")

    # A parser-level mutation that is still valid Ruby is rejected by the
    # structural readback target comparison.
    mutated = artifact.sub("true", "false")
    tampered = PC.bind_artifact("true or (a and false)", types: TYPES, artifact: mutated)
    assert_equal "artifact_mismatch", tampered.fetch("status"), tampered.inspect

    # A syntactically broken artifact is a readback error, never accepted.
    broken = PC.bind_artifact("a and b", types: TYPES, artifact: "->(a, b) { (a && ) }")
    assert_equal "readback_error", broken.fetch("status"), broken.inspect
  end

  def test_c2_lean_kernel_checks_soundness_theorems_without_sorry_or_extra_axioms
    skip "lake is not installed" unless system("lake --version", out: File::NULL, err: File::NULL)

    source = <<~LEAN
      import Rails.PolicyCertificate
      #check Rails.PolicyCertificate.check_sound
      #check Rails.PolicyCertificate.check_sound_eq
      #print axioms Rails.PolicyCertificate.check_sound
      #print axioms Rails.PolicyCertificate.check_sound_eq
    LEAN
    output, status = PC.run_lean_source(source)
    assert status.success?, output
    refute_match(/sorry/i, output)
    assert_includes output, "Rails.PolicyCertificate.check_sound"
    assert_includes output, "Rails.PolicyCertificate.check_sound_eq"
    [output].each do |text|
      %w[Rails.PolicyCertificate.check_sound Rails.PolicyCertificate.check_sound_eq].each do |name|
        axioms = PC.axiom_closure(text, name)
        refute_nil axioms, "#{name}: #{text}"
        assert_empty axioms - STANDARD_AXIOMS, "#{name}: #{axioms.inspect}"
      end
    end
  end

  def test_c2_lean_checker_accepts_positive_certificate
    skip "lake is not installed" unless system("lake --version", out: File::NULL, err: File::NULL)

    result = PC.check_with_lean(hand_written_positive)
    assert_equal "checked", result.fetch("status"), result.inspect
    assert_equal true, result.fetch("result")
    assert_equal ["propext", "Classical.choice", "Quot.sound"], result.fetch("axioms")
    refute_includes result.fetch("axioms"), "sorryAx"
  end

  def test_cli_help_generate_check_and_reject
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, "tools/policy_certificate.rb", "--help", chdir: ROOT)
    assert status.success?, stderr
    assert_includes stdout, "Usage:"

    Dir.mktmpdir("axon-policy-cli") do |directory|
      certificate_path = File.join(directory, "certificate.json")
      types = JSON.generate(TYPES)
      _out, err, generated = Open3.capture3(
        RbConfig.ruby, "tools/policy_certificate.rb", "generate",
        "--expr", "a and not(b)", "--types", types, "--output", certificate_path, chdir: ROOT
      )
      assert generated.success?, err

      checked_out, checked_err, checked = Open3.capture3(
        RbConfig.ruby, "tools/policy_certificate.rb", "check",
        "--certificate", certificate_path, "--expr", "a and not(b)", "--types", types, chdir: ROOT
      )
      assert checked.success?, checked_err
      assert_equal "accepted", JSON.parse(checked_out).fetch("status")

      rejected_out, _rejected_err, rejected = Open3.capture3(
        RbConfig.ruby, "tools/policy_certificate.rb", "check",
        "--certificate", certificate_path, "--expr", "a or b", "--types", types, chdir: ROOT
      )
      assert_equal 1, rejected.exitstatus
      report = JSON.parse(rejected_out)
      assert_equal "rejected", report.fetch("status")
      assert_equal "input_binding_mismatch", report.fetch("reason")

      verified_out, verified_err, verified = Open3.capture3(
        RbConfig.ruby, "tools/policy_certificate.rb", "verify",
        "--expr", "a and not(b)", "--types", types, chdir: ROOT
      )
      assert verified.success?, verified_err
      verify_report = JSON.parse(verified_out)
      assert_equal "accepted", verify_report.fetch("status")
      assert_equal "structural_match", verify_report.dig("artifact", "readback_status")
    end
  end
end
