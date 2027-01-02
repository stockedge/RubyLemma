# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/policy_expression_backends"

class PolicyExpressionBackendsTest < Minitest::Test
  B = RailsFormal::PolicyExpressionBackends
  FIXTURE_PATH = File.expand_path("fixtures/policy_expression/translation_validation_cases.json", __dir__)

  def test_scalar_expression_is_validated_across_ruby_smt_quint_and_json
    report = B.validate("x > 0 and y == \"a\"", variables: %w[x y],
                        domains: { "x" => [-1, 0, 1, 2], "y" => %w[a b] })
    assert_equal "partial_validated", report.fetch("status")
    assert_equal "internal", report.fetch("validation_scope").fetch("name")
    assert_equal B::INTERNAL_BACKENDS.sort, report.fetch("validation_scope").fetch("required_backends").sort
    assert_equal 8, report.fetch("domain_size")
    assert_empty report.fetch("witnesses")
    assert_includes report.fetch("ruby"), "->"
    assert_includes report.fetch("smt"), "(and"
    assert_includes report.fetch("quint"), "and"
    assert_equal 8, report.fetch("backend_matches").fetch("quint")
  end

  def test_default_internal_scope_never_claims_full_translation_validation
    report = B.validate("x > 0", variables: %w[x], domains: { "x" => [0, 1] })

    assert_equal "partial_validated", report.fetch("status")
    refute report.fetch("complete")
    assert_equal "internal", report.fetch("validation_scope").fetch("name")
    refute report.fetch("validation_scope").fetch("full_translation")
    assert_equal "not_requested", report.fetch("quint_execution").fetch("status")
    assert_equal "not_requested", report.fetch("smt_execution").fetch("status")
    assert_equal "not_in_scope", report.fetch("backend_report").fetch("lean").fetch("status")
  end

  def test_ruby_backend_handles_more_than_four_variables
    variables = %w[a b c d e]
    domains = variables.to_h { |name| [name, [false, true]] }
    report = B.validate(variables.join(" and "), variables: variables, domains: domains)

    assert_equal "partial_validated", report.fetch("status")
    assert_equal 32, report.fetch("domain_size")
    assert_empty report.fetch("witnesses")
  end

  def test_full_scope_without_real_tools_is_incomplete_even_when_internal_backends_agree
    report = B.validate("x > 0", variables: %w[x], domains: { "x" => [0, 1] }, scope: :full)

    assert_equal "incomplete", report.fetch("status")
    refute report.fetch("complete")
    assert_equal "full", report.fetch("validation_scope").fetch("name")
    assert_equal "not_requested", report.fetch("quint_execution").fetch("status")
    assert_equal "not_requested", report.fetch("smt_execution").fetch("status")
    assert_equal "incomplete_backends", report.fetch("failure_class")
    assert_match(/quint_executed=not_requested/, report.fetch("error"))
    assert_match(/smt_executed=not_requested/, report.fetch("error"))
    assert_empty report.fetch("witnesses")
  end

  def test_real_full_scope_requires_all_ruby_json_smt_quint_quint_and_z3_backends
    skip "real Quint and Z3 are required" unless quint_executable && z3_executable

    options = { quint_executable: quint_executable, z3_executable: z3_executable }
    options[:cvc5_executable] = cvc5_executable if cvc5_executable
    report = validate_fixture("role_and_quota", **options)

    assert_equal "translation_validated", report.fetch("status"), report.inspect
    assert report.fetch("complete")
    assert_equal "full", report.fetch("validation_scope").fetch("name")
    assert_equal 4, report.fetch("domain_size")
    %w[ruby json smt quint quint_executed smt_executed].each do |backend|
      assert_equal 4, report.fetch("backend_matches").fetch(backend), backend
      assert_equal 0, report.fetch("backend_mismatches").fetch(backend), backend
      assert_equal "consistent", report.fetch("backend_report").fetch(backend).fetch("outcome"), backend
    end
    if cvc5_executable
      assert_equal "consistent", report.fetch("cvc5_execution").fetch("status")
      assert_equal 4, report.fetch("backend_matches").fetch("smt_cvc5_executed")
      assert_equal 0, report.fetch("backend_mismatches").fetch("smt_cvc5_executed")
    end
    assert_equal "consistent", report.fetch("quint_execution").fetch("status")
    assert_equal "consistent", report.fetch("smt_execution").fetch("status")
    assert_match(/\A0\.35\.0/, report.fetch("quint_execution").fetch("tool_version"))
    assert_match(/Z3 version/, report.fetch("smt_execution").fetch("tool_version"))
    assert_equal 24, report.fetch("coverage").fetch("required_backend_rows")
    assert_equal 24, report.fetch("coverage").fetch("compared_required_rows")
    assert_match(/\A[0-9a-f]{64}\z/, report.fetch("input_sha256"))
    %w[ruby smt quint].each do |artifact|
      assert_match(/\A[0-9a-f]{64}\z/, report.fetch("artifacts").fetch(artifact).fetch("sha256"), artifact)
    end
    assert_empty report.fetch("witnesses")
  end

  def test_unused_set_variable_does_not_break_the_real_smt_scope
    skip "real Quint and Z3 are required" unless quint_executable && z3_executable

    report = B.validate(
      "x > 0", variables: %w[x xs],
      domains: { "x" => [0, 1], "xs" => [[1], []] },
      types: { "x" => "int", "xs" => "int_set" },
      quint_executable: quint_executable, z3_executable: z3_executable
    )

    assert_equal "translation_validated", report.fetch("status"), report.inspect
    assert_equal 4, report.fetch("backend_matches").fetch("smt_executed")
    assert_equal 4, report.fetch("backend_matches").fetch("quint_executed")
    assert_empty report.fetch("witnesses")
  end

  def test_cvc5_runs_the_generated_smt_artifact_on_a_neutral_fixture
    skip "real cvc5 is required" unless cvc5_executable

    report = validate_fixture("string_escaping", cvc5_executable: cvc5_executable)

    assert_equal "partial_validated", report.fetch("status"), report.inspect
    assert_equal "consistent", report.fetch("cvc5_execution").fetch("status")
    assert_match(/\bcvc5 (?:version )?\d+\.\d+\.\d+\b/, report.fetch("cvc5_execution").fetch("tool_version"))
    assert_equal 2, report.fetch("backend_matches").fetch("smt_cvc5_executed")
    assert_equal 0, report.fetch("backend_mismatches").fetch("smt_cvc5_executed")
  end

  def test_cvc5_does_not_substitute_for_the_required_z3_backend_in_full_scope
    skip "real cvc5 is required" unless cvc5_executable

    report = B.validate("x > 0", variables: %w[x], domains: { "x" => [0, 1] },
                        scope: :full, cvc5_executable: cvc5_executable)

    assert_equal "incomplete", report.fetch("status")
    assert_equal "not_requested", report.fetch("smt_execution").fetch("status")
    assert_equal "consistent", report.fetch("cvc5_execution").fetch("status")
    assert_match(/smt_executed=not_requested/, report.fetch("error"))
  end

  def test_mutated_smt_artifact_is_rejected_by_real_cvc5
    skip "real cvc5 is required" unless cvc5_executable

    report = validate_fixture("string_escaping", cvc5_executable: cvc5_executable)
    mutated = report.fetch("smt").sub('"a""b"', '"ab"')
    refute_equal report.fetch("smt"), mutated

    detected = validate_fixture("string_escaping", smt_source: mutated, cvc5_executable: cvc5_executable)
    assert_equal "disagree", detected.fetch("status"), detected.inspect
    assert_equal "disagree", detected.fetch("cvc5_execution").fetch("status")
    assert_equal 2, detected.fetch("backend_mismatches").fetch("smt_cvc5_executed")
    assert_equal 2, detected.fetch("witnesses").length
    assert_equal ["a\"b", "ab"], detected.fetch("witnesses").map { |witness| witness.fetch("environment").fetch("label") }.sort
  end

  def test_mutated_quint_artifact_is_detected
    report = B.validate("x == 1", variables: %w[x], domains: { "x" => [1, 2] })
    assert_equal "partial_validated", report.fetch("status")

    mutated = report.fetch("quint").sub("==", "!=")
    detected = B.validate("x == 1", variables: %w[x], domains: { "x" => [1, 2] }, quint_source: mutated)
    assert_equal "disagree", detected.fetch("status")
    assert_equal 2, detected.fetch("witnesses").length
    assert_equal 0, detected.fetch("backend_matches").fetch("quint")
  end

  def test_mutated_quint_set_artifact_is_detected_even_without_smt
    report = B.validate("xs.contains(2)", variables: %w[xs], domains: { "xs" => [[1, 2], [3]] })
    assert_equal "incomplete", report.fetch("status")
    assert_equal 2, report.fetch("backend_matches").fetch("quint")

    mutated = report.fetch("quint").sub("contains(2)", "contains(3)")
    detected = B.validate("xs.contains(2)", variables: %w[xs], domains: { "xs" => [[1, 2], [3]] },
                          quint_source: mutated)
    assert_equal "disagree", detected.fetch("status")
    refute_empty detected.fetch("witnesses")
  end

  def test_altered_quint_string_artifact_is_executed_by_real_quint
    skip "set QUINT_BIN or install the vendored Quint CLI" unless quint_executable

    report = B.validate('s == "a"', variables: %w[s], domains: { "s" => %w[a b] },
                        quint_executable: quint_executable)
    assert_equal "partial_validated", report.fetch("status"), report.inspect

    mutated = report.fetch("quint").sub('"a"', '"b"')
    refute_equal report.fetch("quint"), mutated
    detected = B.validate('s == "a"', variables: %w[s], domains: { "s" => %w[a b] },
                          quint_source: mutated, quint_executable: quint_executable)
    assert_equal "disagree", detected.fetch("status"), detected.inspect
    assert_equal "disagree", detected.fetch("quint_execution").fetch("status")
    assert_equal 2, detected.fetch("witnesses").length
    assert_equal %w[a b], detected.fetch("witnesses").map { |witness| witness.fetch("environment").fetch("s") }.sort
  end

  def test_altered_smt_string_artifact_is_executed_by_real_z3
    skip "set Z3_BIN to run the real Z3 differential" unless z3_executable

    report = B.validate('s == "a"', variables: %w[s], domains: { "s" => %w[a b] },
                        z3_executable: z3_executable)
    assert_equal "partial_validated", report.fetch("status"), report.inspect

    mutated = report.fetch("smt").sub('"a"', '"b"')
    refute_equal report.fetch("smt"), mutated
    detected = B.validate('s == "a"', variables: %w[s], domains: { "s" => %w[a b] },
                          smt_source: mutated, z3_executable: z3_executable)
    assert_equal "disagree", detected.fetch("status"), detected.inspect
    assert_equal "disagree", detected.fetch("smt_execution").fetch("status")
    assert_equal 2, detected.fetch("witnesses").length
    assert_equal %w[a b], detected.fetch("witnesses").map { |witness| witness.fetch("environment").fetch("s") }.sort
  end

  def test_artifact_that_differs_but_agrees_on_the_domain_has_no_witness
    report = B.validate("x > 0", variables: %w[x], domains: { "x" => [1, 2] })
    assert_equal "partial_validated", report.fetch("status")

    mutated = report.fetch("ruby").sub(" > ", " >= ")
    refute_equal report.fetch("ruby"), mutated

    detected = B.validate("x > 0", variables: %w[x], domains: { "x" => [1, 2] }, ruby_source: mutated)
    # No row witness exists on this domain, so it must not be reported as a
    # disagreement. The structural readback still catches that the generated
    # artifact is not the artifact the proof/readback relation covers.
    assert_equal "incomplete", detected.fetch("status")
    assert_equal "readback_mismatch", detected.fetch("failure_class")
    assert_equal "mismatch", detected.fetch("readbacks").fetch("ruby").fetch("status")
    assert_empty detected.fetch("witnesses")
    assert_equal 2, detected.fetch("backend_matches").fetch("ruby")
  end

  def test_local_artifact_evaluation_error_is_incomplete_not_a_witness
    detected = B.validate("x > 0", variables: %w[x], domains: { "x" => [1] },
                          ruby_source: "->(x) { raise 'artifact failure' }")

    assert_equal "incomplete", detected.fetch("status")
    assert_equal "error", detected.fetch("backend_status").fetch("ruby")
    assert_empty detected.fetch("witnesses")
    assert_match(/artifact failure/, detected.fetch("backend_report").fetch("ruby").fetch("detail"))
  end

  def test_backend_outcome_rejects_missing_witness_result_unknown_and_timeout
    assert_equal "missing_witness",
                 B.backend_outcome({ "status" => "disagree", "disagreements" => [], "results" => [true, true] }, 2)
    assert_equal "missing_witness",
                 B.backend_outcome({ "status" => "disagree", "disagreements" => [5], "results" => [true, true] }, 2)
    assert_equal "missing_result",
                 B.backend_outcome({ "status" => "consistent", "results" => [true] }, 2)
    assert_equal "unknown", B.backend_outcome({ "status" => "unknown" }, 2)
    assert_equal "timeout", B.backend_outcome({ "status" => "timeout" }, 2)
    assert_equal "not_requested", B.backend_outcome({ "status" => "not_requested" }, 2)
    assert_equal "consistent", B.backend_outcome({ "status" => "consistent", "results" => [true, false] }, 2)
  end

  def test_disagreement_claim_without_a_witness_is_incomplete
    fake = { "status" => "disagree", "results" => [true], "disagreements" => [] }
    report = with_stubbed_quint_run(fake) do
      B.validate("x > 0", variables: %w[x], domains: { "x" => [1] }, quint_executable: "fake-quint")
    end

    assert_equal "incomplete", report.fetch("status")
    assert_equal "missing_witness", report.fetch("failure_class")
    assert_empty report.fetch("witnesses")
    assert_match(/quint_executed=missing_witness/, report.fetch("error"))
  end

  def test_unparseable_quint_artifact_is_incomplete
    report = B.validate("x == 1", variables: %w[x], domains: { "x" => [1] }, quint_source: "x ==")
    assert_equal "incomplete", report.fetch("status")
    assert_match(/quint artifact could not be parsed/, report.fetch("error"))
  end

  def test_translation_validation_finds_a_disagreement_witness
    report = B.validate("x == 1", variables: %w[x], domains: { "x" => [1, 2] })
    assert_equal "partial_validated", report.fetch("status")

    # Evaluate the mutated generated artifact itself; asserting that two Ruby
    # strings differ would not prove that the validator detects the mutation.
    mutated = report.fetch("ruby").sub("==", "!=")
    detected = B.validate("x == 1", variables: %w[x], domains: { "x" => [1, 2] }, ruby_source: mutated)
    assert_equal "disagree", detected.fetch("status")
    assert_equal 2, detected.fetch("witnesses").length
    assert_equal [1, 2], detected.fetch("witnesses").map { |witness| witness.fetch("environment").fetch("x") }.sort
    assert_equal 2, detected.fetch("backend_mismatches").fetch("ruby")
  end

  def test_altered_ruby_string_artifact_is_executed_and_detected
    report = B.validate('s == "a"', variables: %w[s], domains: { "s" => %w[a b] })
    assert_equal "partial_validated", report.fetch("status")

    mutated = report.fetch("ruby").sub('"a"', '"b"')
    refute_equal report.fetch("ruby"), mutated
    detected = B.validate('s == "a"', variables: %w[s], domains: { "s" => %w[a b] }, ruby_source: mutated)
    assert_equal "disagree", detected.fetch("status")
    assert_equal 2, detected.fetch("witnesses").length
    assert_equal 2, detected.fetch("backend_mismatches").fetch("ruby")
  end

  def test_empty_domain_is_incomplete
    report = B.validate("x > 0", variables: %w[x], domains: { "x" => [] })
    assert_equal "incomplete", report.fetch("status")
    refute report.fetch("complete")
    assert_equal "evaluation_error", report.fetch("failure_class")
    assert_equal 0, report.fetch("domain_size")
    assert_equal 0, report.fetch("witness_count")
    assert_empty report.fetch("witnesses")
    assert_match(/empty/, report.fetch("error"))
  end

  def test_empty_domain_with_real_tools_is_incomplete_and_has_no_witness
    skip "real Quint and Z3 are required" unless quint_executable && z3_executable

    report = B.validate("x > 0", variables: %w[x], domains: { "x" => [] },
                        quint_executable: quint_executable, z3_executable: z3_executable)
    assert_equal "incomplete", report.fetch("status")
    refute report.fetch("complete")
    assert_equal "evaluation_error", report.fetch("failure_class")
    assert_equal 0, report.fetch("domain_size")
    assert_empty report.fetch("witnesses")
  end

  def test_unbound_variable_is_incomplete
    report = B.validate("x > 0", variables: [], domains: {})
    assert_equal "incomplete", report.fetch("status")
    assert_equal "unbound_variable", report.fetch("failure_class")
    assert_match(/unbound variable/, report.fetch("error"))
  end

  def test_type_and_syntax_failures_are_distinguished
    type = B.validate("x > 0", variables: %w[x], domains: { "x" => ["bad"] }, types: { "x" => "int" })
    assert_equal "type_violation", type.fetch("failure_class"), type.inspect

    syntax = B.validate("if a then b else c", variables: %w[a b c], domains: { "a" => [true], "b" => [true], "c" => [true] })
    assert_equal "unsupported_syntax", syntax.fetch("failure_class"), syntax.inspect
  end

  def test_backend_status_reports_executed_and_unsupported_backends
    supported = B.validate("x > 0", variables: %w[x], domains: { "x" => [0, 1] })
    assert_equal "executed", supported.fetch("backend_status").fetch("ruby")
    assert_equal "executed", supported.fetch("backend_status").fetch("quint")
    assert_equal "not_requested", supported.fetch("backend_status").fetch("quint_executed")
    assert_equal "not_requested", supported.fetch("backend_status").fetch("smt_executed")
    assert_equal "not_requested", supported.fetch("backend_status").fetch("smt_cvc5_executed")

    unsupported = B.validate("xs.contains(1)", variables: %w[xs], domains: { "xs" => [[1]] })
    assert_equal "unsupported", unsupported.fetch("backend_status").fetch("smt")
    assert_equal "executed", unsupported.fetch("backend_status").fetch("quint")
  end

  def test_backend_report_reports_counts_versions_and_digests
    report = B.validate("x > 0", variables: %w[x], domains: { "x" => [0, 1] })

    report.fetch("backend_report").each_value do |entry|
      assert entry.key?("required")
      assert entry.key?("requested")
      assert entry.key?("outcome")
      assert entry.key?("rows_expected")
      assert entry.key?("rows_compared")
      assert entry.key?("matches")
      assert entry.key?("mismatches")
      assert entry.key?("tool_version")
      assert entry.key?("artifact_sha256")
    end
    assert_equal 2, report.fetch("backend_report").fetch("ruby").fetch("rows_compared")
    assert_equal 2, report.fetch("backend_report").fetch("ruby").fetch("matches")
    assert_equal 0, report.fetch("backend_report").fetch("ruby").fetch("mismatches")
    assert report.fetch("backend_report").fetch("ruby").fetch("executed")
    assert_equal "internal_generated_execution", report.fetch("backend_report").fetch("ruby").fetch("execution_kind")
    assert report.fetch("backend_report").fetch("quint_executed").fetch("not_run")
    assert_equal 8, report.fetch("coverage").fetch("required_backend_rows")
    assert_equal 8, report.fetch("coverage").fetch("compared_required_rows")
    assert_match(/\A[0-9a-f]{64}\z/, report.fetch("input_sha256"))
    assert_match(/\A[0-9a-f]{64}\z/, report.fetch("artifacts").fetch("ruby").fetch("sha256"))
  end

  def test_type_mismatch_is_incomplete
    report = B.validate("x > 0", variables: %w[x], domains: { "x" => ["not-an-int"] }, types: { "x" => "int" })
    assert_equal "incomplete", report.fetch("status")
    assert_match(/do not match int/, report.fetch("error"))
  end

  def test_declared_types_are_used_by_normalization_and_evaluation
    assert_equal Set.new([1, 2]), B.normalize_value([1, 2, 1], :int_set)
    assert_equal Set.new(%w[a]), B.normalize_value(%w[a], "string_set")
    assert_equal 3, B.normalize_value(3, "int")
    assert_raises(RailsFormal::PolicyExpression::TypeMismatch) { B.normalize_value(["a"], :int_set) }
    assert_raises(RailsFormal::PolicyExpression::TypeMismatch) { B.normalize_value([true], :int_set) }
    assert_raises(RailsFormal::PolicyExpression::TypeMismatch) { B.normalize_value("3", :int) }

    node = RailsFormal::PolicyExpression.parse("xs.contains(1)")
    assert_equal true, B.evaluate_canonical(node, { "xs" => [1, 1] }, { "xs" => "int_set" })
    assert_raises(RailsFormal::PolicyExpression::TypeMismatch) do
      B.evaluate_canonical(node, { "xs" => ["a"] }, { "xs" => "int_set" })
    end
  end

  def test_declared_type_for_an_unknown_variable_is_rejected
    report = B.validate("x > 0", variables: %w[x], domains: { "x" => [1] }, types: { "y" => "int" })
    assert_equal "incomplete", report.fetch("status")
    assert_equal "type_violation", report.fetch("failure_class")
    assert_match(/outside the domain/, report.fetch("error"))
  end

  def test_wrong_set_element_type_is_rejected
    report = B.validate("xs.contains(1)", variables: %w[xs], domains: { "xs" => [[1], %w[a]] },
                        types: { "xs" => "Set[int]" })
    assert_equal "incomplete", report.fetch("status")
    assert_equal "type_violation", report.fetch("failure_class")
    assert_match(/do not match Set\[int\]/, report.fetch("error"))
  end

  def test_string_literals_are_not_ruby_interpolated
    report = B.validate('"#{1+1}" == "2"', variables: [], domains: {})
    assert_equal "partial_validated", report.fetch("status")
    assert_empty report.fetch("witnesses")
  end

  def test_generated_ruby_artifact_preserves_string_bytes_and_encoding
    values = ["quote\" slash\\ line\n snowman ☃", '#{1+1}', "\xFF".b]
    values.each do |value|
      source = B.to_ruby(RailsFormal::PolicyExpression::Literal.new(value))
      actual = eval(source) # Generated artifact is the subject under test, with trusted local input only.
      assert_equal value.bytes, actual.bytes
      assert_equal value.encoding, actual.encoding
    end
  end

  # #55.C1: compare generated Ruby source against caller-owned byte strings,
  # including Unicode normalization distinctions and a code-execution negative.
  def test_generated_ruby_literals_preserve_unicode_edges_and_keep_interpolation_inert
    Dir.mktmpdir("policy-expression-unicode-literal-") do |directory|
      marker = File.join(directory, "interpolation-ran")
      interpolation = '#{File.write(' + marker.dump + ', "executed")}'
      values = [
        "\u00e9",
        "e\u0301",
        "non-BMP: \u{1f680}",
        "separators: \u2028\u2029",
        "controls: \u0000\u0001\u001f\u007f",
        "quote: \\\"; slash: \\\\; lines: \r\n\t",
        interpolation
      ]

      generated = values.map do |value|
        source = B.to_ruby(RailsFormal::PolicyExpression::Literal.new(value))
        actual = eval(source) # Generated source is the subject; values are test-owned data.

        assert_equal value.bytes, actual.bytes, value.inspect
        assert_equal value.encoding, actual.encoding, value.inspect
        actual
      end
      assert_equal values.fetch(0), values.fetch(1).unicode_normalize(:nfc)
      refute_equal generated.fetch(0).bytes, generated.fetch(1).bytes
      refute File.exist?(marker)
    end
  end

  def test_ruby_artifact_override_rejects_unsafe_eval_without_running_it
    Dir.mktmpdir("policy-expression-unsafe-eval-") do |directory|
      marker = File.join(directory, "marker")
      malicious = "->() { File.write(#{marker.dump}, 'executed'); true }"

      report = B.validate("true", variables: [], domains: {}, ruby_source: malicious)

      assert_equal "incomplete", report.fetch("status")
      assert_equal "evaluation_error", report.fetch("failure_class")
      assert_equal "rejected", report.fetch("backend_report").fetch("ruby").fetch("execution_kind")
      refute File.exist?(marker)
    end
  end

  def test_ruby_artifact_override_rejects_reordered_parameters
    report = B.validate("x == y", variables: %w[x y], domains: { "x" => [1, 2], "y" => [1, 2] },
                        ruby_source: "->(y, x) { x == y }")

    assert_equal "incomplete", report.fetch("status")
    assert_equal "evaluation_error", report.fetch("failure_class")
    assert_equal "error", report.fetch("backend_report").fetch("ruby").fetch("status")
    assert_equal "rejected", report.fetch("backend_report").fetch("ruby").fetch("execution_kind")
  end

  def test_ruby_artifact_override_is_labeled_as_interpreted_execution
    report = B.validate("x > 0", variables: %w[x], domains: { "x" => [0, 1] },
                        ruby_source: "->(x) { x > 0 }")

    assert_equal "interpreted_override", report.fetch("backend_report").fetch("ruby").fetch("execution_kind")
    assert_equal 2, report.fetch("backend_report").fetch("ruby").fetch("rows_compared")
  end

  def test_unsafe_variable_names_are_rejected
    variable = RailsFormal::PolicyExpression::Variable.new("x; system('true')")
    assert_raises(ArgumentError) { B.to_ruby(variable) }
  end

  def test_set_membership_is_rejected_by_smt_and_reported_incomplete
    report = B.validate("xs.contains(2)", variables: %w[xs], domains: { "xs" => [[1, 2], [3]] })
    assert_equal "incomplete", report.fetch("status")
    assert_includes report.fetch("smt"), "set membership"
    assert_empty report.fetch("witnesses")
  end

  def test_unsupported_smt_fragment_blocks_full_scope
    skip "real Quint and Z3 are required" unless quint_executable && z3_executable

    report = validate_fixture("set_membership", quint_executable: quint_executable, z3_executable: z3_executable)

    assert_equal "incomplete", report.fetch("status")
    refute report.fetch("complete")
    assert_equal "unsupported", report.fetch("backend_status").fetch("smt")
    assert_equal "unsupported", report.fetch("smt_execution").fetch("status")
    assert_equal "consistent", report.fetch("quint_execution").fetch("status")
    refute report.fetch("artifacts").fetch("smt").fetch("supported")
    assert_empty report.fetch("witnesses")
  end

  def test_typing_mirror_accepts_extensional_set_equality_and_contextual_empty_sets
    typing = RailsFormal::PolicyExpressionTyping
    parse = RailsFormal::PolicyExpression.method(:parse)
    types = { "xs" => "Set[int]" }

    assert_equal :bool, typing.type_of(parse.call("xs == Set(2, 1)"), types)
    assert_equal :bool, typing.type_of(parse.call("xs == Set()"), types)
    assert_nil typing.type_of(parse.call("xs == 1"), types)
    assert_nil typing.type_of(parse.call("Set() == Set()"), {})
  end

  def test_set_order_duplicates_empty_and_size_are_extensional
    cases = [
      ["xs == Set(2, 1)", [[1, 2, 1]], true],
      ["xs == Set(1)", [[1, 1, 1]], true],
      ["xs != Set(1, 3)", [[1, 2]], true],
      ["xs == Set()", [[]], true],
      ["xs == Set(1)", [[]], false],
      ["xs.size() == 2", [[1, 1, 2, 2]], true],
      ["xs.size() > 2", [[1, 1, 2]], false]
    ]
    cases.each do |expression, domain, expected|
      report = B.validate(expression, variables: %w[xs], domains: { "xs" => domain },
                          types: { "xs" => "Set[int]" })
      assert_equal "incomplete", report.fetch("status"), expression
      assert_empty report.fetch("witnesses"), expression
      assert_equal domain.length, report.fetch("backend_matches").fetch("ruby"), expression
      assert_equal domain.length, report.fetch("backend_matches").fetch("quint"), expression
      assert_equal expected, B.evaluate_canonical(RailsFormal::PolicyExpression.parse(expression),
                                                  { "xs" => domain.first }, { "xs" => "Set[int]" })
    end
  end

  def test_short_circuit_and_unbound_are_distinguished_in_the_canonical_evaluator
    parse = RailsFormal::PolicyExpression.method(:parse)
    evaluate = RailsFormal::PolicyExpression.method(:evaluate_row)

    assert_equal false, evaluate.call(parse.call("false and missing == 1"), {})
    assert_equal true, evaluate.call(parse.call("true or missing == 1"), {})
    assert_raises(RailsFormal::PolicyExpression::UnboundVariable) do
      evaluate.call(parse.call("missing == 1"), {})
    end
  end

  def test_json_roundtrip_preserves_nested_ast
    node = RailsFormal::PolicyExpression.parse("(x > 0 and not(y == \"a\")) or xs.contains(2)")
    encoded = B.to_json(node)
    decoded = B.from_json(encoded)
    assert_equal B.to_json(node), B.to_json(decoded)
  end

  def test_real_quint_cli_agrees_on_the_finite_domain
    skip "set QUINT_BIN or install the vendored Quint CLI" unless quint_executable

    report = B.validate("x > 0 and y == \"a\"", variables: %w[x y],
                        domains: { "x" => [-1, 0, 1, 2], "y" => %w[a b] },
                        quint_executable: quint_executable)
    assert_equal "partial_validated", report.fetch("status"), report.inspect
    refute report.fetch("complete")
    assert_equal "custom", report.fetch("validation_scope").fetch("name")
    assert_includes report.fetch("validation_scope").fetch("required_backends"), "quint_executed"
    assert_equal "consistent", report.fetch("quint_execution").fetch("status")
    assert_match(/\A0\.35\.0/, report.fetch("quint_execution").fetch("tool_version"))
    assert_equal 8, report.fetch("backend_matches").fetch("quint_executed")
    assert_empty report.fetch("witnesses")
  end

  def test_mutated_quint_artifact_is_rejected_by_the_real_quint_cli
    skip "set QUINT_BIN or install the vendored Quint CLI" unless quint_executable

    report = B.validate("x > 0", variables: %w[x], domains: { "x" => [-1, 0, 1, 2] },
                        quint_executable: quint_executable)
    assert_equal "partial_validated", report.fetch("status"), report.inspect

    mutated = report.fetch("quint").sub(" > ", " < ")
    detected = B.validate("x > 0", variables: %w[x], domains: { "x" => [-1, 0, 1, 2] },
                          quint_source: mutated, quint_executable: quint_executable)
    assert_equal "disagree", detected.fetch("status"), detected.inspect
    assert_equal "disagree", detected.fetch("quint_execution").fetch("status")
    assert_operator detected.fetch("backend_matches").fetch("quint_executed"), :<, 4
    refute_empty detected.fetch("witnesses")
  end

  def test_missing_real_quint_binary_fails_closed
    report = B.validate("x > 0", variables: %w[x], domains: { "x" => [1] },
                        quint_executable: "definitely-not-a-quint-binary")
    assert_equal "incomplete", report.fetch("status")
    assert_match(/unavailable/, report.fetch("quint_execution").fetch("status"))
  end

  def test_missing_real_z3_and_cvc5_binaries_fail_closed
    report = B.validate("x > 0", variables: %w[x], domains: { "x" => [1] },
                        z3_executable: "definitely-not-a-z3-binary",
                        cvc5_executable: "definitely-not-a-cvc5-binary")
    assert_equal "incomplete", report.fetch("status")
    assert_match(/unavailable/, report.fetch("smt_execution").fetch("status"))
    assert_match(/unavailable/, report.fetch("cvc5_execution").fetch("status"))
    refute report.fetch("complete")
  end

  def test_non_boolean_policy_expression_fails_closed
    report = B.validate("x", variables: %w[x], domains: { "x" => [1, 2] })
    assert_equal "incomplete", report.fetch("status")
    assert_match(/well-typed Bool|must evaluate to Bool/, report.fetch("error"))
  end

  def test_expression_type_mismatches_fail_closed
    [
      ['x == "a"', { "x" => [1, 2] }],
      ['x > "a"', { "x" => [1, 2] }],
      ['xs.contains("a")', { "xs" => [[1, 2]] }],
      ["xs == 1", { "xs" => [[1, 2]] }],
      ["s.contains(1)", { "s" => [%w[a b]] }]
    ].each do |expression, domains|
      report = B.validate(expression, variables: domains.keys, domains: domains)
      assert_equal "incomplete", report.fetch("status"), expression
      assert_match(/well-typed Bool|not a well-typed|type/i, report.fetch("error"), expression)
    end
  end

  def test_nullable_or_empty_set_domains_require_an_explicit_type
    report = B.validate("xs.contains(1)", variables: %w[xs], domains: { "xs" => [[], []] })
    assert_equal "incomplete", report.fetch("status")
    assert_match(/cannot infer type/, report.fetch("error"))

    typed = B.validate("xs.contains(1)", variables: %w[xs], domains: { "xs" => [[], [1]] },
                       types: { "xs" => "int_set" })
    assert_equal "incomplete", typed.fetch("status")
    assert_empty typed.fetch("witnesses")
  end

  def test_ruby_literal_source_escapes_interpolation_without_eval
    node = RailsFormal::PolicyExpression::Literal.new('#{1+1}')
    source = B.to_ruby(node)

    assert_includes source, '\#{1+1}'
    refute_match(/(?<!\\)#\{/, source)
  end

  def test_smt_string_literals_follow_solver_quoting
    node = RailsFormal::PolicyExpression::Compare.new(
      "==",
      RailsFormal::PolicyExpression::Variable.new("s"),
      RailsFormal::PolicyExpression::Literal.new('a"b')
    )
    assert_equal '(= s "a""b")', B.to_smt(node)
    assert B::SMT.evaluate('(= s "a""b")', { "s" => 'a"b' })
    refute B::SMT.evaluate('(= s "a""b")', { "s" => "ab" })
  end

  def test_real_z3_handles_quotes_backslashes_newlines_and_unicode_strings
    skip "set Z3_BIN or install z3 to run the real Z3 differential" unless z3_executable

    cases = [
      ['s == "a\"b"', ['a"b', "ab"]],
      ['s == "a\\b"', ["a\\b", "ab"]],
      ['s == "line\nbreak"', ["line\nbreak", "line break"]],
      ['s == "日本語"', %w[日本語 日本]]
    ]
    cases.each do |expression, domain|
      report = B.validate(expression, variables: %w[s], domains: { "s" => domain },
                          z3_executable: z3_executable)
      assert_equal "partial_validated", report.fetch("status"), "#{expression}: #{report.inspect}"
      assert_equal 2, report.fetch("backend_matches").fetch("smt_executed"), expression
    end
  end

  def test_ruby_reserved_words_are_rejected_as_variables
    %w[end class nil self __FILE__ val type as let forall _].each do |name|
      assert_raises(ArgumentError) { B.to_ruby(RailsFormal::PolicyExpression::Variable.new(name)) }
      report = B.validate(name, variables: [name], domains: { name => [true] })
      assert_equal "incomplete", report.fetch("status"), name
      assert_match(/reserved identifier/, report.fetch("error"), name)
    end
  end

  def test_target_reserved_identifiers_fail_closed_even_with_real_tools
    skip "real Quint and Z3 are required" unless quint_executable && z3_executable

    [["val > 0", quint_executable], ["as > 0", z3_executable]].each do |expression, _tool|
      report = B.validate(expression, variables: [expression.split.first],
                          domains: { expression.split.first => [0, 1] },
                          quint_executable: quint_executable, z3_executable: z3_executable)
      assert_equal "incomplete", report.fetch("status"), expression
      assert_match(/reserved identifier/, report.fetch("error"), expression)
      refute report.fetch("status") == "translation_validated"
    end
  end

  def test_target_reserved_identifiers_are_rejected_by_serializers
    variable = RailsFormal::PolicyExpression::Variable.new("val")
    assert_raises(RailsFormal::PolicyExpression::UnsupportedSyntax) do
      RailsFormal::PolicyExpression.to_quint(variable)
    end
    assert_raises(B::UnsupportedForSMT) do
      B.to_smt(RailsFormal::PolicyExpression::Compare.new(">", RailsFormal::PolicyExpression::Variable.new("as"),
                                                         RailsFormal::PolicyExpression::Literal.new(0)))
    end
  end

  def test_control_characters_roundtrip_through_quint_literals
    value = "\u001f"
    literal = RailsFormal::PolicyExpression::Literal.new(value)
    source = RailsFormal::PolicyExpression.to_quint(literal)

    assert_includes source, '\u{1f}'
    assert_equal value, RailsFormal::PolicyExpression.parse_value(source)
  end

  def test_explicit_boolean_set_type_is_recognized
    report = B.validate("flags.contains(true)", variables: %w[flags],
                        domains: { "flags" => [[], []] }, types: { "flags" => "bool_set" })
    assert_equal "incomplete", report.fetch("status")
    refute_match(/unknown variable type/, report["error"].to_s)
    refute_match(/not a well-typed Bool/, report["error"].to_s)
  end

  def test_missing_variable_domain_fails_closed
    assert_raises(ArgumentError) do
      B.validate("x > 0", variables: %w[x], domains: {})
    end
  end

  def test_quint_string_literals_use_quint_escaping
    node = RailsFormal::PolicyExpression::Compare.new(
      "==",
      RailsFormal::PolicyExpression::Variable.new("s"),
      RailsFormal::PolicyExpression::Literal.new('a"b')
    )
    assert_equal '(s == "a\u{22}b")', B::PE.to_quint(node)
    assert_equal 'a"b', B::PE.parse_value(B::PE.to_quint(RailsFormal::PolicyExpression::Literal.new('a"b')))
  end

  def test_real_quint_handles_quotes_backslashes_newlines_and_unicode_strings
    skip "set QUINT_BIN or install the vendored Quint CLI" unless quint_executable

    cases = [
      ['s == "a\"b"', ['a"b', "ab"]],
      ['s == "a\\b"', ["a\\b", "ab"]],
      ['s == "line\nbreak"', ["line\nbreak", "line break"]],
      ['s == "日本語"', %w[日本語 日本]]
    ]
    cases.each do |expression, domain|
      report = B.validate(expression, variables: %w[s], domains: { "s" => domain },
                          quint_executable: quint_executable)
      assert_equal "consistent", report.fetch("quint_execution").fetch("status"), "#{expression}: #{report.inspect}"
      assert_equal 2, report.fetch("backend_matches").fetch("quint_executed"), expression
    end
  end

  def test_real_z3_cli_agrees_on_the_finite_domain
    skip "set Z3_BIN to run the real Z3 differential" unless z3_executable

    report = B.validate("x > 0 and y == \"a\"", variables: %w[x y],
                        domains: { "x" => [-1, 0, 1, 2], "y" => %w[a b] },
                        z3_executable: z3_executable)
    assert_equal "partial_validated", report.fetch("status"), report.inspect
    refute report.fetch("complete")
    assert_equal "consistent", report.fetch("smt_execution").fetch("status")
    assert_match(/Z3 version/, report.fetch("smt_execution").fetch("tool_version"))
    assert_equal 8, report.fetch("backend_matches").fetch("smt_executed")
    assert_empty report.fetch("witnesses")
  end

  def test_mutated_smt_artifact_is_rejected_by_real_z3
    skip "set Z3_BIN to run the real Z3 differential" unless z3_executable

    report = B.validate("x > 0", variables: %w[x], domains: { "x" => [-1, 0, 1, 2] },
                        z3_executable: z3_executable)
    assert_equal "partial_validated", report.fetch("status"), report.inspect

    mutated = report.fetch("smt").sub("(> x 0)", "(< x 0)")
    detected = B.validate("x > 0", variables: %w[x], domains: { "x" => [-1, 0, 1, 2] },
                          smt_source: mutated, z3_executable: z3_executable)
    assert_equal "disagree", detected.fetch("status"), detected.inspect
    assert_equal "disagree", detected.fetch("smt_execution").fetch("status")
    assert_operator detected.fetch("backend_matches").fetch("smt_executed"), :<, 4
    refute_empty detected.fetch("witnesses")
  end

  def test_explicit_internal_scope_with_real_tools_remains_partial
    skip "real Quint and Z3 are required" unless quint_executable && z3_executable

    report = B.validate("x > 0", variables: %w[x], domains: { "x" => [0, 1] }, scope: :internal,
                        quint_executable: quint_executable, z3_executable: z3_executable)

    assert_equal "partial_validated", report.fetch("status")
    assert_equal "internal", report.fetch("validation_scope").fetch("name")
    assert_includes report.fetch("validation_scope").fetch("optional_backends"), "quint_executed"
    assert_equal "consistent", report.fetch("quint_execution").fetch("status")
    assert_equal "consistent", report.fetch("smt_execution").fetch("status")
  end

  def test_custom_scope_with_only_real_backends_does_not_claim_full_validation
    skip "real Quint and Z3 are required" unless quint_executable && z3_executable

    report = B.validate("x > 0", variables: %w[x], domains: { "x" => [0, 1] },
                        required_backends: %w[quint_executed smt_executed],
                        quint_executable: quint_executable, z3_executable: z3_executable)

    assert_equal "partial_validated", report.fetch("status")
    refute report.fetch("complete")
    assert_equal %w[quint_executed smt_executed], report.fetch("validation_scope").fetch("required_backends")
    assert_equal "consistent", report.fetch("quint_execution").fetch("status")
    assert_equal "consistent", report.fetch("smt_execution").fetch("status")
  end

  def test_unknown_required_backend_is_rejected
    assert_raises(ArgumentError) do
      B.validate("x > 0", variables: %w[x], domains: { "x" => [1] },
                 required_backends: %w[ruby lean])
    end
  end

  private

  def fixture_cases
    @fixture_cases ||= JSON.parse(File.read(FIXTURE_PATH, encoding: "utf-8")).fetch("cases").to_h do |fixture|
      [fixture.fetch("id"), fixture]
    end
  end

  def validate_fixture(id, **options)
    fixture = fixture_cases.fetch(id)
    B.validate(fixture.fetch("expression"), variables: fixture.fetch("variables"),
               domains: fixture.fetch("domains"), types: fixture.fetch("types"), **options)
  end

  def with_stubbed_quint_run(fake)
    original = B::QUINT.method(:run)
    previous_verbose = $VERBOSE
    $VERBOSE = nil
    B::QUINT.define_singleton_method(:run) { |*_args, **_kwargs| fake }
    yield
  ensure
    B::QUINT.define_singleton_method(:run, original)
    $VERBOSE = previous_verbose
  end

  def z3_executable
    return ENV["Z3_BIN"] if ENV["Z3_BIN"] && !ENV["Z3_BIN"].empty?
    return "z3" if system("z3 --version", out: File::NULL, err: File::NULL)

    nil
  end

  def quint_executable
    return ENV["QUINT_BIN"] if ENV["QUINT_BIN"] && !ENV["QUINT_BIN"].empty?

    relative = Gem.win_platform? ? "quint.cmd" : "quint"
    path = File.expand_path("../tools/quint/node_modules/.bin/#{relative}", __dir__)
    File.exist?(path) ? path : nil
  end

  def cvc5_executable
    explicit = ENV["CVC5_BIN"].to_s
    return explicit unless explicit.empty?
    return "cvc5" if system("cvc5 --version", out: File::NULL, err: File::NULL)

    nil
  end
end
