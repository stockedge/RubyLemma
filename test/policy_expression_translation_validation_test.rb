# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/policy_expression_backends"

# #7 R1-R5 focused checks. These complement the broader backend suite with:
# * an explicit machine-readable target/semantics scope;
# * generated-artifact readback;
# * an unbounded SMT theorem with a proof digest and a canonical SAT recheck;
# * the concrete operator/boundary/set/short-circuit negatives from the review;
# * a per-backend coverage ledger rather than a total test count.
class PolicyExpressionTranslationValidationTest < Minitest::Test
  B = RailsFormal::PolicyExpressionBackends
  PE = RailsFormal::PolicyExpression
  ROOT = File.expand_path("..", __dir__)
  STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze

  def test_scope_matrix_defines_grammar_values_and_backend_statuses
    scope = B.semantics_scope
    assert_includes scope.fetch("canonical_ir").fetch("constructs"), "contains"
    assert_includes scope.fetch("canonical_ir").fetch("set_equality"), "order and duplicates"
    assert_includes scope.fetch("canonical_ir").fetch("short_circuit"), "short-circuited"
    assert_includes scope.fetch("canonical_ir").fetch("unbound"), "never treats"
    assert_equal "scalar SMT-LIB prefix fragment", scope.dig("backends", "smt", "target")
    assert_includes scope.dig("backends", "smt", "unsupported"), "set membership"
    assert_equal "all canonical constructs", scope.dig("backends", "lean", "supported")
    assert scope.fetch("statuses").key?("structural_match")
    assert_includes scope.fetch("trust_boundary").join(" "), "not a universal equivalence proof"
  end

  def test_generated_artifacts_read_back_to_the_canonical_ast
    report = B.validate(
      "quota > 0 and role == \"viewer\"", variables: %w[quota role],
      domains: { "quota" => [0, 1], "role" => %w[viewer admin] },
      types: { "quota" => "int", "role" => "str" }
    )
    assert_equal "partial_validated", report.fetch("status"), report.inspect
    %w[ruby json quint smt].each do |backend|
      assert_equal "structural_match", report.dig("readbacks", backend, "status"), backend
      assert_match(/\A[0-9a-f]{64}\z/, report.dig("readbacks", backend, "artifact_sha256"))
    end
    assert report.dig("coverage", "readbacks_complete")
    assert_equal %w[ruby json smt quint quint_executed smt_executed smt_cvc5_executed lean],
                 report.dig("coverage", "backends").keys
  end

  def test_type_preserving_operator_inversion_and_argument_swap_find_witnesses
    report = B.validate("x > y", variables: %w[x y], domains: { "x" => [0, 1], "y" => [0, 1] })
    assert_equal "partial_validated", report.fetch("status")

    inverted = report.fetch("ruby").sub(" > ", " >= ")
    detected = B.validate("x > y", variables: %w[x y], domains: { "x" => [0, 1], "y" => [0, 1] },
                          ruby_source: inverted)
    assert_equal "disagree", detected.fetch("status")
    assert_includes detected.fetch("witnesses").map { |row| row.fetch("environment") }, { "x" => 0, "y" => 0 }

    swapped = report.fetch("ruby").sub("(x > y)", "(y > x)")
    refute_equal report.fetch("ruby"), swapped
    detected_swap = B.validate("x > y", variables: %w[x y], domains: { "x" => [0, 1], "y" => [0, 1] },
                               ruby_source: swapped)
    assert_equal "disagree", detected_swap.fetch("status")
    refute_empty detected_swap.fetch("witnesses")
  end

  def test_set_order_and_duplicates_are_not_a_false_readback_difference
    report = B.validate("xs == Set(2, 1)", variables: %w[xs], domains: { "xs" => [[1, 2, 1]] },
                        types: { "xs" => "Set[int]" })
    assert_equal "incomplete", report.fetch("status"), report.inspect
    assert_equal "structural_match", report.dig("readbacks", "ruby", "status")
    assert_equal "unsupported", report.dig("readbacks", "smt", "status")

    reordered = report.fetch("ruby").sub("Set.new([2, 1])", "Set.new([1, 2, 1])")
    refute_equal report.fetch("ruby"), reordered
    detected = B.validate("xs == Set(2, 1)", variables: %w[xs], domains: { "xs" => [[1, 2, 1]] },
                          types: { "xs" => "Set[int]" }, ruby_source: reordered)
    assert_equal "incomplete", detected.fetch("status"), detected.inspect
    assert_equal "structural_match", detected.dig("readbacks", "ruby", "status")
    assert_empty detected.fetch("witnesses")
  end

  def test_real_set_membership_mutation_still_finds_a_witness
    report = B.validate("xs == Set(1, 2)", variables: %w[xs], domains: { "xs" => [[1, 2], [1, 3]] },
                        types: { "xs" => "Set[int]" })
    mutated = report.fetch("ruby").sub("Set.new([1, 2])", "Set.new([1])")
    refute_equal report.fetch("ruby"), mutated
    detected = B.validate("xs == Set(1, 2)", variables: %w[xs], domains: { "xs" => [[1, 2], [1, 3]] },
                          types: { "xs" => "Set[int]" }, ruby_source: mutated)
    assert_equal "disagree", detected.fetch("status"), detected.inspect
    assert(detected.fetch("witnesses").any? { |row| row.fetch("environment") == { "xs" => [1, 2] } })
  end

  def test_string_escape_mutation_is_rejected_by_readback_and_execution
    report = B.validate('label == "a\"b"', variables: %w[label], domains: { "label" => ["a\"b", "ab"] },
                        types: { "label" => "str" })
    assert_equal "structural_match", report.dig("readbacks", "ruby", "status")
    mutated = report.fetch("ruby").sub('"a\\"b"', '"ab"')
    refute_equal report.fetch("ruby"), mutated
    detected = B.validate('label == "a\"b"', variables: %w[label], domains: { "label" => ["a\"b", "ab"] },
                          types: { "label" => "str" }, ruby_source: mutated)
    assert_equal "disagree", detected.fetch("status"), detected.inspect
    assert_equal "mismatch", detected.dig("readbacks", "ruby", "status")
    assert_equal 2, detected.fetch("backend_mismatches").fetch("ruby")
  end

  def test_short_circuit_mutation_that_unbinds_an_operand_is_not_a_pass
    report = B.validate("false and x == 1", variables: %w[x], domains: { "x" => [1] })
    assert_equal "partial_validated", report.fetch("status")
    assert_equal "structural_match", report.dig("readbacks", "ruby", "status")

    mutated = report.fetch("ruby").sub("false", "missing")
    detected = B.validate("false and x == 1", variables: %w[x], domains: { "x" => [1] }, ruby_source: mutated)
    assert_includes %w[incomplete disagree], detected.fetch("status")
    assert_equal "mismatch", detected.dig("readbacks", "ruby", "status")
    refute_equal "partial_validated", detected.fetch("status")
  end

  def test_missing_required_backend_and_skip_are_incomplete
    report = B.validate("x > 0", variables: %w[x], domains: { "x" => [1] }, scope: :full)
    assert_equal "incomplete", report.fetch("status")
    assert_equal "incomplete_backends", report.fetch("failure_class")
    assert_equal true, report.dig("coverage", "backends", "smt_executed", "not_run")
    assert_equal true, report.dig("coverage", "backends", "quint_executed", "not_run")
  end

  def test_real_z3_unbounded_equivalence_has_an_unsat_certificate
    skip "z3 is not installed" unless z3_bin

    report = B.smt_equivalence("x > 0", "0 < x", types: { "x" => "int" }, executable: z3_bin)
    assert_equal "equivalent_over_unbounded_scalar_theory", report.fetch("status"), report.inspect
    assert_equal "present", report.dig("certificate", "status")
    assert_equal true, report.dig("certificate", "well_formed")
    assert_equal false, report.dig("certificate", "independently_verified")
    assert_includes report.fetch("domain"), "unbounded"
    assert_includes report.fetch("theory"), "Int"
    assert_match(/\A[0-9a-f]{64}\z/, report.fetch("script_sha256"))
  end

  def test_real_z3_sat_witness_is_rechecked_at_the_boundary
    skip "z3 is not installed" unless z3_bin

    report = B.smt_equivalence("x > 0", "x >= 0", types: { "x" => "int" }, executable: z3_bin)
    assert_equal "distinguishable", report.fetch("status"), report.inspect
    assert_equal 0, report.dig("witness", "x")
    assert_equal "verified", report.dig("witness_recheck", "status")
    assert_equal false, report.dig("witness_recheck", "left_value")
    assert_equal true, report.dig("witness_recheck", "right_value")
  end

  def test_smt_equivalence_rejects_sets_and_missing_solver
    unsupported = B.smt_equivalence("xs.contains(1)", "xs.size() > 0", types: { "xs" => "Set[int]" },
                                   executable: z3_bin || "z3")
    assert_equal "unsupported", unsupported.fetch("status")

    missing = B.smt_equivalence("x > 0", "x >= 0", types: { "x" => "int" },
                                executable: "definitely-not-a-z3-binary")
    assert_equal "solver_unavailable", missing.fetch("status")
  end

  def test_cli_smt_equivalence_returns_the_boundary_witness
    skip "z3 is not installed" unless z3_bin

    Dir.mktmpdir("policy-smt-cli") do |directory|
      types = File.join(directory, "types.json")
      File.write(types, JSON.generate("x" => "int"))
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "tools/policy_expression_backends.rb", "--smt-equivalence",
        "--expr", "x > 0", "--right-expr", "x >= 0", "--types-file", types,
        chdir: ROOT
      )
      assert_equal 1, status.exitstatus, stderr
      report = JSON.parse(stdout)
      assert_equal "distinguishable", report.fetch("status")
      assert_equal 0, report.dig("witness", "x")
      assert_equal "verified", report.dig("witness_recheck", "status")
    end
  end

  def test_lean_target_translation_theorems_are_kernel_checked_with_standard_axioms
    skip "lake is not installed" unless system("lake --version", out: File::NULL, err: File::NULL)

    source = <<~LEAN
      import Rails.PolicyTranslation
      open Rails.PolicyExpression
      #check untranslate_translate
      #check translate_type_preserved
      #check translate_eval_preserved
      #print axioms untranslate_translate
      #print axioms translate_type_preserved
      #print axioms translate_eval_preserved
    LEAN
    Dir.mktmpdir("policy-translation-proof") do |directory|
      path = File.join(directory, "TranslationCheck.lean")
      File.write(path, source)
      output, error, status = Open3.capture3("lake", "env", "lean", path, chdir: ROOT)
      text = "#{output}#{error}"
      assert status.success?, text
      refute_includes text, "sorryAx"
      %w[untranslate_translate translate_type_preserved translate_eval_preserved].each do |name|
        assert_includes text, name
      end
      text.scan(/depends on axioms: \[(.*?)\]/m).each do |match|
        axioms = match.first.split(",").map(&:strip)
        assert_empty axioms - STANDARD_AXIOMS, axioms.inspect
      end
    end
  end

  private

  def z3_bin
    return ENV["Z3_BIN"] if ENV["Z3_BIN"] && !ENV["Z3_BIN"].empty?
    return "z3" if system("z3 --version", out: File::NULL, err: File::NULL)

    nil
  end
end
