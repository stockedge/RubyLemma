# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "tmpdir"
require "fileutils"
require_relative "../lib/rails_formal/string_candidate_ambiguity"

class StringCandidateAmbiguityTest < Minitest::Test
  ALLOWED_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
  W169A_THEOREMS = %w[
    and_absorption_or
    or_absorption_and
    eqConst_implies_startsWith_self
    eqConst_implies_endsWith_self
    eqConst_and_startsWith_equiv_of_prefix
    eqConst_and_startsWith_false_of_mismatch
    eqConst_and_endsWith_equiv_of_suffix
    eqConst_and_endsWith_false_of_mismatch
    lengthBetween_empty_false
    eqConst_implies_length_eq
    eqConst_and_minLength_equiv
    eqConst_and_maxLength_false
  ].freeze

  def test_clean_lake_project_builds_dependencies_and_rejects_stale_objects
    Dir.mktmpdir("ambiguity-lake") do |root|
      FileUtils.cp(File.expand_path("../lean-toolchain", __dir__), root)
      File.write(File.join(root, "lakefile.toml"), <<~TOML)
        name = "ambiguity"
        [[lean_lib]]
        name = "Rails"
      TOML
      rails = File.join(root, "Rails")
      Dir.mkdir(rails)
      %w[StringAmbiguity CollectionAmbiguity].each do |name|
        FileUtils.cp(File.expand_path("../Rails/#{name}.lean", __dir__), rails)
      end
      candidates = [2, 1].map { |n| candidate("min#{n}", "op" => "minLength", "value" => n) }
      check = -> { RailsFormal::StringCandidateAmbiguity.check_all_strings_lean(candidates, repo_root: root) }
      result = check.call
      assert_equal "ambiguous", result["status"], result.inspect
      assert_equal "a", result["witness_input"]
      assert_equal "lean_checked", result.dig("proof", "status")
      File.open(File.join(rails, "StringAmbiguity.lean"), "a") { |f| f.puts "\n#check MissingAmbiguityDeclaration" }
      stale = check.call
      assert_equal "unknown", stale["status"]
      assert_equal "lean_dependency_build_failed", stale.dig("proof", "reason")
    end
  end

  def candidate(candidate_id, predicate)
    { "candidate_id" => candidate_id, "string_predicate" => predicate }
  end

  def check_pair(left, right)
    RailsFormal::StringCandidateAmbiguity.check_all_strings_lean([
      candidate("left", left),
      candidate("right", right)
    ])
  end

  def assert_universal_equivalence(left, right, expected_theorem)
    result = check_pair(left, right)

    assert_equal "equivalent", result.fetch("status"), result.inspect
    assert_equal "all_strings_lean_checked", result.fetch("scope")
    proof = result.fetch("proof")
    assert_equal "lean_checked", proof.fetch("status"), proof.fetch("stderr")
    assert_equal ["string_candidates_equivalent"], proof.fetch("theorem_names")
    assert_equal "lake env lean --stdin", proof.fetch("command")
    assert_equal 0, proof.fetch("exit_code")
    assert_empty proof.fetch("forbidden_axioms")
    source = proof.fetch("lean_source")
    assert_includes source, "import Rails.CollectionAmbiguity"
    assert_includes source, expected_theorem
    refute_includes source, "native_decide"
    refute_includes source, "sorry"
    dependencies = proof.fetch("axiom_dependencies").values.flatten.uniq
    assert_empty dependencies - ALLOWED_AXIOMS
    refute_includes dependencies, "sorryAx"
    result
  end

  def assert_distinguishing_witness(left, right)
    result = check_pair(left, right)

    assert_equal "ambiguous", result.fetch("status"), result.inspect
    assert_equal "all_strings_lean_checked", result.fetch("scope")
    witness = result.fetch("witness_input")
    assert_kind_of String, witness
    outputs = result.fetch("candidate_outputs")
    assert_equal 2, outputs.values.uniq.length
    proof = result.fetch("proof")
    assert_equal "lean_checked", proof.fetch("status"), proof.fetch("stderr")
    assert_equal ["string_candidates_distinguished"], proof.fetch("theorem_names")
    assert_empty proof.fetch("forbidden_axioms")
    source = proof.fetch("lean_source")
    assert_includes source, "import Rails.CollectionAmbiguity"
    refute_includes source, "native_decide"
    refute_includes source, "sorry"
    dependencies = proof.fetch("axiom_dependencies").values.flatten.uniq
    assert_empty dependencies - ALLOWED_AXIOMS
    refute_includes dependencies, "sorryAx"
    result
  end

  def test_eqConst_and_startsWith_prefix_is_equivalent_universally
    assert_universal_equivalence(
      { "op" => "eqConst", "arg" => "VIP-1" },
      {
        "op" => "and",
        "left" => { "op" => "eqConst", "arg" => "VIP-1" },
        "right" => { "op" => "startsWith", "arg" => "VIP-" }
      },
      "eqConst_and_startsWith_equiv_of_prefix"
    )
  end

  def test_eqConst_and_endsWith_suffix_is_equivalent_universally
    assert_universal_equivalence(
      { "op" => "eqConst", "arg" => "VIP-1" },
      {
        "op" => "and",
        "left" => { "op" => "eqConst", "arg" => "VIP-1" },
        "right" => { "op" => "endsWith", "arg" => "-1" }
      },
      "eqConst_and_endsWith_equiv_of_suffix"
    )
  end

  def test_eqConst_and_minLength_is_equivalent_universally
    assert_universal_equivalence(
      { "op" => "eqConst", "arg" => "VIP-1" },
      {
        "op" => "and",
        "left" => { "op" => "eqConst", "arg" => "VIP-1" },
        "right" => { "op" => "minLength", "value" => 3 }
      },
      "eqConst_and_minLength_equiv"
    )
  end

  def test_eqConst_with_mismatched_startsWith_is_contradictory_universally
    result = assert_universal_equivalence(
      {
        "op" => "and",
        "left" => { "op" => "eqConst", "arg" => "VIP-1" },
        "right" => { "op" => "startsWith", "arg" => "BAD-" }
      },
      { "op" => "const", "value" => false },
      "eqConst_and_startsWith_false_of_mismatch"
    )
    assert_includes result.fetch("proof").fetch("lean_source"), "False"
  end

  def test_eqConst_with_too_small_maxLength_is_contradictory_universally
    result = assert_universal_equivalence(
      {
        "op" => "and",
        "left" => { "op" => "eqConst", "arg" => "VIP-1" },
        "right" => { "op" => "maxLength", "value" => 2 }
      },
      { "op" => "const", "value" => false },
      "eqConst_and_maxLength_false"
    )
    assert_includes result.fetch("proof").fetch("lean_source"), "False"
  end

  def test_or_absorbs_repeated_and_conjunct_universally
    assert_universal_equivalence(
      {
        "op" => "or",
        "left" => { "op" => "startsWith", "arg" => "a" },
        "right" => {
          "op" => "and",
          "left" => { "op" => "startsWith", "arg" => "a" },
          "right" => { "op" => "endsWith", "arg" => "z" }
        }
      },
      { "op" => "startsWith", "arg" => "a" },
      "or_absorption_and"
    )
  end

  def test_and_absorbs_repeated_or_disjunct_universally
    assert_universal_equivalence(
      {
        "op" => "and",
        "left" => { "op" => "startsWith", "arg" => "a" },
        "right" => {
          "op" => "or",
          "left" => { "op" => "startsWith", "arg" => "a" },
          "right" => { "op" => "endsWith", "arg" => "z" }
        }
      },
      { "op" => "startsWith", "arg" => "a" },
      "and_absorption_or"
    )
  end

  def test_eqConst_and_startsWith_prefix_has_distinguishing_witness
    result = assert_distinguishing_witness(
      { "op" => "eqConst", "arg" => "VIP-1" },
      { "op" => "startsWith", "arg" => "VIP-" }
    )
    witness = result.fetch("witness_input")
    outputs = result.fetch("candidate_outputs")
    assert_equal(witness == "VIP-1", outputs.fetch("left"))
    assert_equal(witness.start_with?("VIP-"), outputs.fetch("right"))
    refute_equal outputs.fetch("left"), outputs.fetch("right")
  end

  def test_eqConst_and_minLength_has_distinguishing_witness
    result = assert_distinguishing_witness(
      { "op" => "eqConst", "arg" => "abc" },
      { "op" => "minLength", "value" => 3 }
    )
    witness = result.fetch("witness_input")
    outputs = result.fetch("candidate_outputs")
    assert_equal(witness == "abc", outputs.fetch("left"))
    assert_equal(witness.length >= 3, outputs.fetch("right"))
    refute_equal outputs.fetch("left"), outputs.fetch("right")
  end

  def test_unsupported_and_malformed_inputs_fail_closed_as_unknown
    supported = candidate("supported", { "op" => "eqConst", "arg" => "VIP-1" })
    invalid_candidate_sets = [
      [candidate("regex", /^VIP-/), supported],
      [{ "candidate_id" => "missing_descriptor" }, supported],
      [candidate("malformed_or", {
        "op" => "or",
        "left" => { "op" => "startsWith", "arg" => "a" }
      }), supported],
      [supported, supported.merge("candidate_id" => "supported")]
    ]

    invalid_candidate_sets.each do |candidates|
      result = RailsFormal::StringCandidateAmbiguity.check_all_strings_lean(candidates)

      assert_equal "unknown", result.fetch("status"), candidates.inspect
      assert_equal "unsupported_or_unproved", result.fetch("scope"), candidates.inspect
      assert result.fetch("reason").is_a?(String) && !result.fetch("reason").empty?
      refute_equal "lean_checked", result.dig("proof", "status")
    end
  end

  def test_eqConst_implication_atoms_cover_swapped_and_redundant_bounds
    eq_const = { "op" => "eqConst", "arg" => "VIP-1" }
    cases = [
      [{ "op" => "and", "left" => { "op" => "startsWith", "arg" => "VIP-" }, "right" => eq_const },
       "eqConst_implies_startsWith_self"],
      [{ "op" => "and", "left" => { "op" => "endsWith", "arg" => "-1" }, "right" => eq_const },
       "eqConst_implies_endsWith_self"],
      [{ "op" => "and", "left" => { "op" => "minLength", "value" => 3 }, "right" => eq_const },
       "eqConst_implies_length_eq"],
      [{ "op" => "and", "left" => eq_const, "right" => { "op" => "maxLength", "value" => 10 } },
       "eqConst_implies_length_eq"]
    ]

    cases.each do |conjunction, expected_theorem|
      assert_universal_equivalence(eq_const, conjunction, expected_theorem)
    end
  end

  def test_w169a_theorems_depend_only_on_standard_axioms
    source = [
      "import Rails.StringAmbiguity",
      "import Rails.CollectionAmbiguity",
      "",
      "open Rails.StringAmbiguity",
      "open Rails.CollectionAmbiguity",
      "",
      *W169A_THEOREMS.map { |theorem| "#print axioms #{theorem}" }
    ].join("\n") + "\n"
    repo_root = File.expand_path("..", __dir__)
    stdout, stderr, status = Open3.capture3(
      "lake", "env", "lean", "--stdin", stdin_data: source, chdir: repo_root
    )

    assert status.success?, "lean --stdin failed: #{stderr}\n#{stdout}"
    W169A_THEOREMS.each do |theorem|
      assert_match(
        /'[^']*#{Regexp.escape(theorem)}' (?:does not depend on any axioms|depends on axioms:)/,
        stdout,
        "missing #print axioms output for #{theorem}"
      )
    end
    refute_includes stdout, "sorryAx"
    axioms = stdout.scan(/depends on axioms: \[([^\]]*)\]/m).flatten
                   .flat_map { |body| body.split(/[,\s]+/) }.reject(&:empty?)
    assert_empty axioms - ALLOWED_AXIOMS, "unexpected axioms: #{axioms - ALLOWED_AXIOMS}"
  end
end
