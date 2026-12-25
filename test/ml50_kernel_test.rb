# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/ml50_kernel"

class ML50KernelTest < Minitest::Test
  K = RailsFormal::ML50Kernel
  EXPECTED = {
    "lean_module" => "ML50.ContractInputs", "name" => "ML50.ContractInputs.policy_eval",
    "lean_type_sha256" => "a23b76539bbc55ddc48228821e78d2c7648df3a70ade66e6974d76c804cd2ac7",
    "axioms" => %w[Classical.choice Quot.sound propext]
  }.freeze

  def test_kernel_replays_the_exact_fixture
    assert_equal EXPECTED.slice("lean_type_sha256", "axioms"), K.verify!(EXPECTED, "4.36.0")
  end

  def test_integer_import_has_the_reviewed_type_and_only_propext
    # The fresh replay of ContractInputs includes its IntegerImport dependency.
    K.run("lake", "build", "ML50.IntegerImport")
    actual = K.inspect_theorem("ML50.IntegerImport", "ML50.IntegerImport.sound")
    assert_equal "0a731b82ac6dd7e6185ce1cb0ff07109cf0551220da8dd5f0275183c2b9a18aa", actual.fetch("lean_type_sha256")
    assert_equal %w[propext], actual.fetch("axioms")
  end

  def test_s2m_contract_theorems_bind_to_kernel_checked_integer_import_proofs
    contracts = JSON.parse(File.read("ml50/evidence_contracts.json")).fetch("criteria")
    s2m = contracts.select { |_id, row| row.fetch("direction") == "source_to_model" }
    assert_equal 4, s2m.size
    K.run("lake", "build", "ML50.IntegerImport")
    seen_hashes = []
    s2m.each do |id, row|
      theorems = row.fetch("expected_theorems")
      assert_equal 1, theorems.size, id
      thm = theorems.first
      assert_equal "ML50.IntegerImport", thm.fetch("lean_module"), id
      actual = K.inspect_theorem(thm.fetch("lean_module"), thm.fetch("name"))
      assert_equal thm.fetch("lean_type_sha256"), actual.fetch("lean_type_sha256"), id
      assert_equal thm.fetch("axioms").sort, actual.fetch("axioms"), id
      seen_hashes << actual.fetch("lean_type_sha256")
    end
    assert_equal 4, seen_hashes.uniq.size
  end

  def test_rejects_a_different_theorem_in_the_same_module
    error = assert_raises(K::Failure) do
      K.verify!(EXPECTED.merge("name" => "ML50.ContractInputs.model_eval"), "4.36.0")
    end
    assert_match(/unexpected Lean type/, error.message)
  end

  def test_rejects_a_definition_and_a_false_axiom_claim
    error = assert_raises(K::Failure) do
      K.verify!(EXPECTED.merge("name" => "ML50.ContractInputs.policy"), "4.36.0")
    end
    assert_match(/expected theorem/, error.message)
    error = assert_raises(K::Failure) do
      K.verify!(EXPECTED.merge("axioms" => ["propext"]), "4.36.0")
    end
    assert_match(/axiom closure mismatch/, error.message)
  end
end
