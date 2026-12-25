# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_contract_inputs"

class ML50ContractProofTest < Minitest::Test
  C = ML50::ContractInputs

  def setup
    @contracts = JSON.parse(File.read("ml50/evidence_contracts.json")).fetch("criteria")
  end

  def test_all_contracts_and_stages_are_checked
    source, rows = C.generate(@contracts)
    assert_equal @contracts.keys.sort, rows.map { |row| row.fetch("criterion") }.uniq.sort
    assert_equal 16, rows.map { |row| row.fetch("theorem") }.uniq.size
    C.verify(source, rows)
    rows.each { |row| assert_empty row.fetch("axioms") - ML50::ProfileReplay::STANDARD_AXIOMS }
    rows.each { |row| assert_equal ["propext"], row.fetch("import_axioms") }
  end

  def test_changed_policy_literal_fails_in_lean
    source, rows = C.generate(@contracts)
    changed = source.sub("(.lit (.int 7))", "(.lit (.int 8))")
    refute_equal source, changed
    error = assert_raises(RuntimeError) { C.verify(changed, rows) }
    assert_match(/type mismatch/i, error.message)
  end

  def test_independent_source_witness_detects_wrong_precedence
    source, rows = C.generate(@contracts)
    correct = C.source_term("unit * qty + 7")
    altered = source.sub(correct, C.source_term("unit * (qty + 7)"))
    refute_equal source, altered
    assert_raises(RuntimeError) { C.verify(altered, rows) }
    ["unit / qty", "unit ** qty", "unit--qty", "012", "unit; qty", "unit()"].each do |bad|
      assert_raises(RuntimeError) { C.source_term(bad) }
    end
  end

  def test_language_substitution_and_untranslated_fields_are_rejected
    @contracts.fetch("ML50.GO.S2M.C1")["language"] = "ruby"
    assert_raises(RuntimeError) { C.generate(@contracts) }
    assert_raises(RuntimeError) { C.term("kind" => "var", "name" => "unit", "extra" => 1) }
  end
end
