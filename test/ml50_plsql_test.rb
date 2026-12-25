# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_plsql"

class ML50PLSQLTest < Minitest::Test
  def test_number_null_and_rollback
    result = Dir.mktmpdir { |dir| PLSQLApproval.verify(dir, model_only: true) }
    assert_equal "blocked", result[:native_status]
    refute result[:release_eligible]
    refute result.key?(:source)
    assert_equal 9, result[:axioms].size
    assert_equal [5, 2], result.dig(:ir, :amount)
    cases = result[:inputs].zip(result[:lean]).to_h
    assert_equal 728, cases.size
    %w[N E].each { |tag| assert_equal "denied -999999 _", cases.fetch([-999999, tag, 999995]) }
    assert_equal "overflow 0 _", cases.fetch([0, "S", 999995])
    assert_equal "overflow 999999 _", cases.fetch([999999, "A", -999995])
    assert_equal "denied 0 _", cases.fetch([0, "A", -999994])
    assert_equal "denied 0 _", cases.fetch([0, "A", "N"])
    assert_equal "denied 0 _", cases.fetch([0, "A", 4])
    assert_equal "approved 0 1", cases.fetch([0, "A", 5])
    assert_equal "approved 999999 50000", cases.fetch([999999, "S", 500004])
    assert_equal "denied 999999 _", cases.fetch([999999, "S", 500005])
  end

  def test_transaction_script
    source = File.read(PLSQLApproval::FIXTURE)
    script = PLSQLApproval.script(source, [[12, "E", "N"], [34, "S", 5]])
    assert_includes script, "run_one(12, '', null);"
    assert_includes script, "run_one(34, ' ', 5);"
    assert_includes script, "create private temporary table"
    assert_equal 2, script.scan("rollback to before_approval;").size
    assert_includes script, "rollback to start_case;"
    assert_raises(KeyError) { PLSQLApproval.script(source, [[0, "invalid", 0]]) }
    assert_raises(RuntimeError) { PLSQLApproval.script(source, [[0, "N", "123"]]) }
  end

  def test_mutation_inputs
    source = File.read(PLSQLApproval::FIXTURE)
    variants = PLSQLApproval::CHANGES.map { |a, b| source.sub(a, b) }
    assert_equal 8, variants.uniq.size
    variants.each { |v| assert_raises(RuntimeError) { PLSQLApproval.lower(v) } }
  end
end
