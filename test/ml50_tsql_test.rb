# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_tsql"

class ML50TSQLTest < Minitest::Test
  def test_observations
    r = Dir.mktmpdir { |tmp| TSQLAggregate.verify(tmp, model_only: true) }
    cases = r[:inputs].zip(r[:lean]).to_h
    assert_equal "blocked", r[:native_status]
    refute r[:release_eligible]
    refute r.key?(:source)
    assert_equal 768, cases.size
    assert_equal 11, r[:axioms].size
    assert_equal "-1 -1 1 0 0 2 125 0", cases.fetch("N 5 0 0")
    assert_equal "1 0 -1 0 0 2 124 0", cases.fetch("a -5 0 0")
    assert_equal "1 1 N 0 0 2 125 0", cases.fetch("A N 0 0")
    assert_equal "0 0 2 0 0 2 125 0", cases.fetch("B 15 1 0")
    assert_equal "1 0 1 2627 1 1 125 0", cases.fetch("a 5 0 1")
    assert_equal "1 0 1 2627 -1 1 125 0", cases.fetch("a 5 1 1")
  end

  def test_fixed_domain
    src = File.read(TSQLAggregate::FIXTURE)
    script = TSQLAggregate.script(src, ["N N 0 0"])
    assert_includes script, "CREATE TABLE #ledger"
    assert_includes script, "EXEC #aggregate NULL, NULL, 0, 0;"
    assert_raises(KeyError) { TSQLAggregate.script(src, ["x 1 0 0"]) }
    assert_raises(ArgumentError) { TSQLAggregate.script(src, ["a 1.1 0 0"]) }
    edits = TSQLAggregate::CHANGES.map { |a, b| src.gsub(a, b) }
    refute_includes edits, src
    assert_equal 8, edits.uniq.size
  end
end
