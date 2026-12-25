require "minitest/autorun"
require_relative "../tools/ml50_xpp"

class Xpp155Test < Minitest::Test
  def test_transactions
    rows = Xpp155.model
    assert_equal 384,rows.uniq.length
    assert_equal %w[aborted already committed missing rejected],rows.map { |r| r.split[2] }.uniq.sort
    assert Xpp155.check(rows,rows)
    assert_raises(RuntimeError) { Xpp155.check(rows.drop(1),rows) }
    assert_raises(RuntimeError) { Xpp155.check(rows.rotate,rows) }
    assert_raises(RuntimeError) { Xpp155.check(rows.map { |r| r.gsub("none","0/0") },rows) }
    leaked = rows.map do |row|
      fields = row.split
      fields[-1] = fields[-2] if fields[2] == "aborted"
      fields.join(" ")
    end
    assert_raises(RuntimeError) { Xpp155.check(leaked,rows) }
  end
end
