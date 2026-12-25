require "minitest/autorun"
require_relative "../tools/ml50_tcsh"

class Tcsh154Test < Minitest::Test
  def test_domain
    t,span,emitted = Tcsh154.lower(Tcsh154.source)
    assert_equal "10",Tcsh154.source[span.first...span.last]
    assert_includes emitted,'10 <= $score'
    rows = Tcsh154.model(t)
    assert_equal 560,rows.length
    assert_includes rows,"*.txt 1 1 10|4"
    assert_includes rows,"*.txt 2 0 11|0"
    assert_includes rows,"two words.txt 2 0 8|2"
    assert_includes rows,".private.txt 1 0 10|0"
  end

  def test_rejection
    src = Tcsh154.source
    ["-1","01","100000","$x","2 + 1"].each do |bad|
      assert_raises(RuntimeError) { Tcsh154.lower(src.sub("10",bad)) }
    end
    Tcsh154::MUTANTS.each do |from,to|
      assert_equal 1, src.scan(from).length
      assert_raises(RuntimeError) { Tcsh154.lower(src.sub(from) { to }) }
    end
  end
end
