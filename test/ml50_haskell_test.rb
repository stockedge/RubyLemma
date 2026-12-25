require "minitest/autorun"
require_relative "../tools/ml50_haskell"

class Haskell157Test < Minitest::Test
  def test_observations
    rows = Haskell157.model
    assert_equal 1152, rows.size
    assert_equal({"bottom"=>173,"deny"=>217,"allow"=>186}, rows.take(576).tally)
    assert_equal({"bottom"=>128,"deny"=>112,"allow"=>336}, rows.drop(576).tally)
    assert_equal "add1c6a1b8d7a8099decf713db7fd6b4108c550a0c320366c591c554e0553175",
                 Digest::SHA256.hexdigest(rows.join("\n"))
  end

  def test_subset
    src = Haskell157.source
    generated = Haskell157.emit
    Haskell157.validate(src, generated)
    Haskell157::MUTANTS.each do |from,to|
      assert_includes src,from
      assert_raises(RuntimeError) { Haskell157.validate(src.sub(from) { to },generated) }
    end
    assert_raises(RuntimeError) { Haskell157.validate(src + "bad = undefined\n",generated) }
  end
end
