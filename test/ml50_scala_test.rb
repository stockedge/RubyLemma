require "minitest/autorun"
require_relative "../tools/ml50_scala"

class Scala158Test < Minitest::Test
  def test_observations
    rows = Scala158.model
    assert_equal 800, rows.size
    assert_equal "75a055387dd9dcee9f398d6eb91c88848533c24333a8014e6f2cc9fd7bb447a1",
                 Digest::SHA256.hexdigest(rows.join("\n")+"\n")
  end

  def test_subset
    src = Scala158.source
    generated = Scala158.emit
    Scala158.validate(src,generated)
    Scala158::MUTANTS.each do |from,to|
      assert_includes src,from
      assert_raises(RuntimeError) { Scala158.validate(src.sub(from,to),generated) }
    end
    assert_raises(RuntimeError) { Scala158.validate(src + "object Other\n",generated) }
  end
end
