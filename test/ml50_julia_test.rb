# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_julia"

class ML50JuliaTest < Minitest::Test
  def test_dispatch_wrapping_and_missing
    r = Dir.mktmpdir { |dir| JuliaAmounts.verify(dir, model_only: true) }
    assert_equal "unverified", r[:native_status]
    refute r[:release_eligible]
    refute r.key?(:source)
    cases = r[:inputs].zip(r[:lean]).to_h
    assert_equal 560, cases.size
    assert_equal 160, r[:lean].count("BoundsError")
    lo = JuliaAmounts::MIN
    hi = JuliaAmounts::MAX
    assert_equal "#{hi},#{hi - 1},M,-1|#{hi}", cases.fetch([32, 1, 1, lo, hi, "M", 0])
    assert_equal "#{lo + 1},#{lo},M,1|#{lo}", cases.fetch([64, 1, 2, lo, hi, "M", 0])
    assert_equal "M|M", cases.fetch([64, 1, 1, "M"])
    assert_equal "BoundsError", cases.fetch([64, 1, 0, "M"])
    assert_equal "BoundsError", cases.fetch([32, 1, 1])
    assert_includes r[:reverse], "broadcast(adjust, values, delta)"
  end

  def test_mutants_are_distinct
    src = File.read(JuliaAmounts::FIXTURE)
    variants = JuliaAmounts::CHANGES.map { |from, to| src.sub(from, to) }
    refute_includes variants, src
    assert_equal 8, variants.uniq.size
  end
end
