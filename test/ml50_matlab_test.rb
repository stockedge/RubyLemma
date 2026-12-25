# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_matlab"

class ML50MatlabTest < Minitest::Test
  def test_column_major_products_and_nan
    result = Dir.mktmpdir { |dir| MatlabAggregate.verify(dir, model_only: true) }
    assert_equal "blocked", result[:native_status]
    refute result.key?(:source)
    refute result[:release_eligible]
    assert_equal 9, result[:axioms].size
    cases = result[:inputs].zip(result[:lean]).to_h
    assert_equal 896, cases.size
    values = [1, 2, 3, 4] * 2
    assert_equal "10 4 54 30", cases.fetch([2, *values])
    assert_equal "15 9 54 30", cases.fetch([3, *values])
    assert_equal "22 16 54 30", cases.fetch([4, *values])
    [-1, 0, 5].each { |k| assert_equal "bounds", cases.fetch([k, *values]) }
    values[0] = "NaN"
    assert_equal "NaN NaN NaN NaN", cases.fetch([1, *values])
    assert_equal "10 4 NaN NaN", cases.fetch([2, *values])
    assert_equal "NaN 9 NaN NaN", cases.fetch([3, *values])
    assert_equal "2000000 1000000 8000000 4000000", cases.fetch([1, *([1000] * 8)])
  end

  def test_unique_source_mutations
    src = File.read(MatlabAggregate::FIXTURE)
    variants = MatlabAggregate::CHANGES.map { |from, to| src.sub(from, to) }
    refute_includes variants, src
    assert_equal 8, variants.uniq.size
  end

  def test_octave_is_not_a_matlab_oracle
    _, err, status = Open3.capture3({ "ML50_MATLAB_EXE" => "octave" }, RbConfig.ruby, "tools/ml50_matlab.rb")
    refute status.success?
    assert_includes err, "licensed MATLAB R2025b required"
  end
end
