# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_vb6"

class ML50VB6Test < Minitest::Test
  def test_boundary_observations
    result = VB6Approval.verify(model_only: true)
    assert_equal "unverified", result[:native_status]
    refute result[:release_eligible]
    refute result.key?(:source)
    assert_equal 7, result[:axioms].size
    rows = result[:inputs].zip(result[:lean]).to_h
    assert_equal 600, rows.size
    assert_equal "94 1 1", rows.fetch(["N", 1, 0])
    assert_equal "0 25 1", rows.fetch(["E", 1, 0])
    assert_equal "13 1 1", rows.fetch(["X", 1, 0])
    assert_equal "6 1 2147483647", rows.fetch(["N", 1, 2147483647])
    assert_equal "5 1 1", rows.fetch([-32768, 1, 0])
    assert_equal "6 1 1", rows.fetch([-32769, 1, 0])
    assert_equal "0 32767 1", rows.fetch([32742, 1, 0])
    assert_equal "6 1 1", rows.fetch([32743, 1, 0])
    assert_equal "6 1 1", rows.fetch([32768, 1, 0])
  end

  def test_unreviewed_edits_rejected
    source = VB6Approval.read(VB6Approval::FIXTURE)
    VB6Approval::CHANGES.each do |from, to|
      assert_raises(RuntimeError) { VB6Approval.lower(source.sub(from, to)) }
    end
  end

  def test_missing_compiler_never_counts_as_a_native_pass
    _, errors, status = Open3.capture3({ "ML50_VB6_EXE" => nil }, RbConfig.ruby,
                                        File.join(VB6Approval::ROOT, "tools/ml50_vb6.rb"))
    refute status.success?
    assert_includes errors, "licensed VB6 compiler required"
  end
end
