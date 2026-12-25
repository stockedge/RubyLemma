# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_objc"

class ML50ObjCTest < Minitest::Test
  def test_receiver_lifetime_and_width
    report = Dir.mktmpdir { |dir| ObjCValue.verify(dir, model_only: true) }
    assert_equal "unverified", report[:native_status]
    refute report[:release_eligible]
    refute report.key?(:observations)
    rows = report[:inputs].zip(report[:lean]).to_h
    assert_equal 768, rows.size
    assert_equal "0 0 0 0 1", rows.fetch([0, ObjCValue::MAX])
    assert_equal "0 1 1 1 1", rows.fetch([1, 0])
    assert_equal "0 1 1 1 1", rows.fetch([2, -1])
    assert_equal "2147483648 1 1 1 1", rows.fetch([2, 2147483647])
    assert_equal "9223372036854775807 1 1 1 1", rows.fetch([2, ObjCValue::MAX])
    assert_equal "-9223372036854775807 1 1 1 1", rows.fetch([2, ObjCValue::MIN])
    assert_equal 9, report[:axioms].size
    assert_includes report[:reverse], "if (x == NSIntegerMax) return x;"
  end

  def test_distinct_native_mutation_inputs
    source = File.read(ObjCValue::FIXTURE)
    edits = ObjCValue::CHANGES.map { |from, to| source.sub(from, to) }
    refute_includes edits, source
    assert_equal 8, edits.uniq.size
  end
end
