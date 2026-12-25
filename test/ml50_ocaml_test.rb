# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_ocaml"

class ML50OCamlTest < Minitest::Test
  def test_exception_order
    r = Dir.mktmpdir { |tmp| OCamlApproval.verify(tmp, model_only: true) }
    assert_equal "unverified", r[:native_status]
    refute r[:release_eligible]
    refute r.key?(:observations)
    assert_equal 8, r[:axioms].size
    cases = r[:inputs].zip(r[:lean]).to_h
    assert_equal 513, cases.size
    assert_equal "3 0 15", cases.fetch("A")
    assert_equal "7 0 125", cases.fetch("M -1")
    assert_equal "7 0 125", cases.fetch("D -4611686018427387904")
    assert_equal "0 500 123", cases.fetch("M 495")
    assert_equal "9 0 1235", cases.fetch("M 496")
    assert_equal "9 0 1235", cases.fetch("M 4611686018427387903")
    assert_equal "0 -4611686018427387900 124", cases.fetch("D 4611686018427387903")
  end

  def test_mutations_are_distinct
    src = File.read(OCamlApproval::FIXTURE)
    edits = OCamlApproval::CHANGES.map { |a, b| src.sub(a, b) }
    refute_includes edits, src
    assert_equal 8, edits.uniq.size
  end
end
