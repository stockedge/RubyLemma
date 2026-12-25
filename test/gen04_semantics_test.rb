require "minitest/autorun"
require "open3"
require_relative "gen03_fee"
require_relative "../lib/rails_formal/gen04"

class Gen04SemanticsTest < Minitest::Test
  def test_independent_denotation_rejects_changed_operator
    group, candidate = Gen03Fee.inputs
    code = RailsFormal::Gen04.compile(group, candidate).fetch("lean_source")
    audit = "#print axioms candidate_semantics\n"
    good, status = Open3.capture2e("lean", "--stdin", stdin_data: code + audit)
    assert status.success?, good
    refute_includes good, "sorryAx"
    bad = code.sub("Int.fdiv x", "Int.add x")
    refute_equal code, bad
    _, status = Open3.capture2e("lean", "--stdin", stdin_data: bad + audit)
    refute status.success?
  end
end
