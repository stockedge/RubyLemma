# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/compare_bidirectional_mutations"

class BidirectionalMutationsTest < Minitest::Test
  M = BidirectionalMutations

  def test_reproduce_the_recorded_detections
    path = File.join(M::ROOT, "external_evaluations/bidirectional_demo/mutations.json")
    recorded = JSON.parse(File.read(path, encoding: "utf-8"))
    actual = M.report
    assert_equal recorded.fetch("cores"), actual.fetch("cores")
    actual.fetch("cores").each do |core|
      assert core.fetch("same_detecting_vectors")
      core.fetch("paths").each_value do |row|
        assert_equal 2, row.fetch("total")
        assert_equal 2, row.fetch("detected")
      end
    end
  end

  def test_incomplete_runs_cannot_count_as_detections
    vectors = [{ "id" => "a", "expected" => false }]
    row = { "id" => "a", "value" => true }
    run = { "status" => "ok", "exit_status" => 0, "results" => [row] }
    assert_equal ["a"], M.mismatches(vectors, run)
    [[], [row, row], [row.merge("error" => "ArgumentError")], [row.merge("id" => "b")]].each do |rows|
      assert_raises(RuntimeError) { M.mismatches(vectors, run.merge("results" => rows)) }
    end
    assert_raises(RuntimeError) { M.mismatches(vectors, run.merge("exit_status" => 1)) }
  end
end
