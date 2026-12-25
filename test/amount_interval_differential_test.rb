# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/spec_candidate_generator"

class AmountIntervalDifferentialTest < Minitest::Test
  def test_amount_candidates_match_lean_on_boundaries_and_step_multiples
    root = File.expand_path("..", __dir__)
    build, status = Open3.capture2e("lake", "build", "Rails.TestSubsumption", chdir: root)
    assert status.success?, build
    Dir.mktmpdir do |dir|
      path = File.join(dir, "AmountOracle.lean")
      File.write(path, <<~LEAN)
        import Rails.TestSubsumption
        open Rails.TestSubsumption
        def main : IO Unit := do
          for step in [1, 2, 7, 1000, 50000] do
            for x in [-11, -10, -7, -1, 0, 1, 7, 10, 1000, 50000, 100000, 100001] do
              IO.println s!"{step} {x} {amountInterval (-10) 100000 step x}"
      LEAN
      output, err, status = Open3.capture3("lake", "env", "lean", "--run", path, chdir: root)
      assert status.success?, err
      rows = output.lines.map(&:split)
      assert_equal 60, rows.map { |step, x, _| [step, x] }.uniq.size
      rows.each do |step, x, expected|
        expr = "-10 <= amount_yen && amount_yen <= 100000"
        expr += " && (amount_yen % #{step} == 0)" unless step == "1"
        candidate = RailsFormal::SpecCandidateGenerator.amount_candidate(
          "precondition" => "amount_yen.is_a?(Integer)", "postcondition_expr" => expr,
          "candidate_id" => step, "evidence_ids" => []
        )
        assert_equal expected, candidate.fetch("eval").call(x.to_i).to_s, "step=#{step}, amount=#{x}"
      end
    end
  end
end
