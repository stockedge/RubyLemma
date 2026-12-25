# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/profile_evidence"

class ML50RTest < Minitest::Test
  def setup
    @data = JSON.parse(File.read(File.expand_path("../audit/ml50-r-118.json", __dir__)))
  end

  def test_recompute_aggregation_and_warnings
    ML50::ProfileEvidence.validate_domain!(@data, 118)
    @data.fetch("inputs").zip(@data.fetch("expected")).each do |(x, y, k, z), actual|
      short, long = [x, y].sort_by(&:size)
      fractional = !short.empty? && !long.size.remainder(short.size).zero?
      overflow = false
      values = unless short.empty?
                 long.zip(short.cycle).map do |a, b|
                   next unless a && b
                   next a + b if (a + b).abs <= 2_147_483_647

                   overflow = true
                   nil
                 end
               end
      values ||= []
      row = [values.compact.sum, values.count(nil), values[k - 1] || "_",
             z.count(nil) + z.count("NaN"), z.count("NaN"), fractional ? 1 : 0, overflow ? 1 : 0]
      assert_equal row.join(" "), actual
    end
  end

  def test_invalid_guards_are_detected
    @data["invalid"][0] = "unexpected error"
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 118) }
  end

  def test_lost_warning_is_detected
    @data["observations"]["reverse"][1] = "0 3 _ 2 1 0 1"
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 118) }
  end

  def test_mutation_witness_and_logs_are_bound_to_the_full_domain
    [
      ->(r) { r["mutants"][0]["actual"] = "bad" },
      ->(r) { r["mutants"][1]["input"] = [] },
      ->(r) { r["mutants"].reverse! },
      ->(r) { r["seed"] = 119 },
      ->(r) { r["inputs"].reverse! },
      ->(r) { r["log"][2]["argv"].delete("--vanilla") },
      ->(r) { r["log"][4]["stdout"] = "0" * 64 },
      ->(r) { r["log"][5]["exit"] = 0 },
      ->(r) { r["log"][6]["stdout"] = r["log"][2]["stdout"] },
      ->(r) { r["log"][7]["stdout"] = r["log"][6]["stdout"] },
      lambda do |r|
        r["expected"][1] = "0 3 _ 2 1 0 1"
        r["observations"].each_value { |lane| lane[1] = r["expected"][1] }
      end
    ].each do |tamper|
      report = JSON.parse(JSON.generate(@data))
      tamper.call(report)
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(report, 118) }
    end
  end
end
