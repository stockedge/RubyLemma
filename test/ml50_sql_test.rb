# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/profile_evidence"

class ML50SqlTest < Minitest::Test
  def setup
    @report = JSON.parse(File.read(File.expand_path("../audit/ml50-sql-117.json", __dir__)))
  end

  def test_recompute_each_group_from_the_input_bags
    ML50::ProfileEvidence.validate_domain!(@report, 117)
    @report.fetch("inputs").zip(@report.fetch("expected")).each do |rows, actual|
      pairs = rows.take(2).product(rows.drop(2))
      matches = pairs.filter_map do |(role, active), permission|
        permission if active && role && role == permission[0] && permission[1]
      end
      groups = matches.group_by { |p| p[2] }.sort_by { |key, ps| [-ps.size, key.bytes] }
      results = groups.map do |key, ps|
        weights = ps.map(&:last).compact
        [key, ps.size, weights.size, weights.empty? ? "_" : weights.sum].join(":")
      end
      assert_equal results.empty? ? "-" : results.join("|"), actual
    end
  end

  def test_reject_corrupt_evidence
    [
      ->(d) { d["db"]["errors"][0] = "ERROR:  42601: syntax error" },
      ->(d) { d["replay"]["version"] = "postgres (PostgreSQL) 18.70" },
      ->(d) { d["inputs"][1] = d["inputs"][0] },
      ->(d) { d["inputs"].reverse! },
      ->(d) { d["rejected"].pop },
      ->(d) { d["invalid"][0][0][0] = 1 },
      ->(d) { d["db"]["input_sha256"] = d["replay"]["input_sha256"] },
      ->(d) { d["log"][1]["stdout"] = "0" * 64 },
      ->(d) { d["log"][2]["stdout"] = "0" * 64 },
      ->(d) { d["mutants"][0]["actual"] = "bad" },
      ->(d) { d["mutants"].reverse! },
      lambda do |d|
        d["expected"][0] = "-"
        d["observations"].each_value { |lane| lane[0] = "-" }
      end,
      ->(d) { d["mutants"][0]["actual"] = d["mutants"][0]["expected"] },
      ->(d) { d["observations"]["reverse"][0] = "-" }
    ].each do |edit|
      copy = JSON.parse(JSON.generate(@report))
      edit.call(copy)
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(copy, 117) }
    end
  end
end
