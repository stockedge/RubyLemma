# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_benchmark"
require_relative "../lib/ml50/canonical"

class ML50BenchmarkTest < Minitest::Test
  B = ML50::Benchmark

  def test_fixed_plan_and_holdout
    pins = {
      "Reference.lean" => "3c382aa40d421ac1d206a0f9ebffe1c7cbc91ef6e43cf432fce3b624ff8ddbbe",
      "plan.json" => "fbe7e10c25a66e217efb88e7d0de3103fbac159b6bca64b2da4bff9b9d07b57c",
      "holdout.json" => "e5e11bb97babce1dedcecab300b5a07ed976af0ee131db409bba67ecbdf64614"
    }
    pins.each { |file, digest| assert_equal digest, ML50::Canonical.file_sha256(File.join(B::ROOT, B::FIX, file)) }
    domains = B.domains
    assert_equal [4, 80, 401, 16], domains.values.map(&:size)
    assert_equal domains, B.domains
    %w[ordinary pbt model].each { |stage| assert_empty domains[stage] & domains["holdout"] }
    assert_equal ML50::DecisionRoundtrip::TARGETS, B::PLAN["languages"]
    assert_equal B::FIELDS, B::PLAN["fields"]
  end

  def test_state_graph_and_consistency
    assert_equal({ states: 16, edges: 32, violation: nil }, B.explore([1, 9, 1, 52], [1, 43]))
    assert_equal ["net"], B.explore([1, 9, 1, 43], [1, 43])[:violation]
    assert_raises(RuntimeError) { B.explore([1, 9, 1, nil], [1, 43]) }
  end

  def test_accounting_and_rejections
    ids = B::PLAN["mutants"].map(&:first)
    stages = B::STAGES.to_h { |name| [name, {}] }
    stages["ordinary"][ids[0]] = [1, 1]
    stages["pbt"][ids[0]] = [1, 1]
    stages["pbt"]["control_net"] = [1, 1]
    stages["proof"][ids[1]] = [2, 2]
    stages["holdout"][ids[1]] = [2, 2]
    summary = B.summarize(stages, ids)
    assert_equal 1, summary["ordinary"][:additional_over_discovery]
    assert_equal 0, summary["pbt"][:additional_over_discovery]
    assert_equal 1, summary["pbt"][:false_positives]
    assert_equal 12, summary["model"][:missed].size
    assert_equal 1, summary["holdout"][:additional_over_discovery]
    assert_raises(RuntimeError) { B.summarize(stages.except("proof"), ids) }
    assert_raises(RuntimeError) { B.summarize(stages, ids.drop(1)) }
    stages["model"]["fake"] = [2, 3]
    assert_raises(RuntimeError) { B.summarize(stages, ids) }
  end

  def test_stage_failure_is_unknown_and_other_stages_still_run
    replay = ML50::BenchmarkReplay.new
    def replay.stage(_target, _variants, name, _rows)
      raise "unavailable" if name == "pbt"
      {}
    end
    def replay.proof(*) = {}
    result = replay.measure("ruby", Dir.tmpdir)
    assert_equal "unknown", result[:status]
    assert_equal 16, result[:unknown]
    assert_includes result[:completed].keys, "holdout"
  end
end
