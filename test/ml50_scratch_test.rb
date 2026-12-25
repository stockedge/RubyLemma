# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/profile_evidence"

class ML50ScratchTest < Minitest::Test
  def setup
    @report = JSON.parse(File.read(File.expand_path("../audit/ml50-scratch-121.json", __dir__)))
  end

  def test_all_typed_inputs_and_tick_boundary
    ML50::ProfileEvidence.validate_domain!(@report, 121)
    cases = @report.fetch("inputs").zip(@report.fetch("expected")).to_h
    assert_equal "11,0,0,2|11,1,1,0|11,1,1,0|11,1,1,0", cases.fetch(["007", "01"])
    assert_equal "10,0,0,2|10,-1,1,0|10,-1,1,0|10,-1,1,0", cases.fetch([2, "last"])
    assert_equal cases.fetch([1, "2"]), cases.fetch([true, "2.9"])
    assert_equal cases.fetch([16, "0"]), cases.fetch(["0x10", "4"])
    assert_equal cases.fetch([false, "1"]), cases.fetch(["junk", "1"])
    witness = @report.fetch("mutants").find { |m| m["change"].last == "event_broadcast" }
    assert_equal witness["expected"].split("|").last, witness["actual"].split("|").last
    refute_equal witness["expected"].split("|").first, witness["actual"].split("|").first
  end

  def test_bad_wait_is_rejected_even_with_matching_final_state
    [@report["expected"], *@report["observations"].values].each do |lane|
      lane[0] = lane[0].sub(",0,0,2|", ",0,1,1|")
    end
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@report, 121) }
  end

  def test_random_index_is_outside_the_contract
    @report["guard"]["idx"] << "random"
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@report, 121) }
  end

  def test_reject_mismatched_vm_inputs_and_tick_replays
    [
      ->(r) { r["mutants"][2]["actual"] = "bad" },
      ->(r) { r["mutants"][2]["input"] = r["inputs"].last },
      ->(r) { r["mutants"].reverse! },
      ->(r) { r["invalid"].reverse! },
      ->(r) { r["log"][1]["stdout"] = r["log"][2]["stdout"] },
      ->(r) { r["log"][2]["input"] = r["log"][1]["input"] },
      ->(r) { r["log"][1]["argv"].delete("--headless") },
      ->(r) { r["log"][2]["exit"] = 1 },
      ->(r) { r["ir"]["nodes"].pop }
    ].each do |edit|
      candidate = JSON.parse(JSON.generate(@report))
      edit.call(candidate)
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(candidate, 121) }
    end
  end

  def test_all_block_spans
    source = File.read(File.expand_path("fixtures/ml50/scratch121/project.json", __dir__)).gsub("\r\n", "\n")
    blocks = JSON.parse(source).fetch("targets").first.fetch("blocks")
    nodes = @report.fetch("ir").fetch("nodes")
    assert_equal blocks.keys.sort, nodes.map { |n| n["id"] }.sort
    nodes.each do |node|
      a, b = node.fetch("span")
      assert_equal({ node["id"] => blocks.fetch(node["id"]) }, JSON.parse("{#{source[a...b]}}"))
    end
  end
end
