require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenWaitCycleTest < Minitest::Test
  def test_partial_deadlock
    tasks = %w[a b c].zip(%w[b c a]).map do |x,y|
      [["lock",x],["lock",y],["unlock",y],["unlock",x]]
    end
    spec = {"threads"=>tasks + [[["add","count",1]]*10],"memory"=>{"count"=>0}}
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenAudit.schedule(spec,dir,5000)
      assert_equal "deadlock",r["reason"]
      assert_equal 3,r["trace"].size
      assert_equal [[0,1],[1,2],[2,0]],r["wait_cycle"].map { |e| e.values_at("waiter","owner") }
      assert_equal "reproduced",r.dig("replay","status")
      assert_equal "proved",r.dig("cycle_certificate","status")
      assert_equal "refuted",r["status"]
      graph = RailsFormal::GenSchedule.new(spec)
      r["wait_cycle"].last["owner"] = 3
      assert_equal "unknown",graph.replay(r)["status"]
      broken = graph.cycle_lean(r["wait_cycle"])
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"broken.lean",broken)["status"]
    end
  end

  def test_contention_and_recursive_lock
    guard = [["lock","x"],["unlock","x"]]
    graph = RailsFormal::GenSchedule.new({"threads"=>[guard,guard]})
    assert_equal "checked",graph.explore["status"]
    recursive = RailsFormal::GenSchedule.new({"threads"=>[[["lock","x"],["lock","x"]]]})
    assert_equal "unknown",recursive.replay(recursive.explore)["status"]
  end

  def test_transaction_and_mutex
    spec = {"threads"=>[[["begin"],["lock","x"],["unlock","x"],["commit"]],
                         [["lock","x"],["begin"],["commit"],["unlock","x"]]]}
    r = RailsFormal::GenSchedule.new(spec).explore
    assert_equal %w[mutex transaction],r.fetch("wait_cycle").map { |e| e["kind"] }
  end

  def test_stale_write_replay
    op = [["read","x"],["inc",3],["write","x"]]
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenAudit.schedule({"threads"=>[op,op],"memory"=>{"x"=>4}},dir,5000)
      assert_equal "stale_write",r["reason"]
      assert_equal "reproduced",r.dig("replay","status")
      assert_equal 7,r.dig("replay","memory","x")
    end
  end
end
