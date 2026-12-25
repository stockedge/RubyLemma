require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenTraceWitnessTest < Minitest::Test
  def test_claimed_wait_must_be_next_instruction
    tasks = %w[a b].map { |k| [["lock",k],["unlock",k]] }
    graph = RailsFormal::GenSchedule.new({"threads"=>tasks})
    forged = {"reason"=>"deadlock","trace"=>[[0,tasks[0][0]],[1,tasks[1][0]]],
      "state"=>{"memory"=>{}},"wait_cycle"=>[
        {"waiter"=>0,"owner"=>1,"kind"=>"mutex","key"=>"b"},
        {"waiter"=>1,"owner"=>0,"kind"=>"mutex","key"=>"a"}]}
    assert_equal "unknown",graph.replay(forged)["status"]
  end

  def test_reachable_cycle_and_stale_write
    tasks = %w[a b].zip(%w[b a]).map { |x,y| [["lock",x],["lock",y],["unlock",y],["unlock",x]] }
    op = [["read","x"],["inc",-3],["write","x"]]
    [tasks,[op,op]].each_with_index do |threads,i|
      spec = {"threads"=>threads,"memory"=>{"x"=>4}}
      Dir.mktmpdir do |dir|
        r = RailsFormal::GenAudit.schedule(spec,dir,5000)
        assert_equal %w[deadlock stale_write][i],r["reason"]
        assert_equal "reproduced",r.dig("replay","status")
        assert_equal "proved",r.dig("trace_certificate","status"),r.inspect
        graph = RailsFormal::GenSchedule.new(spec)
        bad = Marshal.load(Marshal.dump(r))
        if i.zero?
          bad["wait_cycle"].pop
        else
          bad["trace"].insert(0,[0,["add","x",0]])
        end
        assert_equal "unknown",graph.replay(bad)["status"]
        proof = graph.trace_lean(bad)
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad.lean",proof)["status"]
      end
    end
  end
  def test_released_lock_and_equal_value_write_still_change_version
    first = [["lock","gate"],["read","x"],["unlock","gate"],["write","x"]]
    other = [["lock","gate"],["add","x",0],["unlock","gate"]]
    spec = {"threads"=>[first,other],"memory"=>{"x"=>-2,"y"=>0}}
    graph = RailsFormal::GenSchedule.new(spec)
    result = graph.explore
    assert_equal "stale_write",result["reason"]
    assert_equal "reproduced",graph.replay(result)["status"]
    Dir.mktmpdir do |dir|
      verify = -> { RailsFormal::GenAudit.verify(dir,"trace.lean",graph.trace_lean(result))["status"] }
      assert_equal "proved",verify.call
      result["state"][:stale] = "y"
      assert_equal "unknown",verify.call
      assert_equal "unknown",graph.replay(result)["status"]
    end
  end

  def test_transaction_is_not_a_mutex_witness
    spec = {"threads"=>[[["begin"],["lock","x"],["unlock","x"],["commit"]],
                         [["lock","x"],["begin"],["commit"],["unlock","x"]]]}
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.schedule(spec,dir,5000)
      assert_equal "deadlock",result["reason"]
      assert_equal "unknown",result.dig("trace_certificate","status")
      assert_equal "unknown",result.dig("replay","status")
    end
  end
end
