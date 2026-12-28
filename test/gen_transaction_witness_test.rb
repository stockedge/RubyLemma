require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenTransactionWitnessTest < Minitest::Test
  def test_shared_guard_rollback
    first = [["join",1],["begin"],["db_add","a",5],["commit"],["begin"],["db_add","a",-7],
             ["savepoint"],["db_add","b",7],["branch_memory","flag","==",1,1],["raise","TypeError"],["release"],["commit"]]
    second = [["begin"],["db_add","b",3],["commit"],["add","flag",1]]
    spec = {"threads"=>[first,second],"db"=>{"a"=>10,"b"=>0},"memory"=>{"flag"=>0}}
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenAudit.schedule(spec,dir,5000)
      assert_equal "worker_exception",r["reason"]
      assert_nil r["state"][:tx]
      assert_equal ["TypeError",nil],r["state"][:failures]
      assert_equal "reproduced",r.dig("sqlite_replay","status")
      assert_equal({"a"=>15,"b"=>3},r.dig("sqlite_replay","db"))
      assert_equal "proved",r.dig("transaction_certificate","status"),r.dig("transaction_certificate","diagnostic")

      graph = RailsFormal::GenSchedule.new(spec)
      bad = graph.trace_lean(r,transactions:true)
      refute_nil bad
      mutated = bad.gsub(".branchMemory 0 0 (1)",".branchMemory 0 0 (0)")
      refute_equal bad,mutated
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"dirty.lean",mutated)["status"]

      final_spec = Marshal.load(Marshal.dump(spec))
      final_spec["memory"]["flag"] = 1
      final_spec["final"] = {"db"=>{"a"=>8,"b"=>10}}
      explored = RailsFormal::GenAudit.schedule(final_spec, dir, 5000)
      assert_equal "checked",explored["status"]
      assert_equal "proved", explored.dig("certificate", "status")
    end
  end

  def test_other_writer_survives_until_join_propagates
    writer = [["begin"],["db_add","a",4],["savepoint"],["db_add","b",-4],["join",1],["release"],["commit"]]
    other = [["raise","RangeError"]]
    spec = {"threads"=>[writer,other],"db"=>{"a"=>2,"b"=>9}}
    model = RailsFormal::GenSchedule.new(spec)
    trace = writer.first(4).map { |op| [0,op] } + [[1,other.first],[0,writer[4]]]
    state = model.initial_state
    trace.each_with_index do |(i,cmd),index|
      state,event = model.successors(state,i).fetch(0)
      assert_equal [i,cmd],event
      if index == 4
        assert_equal 0,state[:tx][0]
        assert_equal({"a"=>6,"b"=>5},state[:tx][1])
        assert_equal 1,state[:tx][3].size
      end
    end
    assert_nil state[:tx]
    assert_equal spec["db"],state["db"]
    assert_equal %w[RangeError RangeError],state[:failures]
    row = {"reason"=>"worker_exception","trace"=>trace,"state"=>state}
    assert_equal "reproduced",model.sqlite_replay(row)["status"]
    Dir.mktmpdir do |dir|
      proof = model.trace_lean(row,transactions:true)
      check = RailsFormal::GenAudit.verify(dir,"joined.lean",proof)
      assert_equal "proved",check["status"],check["diagnostic"]
      bad = proof.sub("saves := if s.owner == some i then [] else s.saves","saves := s.saves")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"leaked.lean",bad)["status"]
    end
  end

  def test_worker_failure_rolls_back_nested_changes
    first = [["begin"],["db_add","a",5],["commit"],["begin"],["db_add","a",-7],
             ["savepoint"],["db_add","b",7],["raise","TypeError"]]
    second = [["begin"],["db_add","b",3],["commit"]]
    spec = {"threads"=>[first,second],"db"=>{"a"=>10,"b"=>0}}
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenAudit.schedule(spec,dir,5000)
      assert_equal "worker_exception",r["reason"]
      assert_nil r["state"][:tx]
      assert_equal ["TypeError",nil],r["state"][:failures]
      assert_equal "reproduced",r.dig("sqlite_replay","status")
      assert_equal({"a"=>15,"b"=>3},r.dig("sqlite_replay","db"))
      assert_equal "proved",r.dig("transaction_certificate","status"),r.dig("transaction_certificate","diagnostic")
      graph = RailsFormal::GenSchedule.new(spec)
      r["state"]["db"]["a"] = 8
      assert_equal "unknown",graph.sqlite_replay(r)["status"]
      bad = graph.trace_lean(r,transactions:true)
      refute_nil bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"dirty.lean",bad)["status"]
    end
  end

  def test_writer_cycle
    [["begin"],["db_add","b",4]].each do |wait|
      left = [["begin"],["db_add","a",-3],["savepoint"],["db_add","b",8],
              ["rollback_to"],["lock","gate"],["unlock","gate"],["commit"]]
      right = [["lock","gate"],wait]
      right << ["commit"] if wait.first == "begin"
      right << ["unlock","gate"]
      spec = {"threads"=>[left,right],"db"=>{"a"=>10,"b"=>0}}
      Dir.mktmpdir do |dir|
        r = RailsFormal::GenAudit.schedule(spec,dir,5000)
        assert_equal "deadlock",r["reason"]
        assert_equal "proved",r.dig("transaction_certificate","status"),r.inspect
        assert_equal "reproduced",r.dig("sqlite_replay","status")
        assert_equal [10,0],r["sqlite_replay"]["db"].values_at("a","b")
        assert_equal [7,0],r["sqlite_replay"]["pending"].values_at("a","b")
        r["state"][:tx][1]["a"] = 99
        graph = RailsFormal::GenSchedule.new(spec)
        assert_equal "unknown",graph.sqlite_replay(r)["status"]
        proof = graph.trace_lean(r,transactions:true)
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong.lean",proof)["status"]
      end
    end
  end

  def test_committed_violation_after_rollback_and_release
    ops = [["begin"],["db_add","a",2],["rollback"],["begin"],["savepoint"],
           ["db_add","b",3],["release"],["db_add","a",-2],["commit"]]
    spec = {"threads"=>[ops],"db"=>{"a"=>10,"b"=>0},"invariants"=>[[%w[a b],10]]}
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenAudit.schedule(spec,dir,5000)
      assert_equal "committed_invariant",r["reason"]
      assert_equal "proved",r.dig("transaction_certificate","status"),r.inspect
      assert_equal "reproduced",r.dig("sqlite_replay","status")
      assert_equal [8,3],r["sqlite_replay"]["db"].values_at("a","b")
    end
  end
end
