require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenTransactionWitnessTest < Minitest::Test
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
