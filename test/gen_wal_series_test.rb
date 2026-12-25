require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_wal"

class GenWalSeriesTest < Minitest::Test
  def model
    { "db"=>{"a"=>8,"b"=>2}, "invariants"=>[[%w[a b],10]],
      "threads"=>[5,4,-2].map { |n| [["begin"],["db_add","a",-n],["db_add","b",n],["commit"]] },
      "guards"=>[["a",">=",5],["a",">=",4],nil], "bounds"=>{"a"=>[0,10]} }
  end

  def test_retry_and_delivery
    spec = model.merge("lost_ack"=>%w[a b c],"outbox"=>"delta","attempts"=>%w[lost ok drop ok ok])
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r["reason"] || r.dig("certificate","diagnostic")
      assert_equal [[3,7],[3,7],[5,5]],r["commits"]
      assert_equal [[10,0],[6,4],[1,9]],r.dig("reverse","commits")
      assert_equal [true,true,false,true,true],r["decisions"]
      [r,r["reverse"]].each do |order|
        assert_equal [517,517],order["codes"]
        assert_equal [0,0,3],order["reordered"].map { |m| m["revision"] }
        assert_equal [3,2,2,1,0],order["attempts"].map { |m| m["pending"] }
        assert_equal order["final"],order["attempts"].last["rows"]
        assert_equal order["final"],order["receipts"].last["rows"]
        assert_equal order["fresh"],order["receipts"].last.dig("reply","rows")
      end
      r["commits"][1] = [4,6]
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad.lean",run.lean(r))["status"]
    end
  end

  def test_snapshot_crash_and_reordered_delivery
    spec = model.merge("lost_ack"=>%w[p q r],"outbox"=>true,"crash_after"=>[nil,nil,1])
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenWal.new(spec).run(dir)
      assert_equal "reproduced",r["status"],r["reason"] || r.dig("certificate","diagnostic")
      [r,r["reverse"]].each do |order|
        crash = order.fetch("crashes").fetch(0)
        assert_equal crash["before"],crash["recovered"]
        refute_equal crash["before"],crash["pending"]
        assert_equal [order["final"]]*3,order["reordered"].map { |event| event["rows"] }
        assert_equal [2,1,0],order["reordered"].map { |event| event["pending_after_retry"] }
      end
    end
  end

  def test_incomplete_metadata
    {"guards"=>[nil,nil],"crash_after"=>[1,1],"lost_ack"=>%w[a b]}.each do |k,v|
      assert_raises(ArgumentError) { RailsFormal::GenWal.new(model.merge(k=>v)) }
    end
    assert_raises(ArgumentError) { RailsFormal::GenWal.new(model.merge("lost_ack"=>%w[a b a])) }
  end

  def test_middle_only_violation
    spec = model.except("guards")
    spec["threads"] << [["begin"],["db_add","a",1],["db_add","b",-1],["commit"]]
    spec["threads"][1][2][2] += 1
    spec["threads"][2][2][2] -= 1
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenWal.new(spec).run(dir)
      assert_equal "violated",r["status"],r.inspect
      assert_equal [[1,0]],r["violations"]
      assert_includes r["bound_violations"],[0,1,"a",-1]
      assert_equal [2,8],r["final"]
    end
  end
end
