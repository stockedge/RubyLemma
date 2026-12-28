require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_wal"

class GenWalSeriesTest < Minitest::Test
  def model
    { "db"=>{"a"=>8,"b"=>2}, "invariants"=>[[%w[a b],10]],
      "threads"=>[5,4,-2].map { |n| [["begin"],["db_add","a",-n],["db_add","b",n],["commit"]] },
      "guards"=>[["a",">=",5],["a",">=",4],nil], "bounds"=>{"a"=>[0,10]} }
  end

  def test_ranked_transition_oracle
    rng = Random.new(173)
    code = File.read(File.expand_path("../Rails/GenWal.lean",__dir__),encoding:"UTF-8")
    code << "\nopen GenWal\n"
    50.times do
      queue = (1..rng.rand(0..8)).to_a.shuffle(random:rng)
      pending = queue.dup
      seen = []
      steps = Array.new(rng.rand(1..18)) do
        rank = rng.rand(0..30)
        outcome = %w[drop lost ok].sample(random:rng)
        unless pending.empty? || outcome == "drop"
          index = rank % pending.size
          seen.unshift(pending.fetch(index))
          pending.delete_at(index) if outcome == "ok"
        end
        "(#{rank}, .#{outcome})"
      end
      code << "example : ([#{steps.join(',')}] : List RankedAttempt).foldl tickAt " \
              "(#{queue.inspect}, []) = (#{pending.inspect}, #{seen.inspect}) := by decide +kernel\n"
    end
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.verify(dir,"ranked.lean",code)
      assert_equal "proved",result["status"],result["diagnostic"]
    end
  end

  def test_ranked_delivery
    schedule = [[1,"lost"],[2,"ok"],[3,"drop"],[1,"ok"],[7,"ok"],[99,"lost"]]
    spec = model.merge("lost_ack"=>%w[a b c],"outbox"=>"delta","attempts"=>schedule)
    [[-1,"ok"],[2**63,"ok"],[1.0,"ok"],[1],[1,"ok",0],[1,"bad"],nil].each do |bad|
      assert_raises(ArgumentError) { RailsFormal::GenWal.new(spec.merge("attempts"=>[bad])) }
    end
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r["reason"] || r.dig("certificate","diagnostic")
      [r,r.fetch("reverse")].each do |order|
        trace = order.fetch("attempts")
        assert_equal [2,1,2,2,3,nil],trace.map { |e| e.fetch("selected_revision") }
        assert_equal [3,2,2,1,0,0],trace.map { |e| e.fetch("pending") }
        assert_equal [1,2,2,2,3,3],trace.map { |e| e.fetch("received") }
        assert_equal [0,2,2,2,3,3],trace.map { |e| e.fetch("revision") }
        assert_equal order["commits"][1],trace[1]["rows"]
        assert_equal order["final"],trace.last["rows"]
      end
      r["attempts"][2]["selected_revision"] = 3
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad.lean",run.lean(r))["status"]
    end
  end

  def weighted_model(deltas)
    {"db"=>{"a"=>4,"b"=>2},"invariants"=>[[{"a"=>2,"b"=>-1},6]],
     "threads"=>deltas.map { |x,y| [["begin"],["db_add","a",x],["db_add","b",y],["commit"]] }}
  end

  def test_weighted_prefixes_and_retries
    spec = weighted_model([[1,2],[-2,-4],[3,6]]).merge("guards"=>[nil,["a",">=",5],nil],
      "lost_ack"=>%w[first second third],"outbox"=>"delta","attempts"=>%w[lost ok ok ok])
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r["reason"] || r.dig("certificate","diagnostic")
      assert_equal [[5,4],[3,0],[6,6]],r["commits"]
      assert_equal ["proved"],r["any_order_invariants"]
      [r,r["reverse"]].each do |order|
        order["commits"].each { |a,b| assert_equal 6,2*a-b }
        assert_equal order["final"],order["attempts"].last["rows"]
      end
      proof = run.lean(r)
      assert_includes proof,"theorem everyPrefix0"
      assert_includes proof,"theorem invariantPrefix0"
      forged = proof.gsub("(1,-1)","(1,1)")
      refute_equal proof,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"changed_weight.lean",forged)["status"]
    end
  end

  def test_weighted_unexecuted_branch_is_not_a_universal_proof
    spec = weighted_model([[1,2],[-1,-2]])
    spec["db"]["c"] = 9
    spec["invariants"] << [["c"],9]
    spec["threads"].first.insert(-2,["db_if",["a","<",0],[["db_add","b",1]],[]])
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r["reason"] || r.dig("certificate","diagnostic")
      assert_equal ["unknown","proved"],r["any_order_invariants"]
      refute_includes run.lean(r),"theorem invariantPrefix0"
      assert_includes run.lean(r),"theorem invariantPrefix1"
    end
  end

  def test_weighted_middle_violation
    spec = weighted_model([[1,2],[1,3],[-1,-3]])
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "violated",r["status"],r["reason"] || r.dig("certificate","diagnostic")
      assert_equal [[1,0]],r["violations"]
      assert_equal [5,4],r["final"]
      refute_includes run.lean(r),"theorem everyPrefix0"
      assert_equal ["unknown"],r["any_order_invariants"]
    end
  end

  def test_weighted_two_commits_with_wide_products
    spec = weighted_model([[1,2],[-1,-2]])
    n = 2**62
    spec["db"] = {"a"=>n,"b"=>n}
    spec["invariants"] = [[{"a"=>n,"b"=>-n},0]]
    spec["threads"].each { |ops| ops[2][2] = ops[1][2] }
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenWal.new(spec).run(dir)
      assert_equal "reproduced",r["status"],r["reason"] || r.dig("certificate","diagnostic")
      assert_equal [n+1,n+1],r["fresh"]
      assert_equal ["proved"],r["any_order_invariants"]
      assert_equal [n,n],r["final"]
    end
  end

  def test_rejects_invalid_weights
    [{},{"a"=>0},{"a"=>1.5},{"a"=>2**63},{"bad"=>1},{"a"=>true},{"a"=>2,"b"=>1}].each do |weights|
      spec = weighted_model([[1,2],[-1,-2]])
      spec["invariants"] = [[weights,6]]
      assert_raises(ArgumentError) { RailsFormal::GenWal.new(spec) }
    end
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
