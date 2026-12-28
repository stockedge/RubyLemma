require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_wal"

class GenWalBoundsTest < Minitest::Test
  def transfer(d)
    [["db_add","a",d],["db_add","b",-d]]
  end

  def spec(deltas)
    {"db"=>{"a"=>5,"b"=>5},"invariants"=>[[%w[a b],10]],"bounds"=>{"a"=>[0,10]},
     "threads"=>deltas.map { |d| [["begin"],*transfer(d),["commit"]] }}
  end

  def inventory(releases)
    deltas = [1,2]+Array.new(releases,-2)
    {"db"=>{"stock"=>20,"boxes"=>4,"loose"=>8},
     "invariants"=>[[{"stock"=>1,"boxes"=>-3,"loose"=>-1},0]],
     "threads"=>deltas.map { |d| [["begin"],["db_add","boxes",d],["db_add","loose",-3*d],["commit"]] },
     "guards"=>deltas.map { |d| d > 0 ? ["loose",">=",3*d] : ["boxes",">=",-d] },
     "bounds"=>{"boxes"=>[0,20],"loose"=>[0,20]}}
  end

  def test_repeated_inventory_and_sqlite
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(inventory(1))
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r.dig("certificate","diagnostic")
      assert_equal %w[proved proved],r["repeated_bounds"].values
      assert_equal %w[proved proved proved],r["repeated_int64"].values
      db = run.send(:open_cells,File.join(dir,"repeat.db"))
      begin
        boxes = 4
        [0,0,1,1,2,2,2,2,1,0].cycle(8) do |i|
          d = [1,2,-2].fetch(i)
          boxes += d if (boxes+d).between?(0,6)
          db.transaction { run.send(:attempt,db,i) }
          assert_equal [boxes,20-3*boxes,20],run.send(:rows,db)
        end
      ensure
        db.close
      end
      proof = run.lean(r)
      assert_includes proof,"theorem repeatedWrites1"
      forged = proof.sub("runPlans initial (schedule.take n) 1 <= (20 : Int)",
                         "runPlans initial (schedule.take n) 1 <= (19 : Int)")
      refute_equal proof,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"tightened.lean",forged)["status"]
    end
  end

  def test_repeated_signed_chain
    spec = {"db"=>{"a"=>4,"b"=>3,"c"=>4},
            "invariants"=>[[{"a"=>2,"b"=>-1},5],[{"b"=>-1,"c"=>1},1]],
            "bounds"=>{"a"=>[3,6]},
            "threads"=>[-1,1].map do |d|
              [["begin"],["db_add","a",d],["db_add","b",2*d],["db_add","c",2*d],["commit"]]
            end,
            "guards"=>[["c",">=",3],["c","<=",6]]}
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r.dig("certificate","diagnostic")
      assert_equal "proved",r.dig("repeated_bounds","a")
      assert_equal %w[proved proved proved],r["repeated_int64"].values
      proof = run.lean(r)
      assert_includes proof,"have relation0 := (total_plan_schedule"
      assert_includes proof,"have relation1 := (total_plan_schedule"
    end
  end

  def test_permutation_budget_does_not_prove_repetition
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec([-2,2]))
      r = run.run(dir)
      assert_equal "proved",r.dig("any_order_bounds","a")
      assert_equal "unknown",r.dig("repeated_bounds","a")
      assert_equal "unknown",r.dig("repeated_int64","a")
      refute_includes run.lean(r),"theorem repeatedPrefix0"
      db = run.send(:open_cells,File.join(dir,"unsafe.db"))
      begin
        3.times { db.transaction { run.send(:attempt,db,0) } }
        assert_equal [-1,11],run.send(:rows,db)
      ensure
        db.close
      end
    end
  end

  def test_independent_endpoint_proofs
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenWal.new(inventory(1)).run(dir)
      assert_equal "reproduced",r["status"],r.dig("certificate","diagnostic")
      assert_equal "proved",r.dig("any_order_bounds","loose")
    end
  end

  def test_weighted_relation_limits_inventory
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(inventory(3))
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r.dig("certificate","diagnostic")
      assert_equal %w[proved proved],r["any_order_bounds"].values
      assert_equal 20,r["reverse"]["commits"].map { |row| row[1] }.max
      proof = run.lean(r)
      assert_includes proof,"have relation0 := (total_plan_order"
      forged = proof.sub("runPlans initial pre 1 <= (20 : Int)","runPlans initial pre 1 <= (19 : Int)")
      refute_equal proof,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"too_low.lean",forged)["status"]
    end
  end

  def test_nonunit_coefficient_and_missing_guard
    # 2a - b = 5. Nonnegative b forces a >= ceil(5/2).
    spec = {"db"=>{"a"=>4,"b"=>3},"invariants"=>[[{"a"=>2,"b"=>-1},5]],
            "bounds"=>{"a"=>[3,5]},
            "threads"=>[-1,1,-1].map { |d| [["begin"],["db_add","a",d],["db_add","b",2*d],["commit"]] },
            "guards"=>[["b",">=",2],nil,["b",">=",2]]}
    [true,false].each do |guarded|
      spec["guards"][0] = nil unless guarded
      Dir.mktmpdir do |dir|
        r = RailsFormal::GenWal.new(spec).run(dir)
        assert_equal "reproduced",r["status"],r.dig("certificate","diagnostic")
        assert_equal (guarded ? "proved" : "unknown"),r.dig("any_order_bounds","a")
      end
    end
  end

  def test_bounds_propagate_across_two_equations
    spec = {"db"=>{"a"=>4,"b"=>3,"c"=>3},
            "invariants"=>[[{"a"=>-2,"b"=>1},-5],[{"b"=>1,"c"=>-1},0]],
            "bounds"=>{"a"=>[3,5]},
            "threads"=>[-1,1,-1].map do |d|
              [["begin"],["db_add","a",d],["db_add","b",2*d],["db_add","c",2*d],["commit"]]
            end,
            "guards"=>[["c",">=",2],nil,["c",">=",2]]}
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r.dig("certificate","diagnostic")
      assert_equal "proved",r.dig("any_order_bounds","a")
      assert_includes run.lean(r),"have relation0"
      assert_includes run.lean(r),"have relation1"
    end
  end

  def test_unbalanced_skipped_plan_cannot_supply_relation
    spec = inventory(3)
    spec["threads"] << [["begin"],["db_add","loose",1],["commit"]]
    spec["guards"] << ["stock","<",0]
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenWal.new(spec).run(dir)
      assert_equal "reproduced",r["status"],r.dig("certificate","diagnostic")
      assert_equal ["unknown"],r["any_order_invariants"]
      assert_equal "unknown",r.dig("any_order_bounds","loose")
    end
  end

  def test_all_prefixes
    model = spec([-2,-1,1,2,-2,2])
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenWal.new(model).run(dir)
      assert_equal "reproduced",r["status"],r.dig("certificate","diagnostic")
      assert_equal "proved",r.dig("any_order_bounds","a")
      refute r.key?("additional_orders")
      assert_includes File.read(File.join(dir,"wal.lean")),"theorem safePlanRow0"
    end
  end

  def test_hidden_overdraft
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenWal.new(spec([-4,4,-3])).run(dir)
      assert_equal "reproduced",r["status"]
      assert_equal "unknown",r.dig("any_order_bounds","a")
      refute_includes File.read(File.join(dir,"wal.lean")),"theorem safePlanRow0"
    end
  end

  def test_interval_guards_bind_sql_and_prove_prefix_bounds
    model = spec([-4,-3,4,3])
    model["guards"] = [["a","between",[4,10]],["not",["a","not between",[3,10]]],
                       ["a","between",[0,6]],["a","between",[0,7]]]
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(model)
      result = run.run(dir)
      assert_equal "reproduced",result["status"],result.inspect
      assert_equal [true,true,false],result["decisions"].take(3)
      assert_equal "proved",result.dig("any_order_bounds","a")
      proof = run.lean(result)
      wrong = proof.sub(">= (4 : Int)",">= (3 : Int)")
      refute_equal proof,wrong
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_bound.lean",wrong)["status"]
    end
  end

  def test_interval_guard_boundaries_and_negative_hints
    guard = RailsFormal::GenWalGuard
    outside = guard.new(["a"],["a","not between",[-1,1]])
    assert_empty outside.lower
    assert_empty outside.upper
    assert_equal [true,false,false,false,true],(-2..2).map { |v| outside.enabled?([v]) }
    inside = guard.new(["a"],["not",["a","not between",[3,3]]])
    assert_equal [{0=>3},{0=>3}],[inside.lower,inside.upper]
    [[1,0],[0,2**63],[-2**63-1,1],[0,"1"],[0],[0,1,2]].each do |bad|
      assert_raises(ArgumentError) { guard.new(["a"],["a","between",bad]) }
    end
  end

  def test_guarded_limits_and_forged_threshold
    model = spec([-4,-3,4,3])
    model["guards"] = [["a",">=",4],["a",">",2],["a","<=",6],["a","<",8]]
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(model)
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r.dig("certificate","diagnostic")
      assert_equal [true,true,false],r["decisions"].take(3)
      assert_equal "proved",r.dig("any_order_bounds","a")
      proof = run.lean(r)
      assert_includes proof,"apply invariant_plan_order"
      forged = proof.sub("(4 : Int)","(3 : Int)")
      refute_equal proof,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad.lean",forged)["status"]
    end
  end

  def test_nested_net_change
    model = spec([0,1,-1])
    inner = ["db_if",["a",">",0],transfer(7),transfer(8)]
    model["threads"][0] = [["begin"],*transfer(-10),["db_if",["a","<",0],[inner],transfer(6)],["commit"]]
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenWal.new(model).run(dir)
      assert_equal "reproduced",r["status"],r.dig("certificate","diagnostic")
      assert_equal [3,7],r["fresh"]
      assert_equal "proved",r.dig("any_order_bounds","a")
    end
  end
end
