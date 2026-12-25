require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_wal"

class GenWalOrdersTest < Minitest::Test
  def model
    {"db"=>{"a"=>5,"b"=>5},"invariants"=>[[%w[a b],10]],"bounds"=>{"a"=>[0,10]},
     "threads"=>[-4,4,-3].map { |d| [["begin"],["db_add","a",d],["db_add","b",-d],["commit"]] }}
  end

  def test_hidden_overdraft
    Dir.mktmpdir do |dir|
      assert_equal "reproduced",RailsFormal::GenWal.new(model).run(dir)["status"]
      run = RailsFormal::GenWal.new(model.merge("orders"=>"all"))
      r = run.run(dir)
      assert_equal "violated",r["status"],r.dig("certificate","diagnostic")
      orders = [r,r["reverse"],*r["additional_orders"]]
      assert_equal [0,1,2].permutation.to_a.sort,orders.map { |o| o.fetch("order") }.sort
      assert_equal [[[0,2,1],1,"a",-2],[[2,0,1],1,"a",-2]],
        r["bound_violations"].map { |i,t,k,v| [orders.fetch(i)["order"],t,k,v] }
      assert orders.all? { |o| o["final"] == [2,8] }
      r["additional_orders"].first["order"] = [0,1,2]
      assert_raises(ArgumentError) { run.lean(r) }
    end
  end

  def test_additional_order_with_delivery
    spec = model.except("bounds").merge("orders"=>[[0,2,1]],"lost_ack"=>%w[q r s],
      "outbox"=>"delta","attempts"=>%w[ok lost ok ok])
    spec["threads"][2].insert(1,["db_if",["a","<",2],[["db_add","b",1]],[]])
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "violated",r["status"],r["reason"] || r.dig("certificate","diagnostic")
      assert_empty r["violations"]
      assert_empty r.dig("reverse","violations")
      extra = r.fetch("additional_orders").fetch(0)
      assert_equal [[1,0],[2,0]],extra["violations"]
      assert_equal [2,9],extra["final"]
      assert_equal [1,2,0],extra["reordered"].map { |event| event["transaction"] }
      assert_equal extra["final"],extra["attempts"].last["rows"]
      extra["attempts"].last["pending"] = 1
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad.lean",run.lean(r))["status"]
    end
  end

  def test_two_transactions_and_duplicate_orders
    spec = model
    spec["threads"].pop
    spec["orders"] = [[1,0],[0,1],[1,0]]
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenWal.new(spec).run(dir)
      assert_equal "reproduced",r["status"],r.dig("certificate","diagnostic")
      assert_equal [0,1],r["order"]
      assert_equal [1,0],r.dig("reverse","order")
      refute r.key?("additional_orders")
    end
  end

  def test_invalid
    spec = model
    spec["threads"] *= 2
    assert_raises(ArgumentError) { RailsFormal::GenWal.new(spec.merge("orders"=>"all")) }
    RailsFormal::GenWal.new(spec.merge("orders"=>[[3,4,5,0,1,2]]))
    [nil,[],[0,1,2],[[0,1]],[[0,0,1]],[[1,2,3]],[[0,1,2.0]],"each"].each do |orders|
      assert_raises(ArgumentError) { RailsFormal::GenWal.new(model.merge("orders"=>orders)) }
    end
  end
end
