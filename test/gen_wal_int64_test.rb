require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_wal"

class GenWalInt64Test < Minitest::Test
  MAX = 2**63-1
  MIN = -2**63

  def model(start,changes)
    {"db"=>{"a"=>start,"b"=>0},"invariants"=>[[["b"],0]],
     "threads"=>changes.map { |ds| [["begin"],*ds.map { |d| ["db_add","a",d] },["commit"]] }}
  end

  def check(spec,expected)
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenWal.new(spec).run(dir)
      assert_equal "reproduced",r["status"],r["reason"] || r.dig("certificate","diagnostic")
      assert_equal expected,r.dig("any_order_int64","a")
      assert_equal "proved",r.dig("any_order_int64","b")
      text = File.read(File.join(dir,"wal.lean"))
      assert_equal expected=="proved",text.include?("theorem safeWrites0 ")
      yield r,text,dir if block_given?
    end
  end

  def test_repeated_commit_bound_does_not_certify_write_peaks
    spec = model(MAX-4,[[1],[2,-2]])
    spec["guards"] = [["a","<=",MAX-1],nil]
    spec["bounds"] = {"a"=>[MAX-4,MAX]}
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "proved",r.dig("any_order_int64","a"),r.dig("certificate","diagnostic")
      assert_equal "proved",r.dig("repeated_bounds","a")
      assert_equal "unknown",r.dig("repeated_int64","a")
      refute_includes run.lean(r),"theorem repeatedWrites0"
      db = run.send(:open_cells,File.join(dir,"peak.db"))
      begin
        3.times { db.transaction { run.send(:attempt,db,0) } }
        db.transaction { run.send(:attempt,db,1) }
        assert_equal "real",db.get_first_value("SELECT typeof(v) FROM cells WHERE id=0")
      ensure
        db.close
      end
    end
  end

  def test_compare_with_exhaustive_write_prefixes
    rng = Random.new(72)
    results = Hash.new(0)
    200.times do
      start = rng.rand(2).zero? ? MAX-5 : MIN+5
      changes = Array.new(4) { Array.new(3) { rng.rand(-3..3) } }
      fits = lambda do |order|
        value = start
        order.flatten.all? { |d| (value += d).between?(MIN,MAX) }
      end
      next unless fits.call(changes) && fits.call(changes.reverse)
      expected = changes.permutation.all?(&fits)
      results[expected] += 1
      assert_equal expected,RailsFormal::GenWal.new(model(start,changes)).send(:int64_safe?,0),changes.inspect
    end
    assert_operator results[true],:>,0
    assert_operator results[false],:>,0
  end

  def test_closed_endpoints
    check(model(MAX-3,[[3,-3],[3,-3],[-2]]),"proved")
    check(model(MIN+3,[[-3,3],[-3,3],[2]]),"proved")
  end

  def test_unseen_order_overflows_before_compensation
    [[MAX-3,1],[MIN+3,-1]].each do |start,sign|
      spec = model(start,[[2*sign],[-2*sign],[2*sign,-2*sign]])
      check(spec,"unknown") { |r| assert_equal [start,0],r["final"] }
      assert_raises(ArgumentError) { RailsFormal::GenWal.new(spec.merge("orders"=>[[0,2,1]])) }
    end
  end

  def test_sqlite_promotes_and_lean_rejects_false_safety
    require "sqlite3"
    spec = model(MAX-3,[[2],[-2],[2,-2]])
    SQLite3::Database.open(":memory:") do |db|
      db.execute("CREATE TABLE cells(v INTEGER NOT NULL)")
      db.execute("INSERT INTO cells VALUES(?)",[MAX-3])
      [2,2].each { |d| db.execute("UPDATE cells SET v=v+?",[d]) }
      assert_equal "real",db.get_first_value("SELECT typeof(v) FROM cells")
    end
    check(spec,"unknown") do |r,_,dir|
      # A faulty candidate selector must not be able to certify the model.
      run = RailsFormal::GenWal.new(spec)
      def run.int64_safe?(_k) = true
      forged = run.lean(r)
      assert_includes forged,"theorem safeWrites0 "
      cert = RailsFormal::GenAudit.verify(dir,"bad.lean",forged)
      assert_equal "unknown",cert["status"]
      assert_includes cert["diagnostic"],"fitsInt64"
    end
  end

  def test_active_transaction_is_not_counted_twice
    check(model(MAX-4,[[4],[-3]]),"proved")
  end

  def test_guard_limits_the_transient_peak
    [[MAX-3,1,"<=",MAX-2],[MIN+3,-1,">=",MIN+2]].each do |start,sign,op,limit|
      spec = model(start,[[2*sign],[-2*sign],[2*sign,-2*sign]])
      spec["guards"] = [nil,nil,["a",op,limit]]
      check(spec,"proved") do |_,proof,dir|
        assert_includes proof,"guarded_order_int64"
        weakened = proof.sub("(#{limit} : Int)","(#{limit+sign} : Int)")
        refute_equal proof,weakened
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"unchecked.lean",weakened)["status"]
      end
      spec["guards"].last[2] += sign
      check(spec,"unknown")
    end
  end

  def test_negated_compound_guard
    spec = model(MAX-3,[[2],[-2],[2,-2]])
    spec["guards"] = [nil,nil,["not",["or",["a",">",MAX-2],["b","!=",0]]]]
    check(spec,"proved")
    # Neither alternative alone implies that both preconditions hold.
    spec["guards"].last[1][0] = "and"
    check(spec,"unknown")
  end

  def test_negated_guard_hints_include_every_enabled_value
    ops = %w[>= > <= < == !=]
    ops.product(ops,%w[and or]).each do |left,right,connective|
      expr = ["not",[connective,["a",left,1],["not",["a",right,-1]]]]
      guard = RailsFormal::GenWalGuard.new(["a"],expr)
      (-3..3).each do |a|
        l = a.public_send(left,1)
        r = !a.public_send(right,-1)
        expected = connective == "and" ? !(l && r) : !(l || r)
        assert_equal expected,guard.enabled?([a])
        next unless expected
        assert a.between?(guard.lower.fetch(0,MIN),guard.upper.fetch(0,MAX)),expr.inspect
      end
    end
  end

  def test_guard_is_rechecked_after_snapshot_conflict
    spec = model(MAX-2,[[2],[2],[-1]])
    spec["guards"] = [["a","<=",MAX-2],["a","<=",MAX-2],nil]
    check(spec,"proved") do |r|
      assert_equal [true,true,false],r["decisions"].take(3)
      assert_equal [MAX,0],r["commits"][1]
    end
  end

  def test_branch_after_write
    spec = model(MAX-5,[[1],[1],[-1]])
    spec["threads"][0].insert(2,["db_if",["a",">",0],
      [["db_add","a",3],["db_add","a",-3]],[]])
    check(spec,"proved")
    spec["threads"][0][2][3] = [["db_add","a",5],["db_add","a",-5]]
    check(spec,"unknown")
  end
end
