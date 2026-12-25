require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_wal"

class GenWalTest < Minitest::Test
  def model
    {"db"=>{"a"=>8,"b"=>2,"c"=>4}, "invariants"=>[[%w[a b c],14],[%w[a c],12]],
     "threads"=>[[["begin"],["db_add","a",-5],["db_add","c",5],["commit"]],
                 [["begin"],["db_add","a",2],["db_add","a",1],["db_add","c",-3],["commit"]]]}
  end

  def test_stale_then_retry
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(model)
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r.inspect
      assert_equal 517,r["code"]
      assert_equal [8,2,4],r["stale"]
      assert_equal [3,2,9],r["fresh"]
      assert_equal [6,2,6],r["final"]
      assert_equal "proved",r.dig("certificate","status")
      changed = r.merge("final"=>[11,2,1]) # replay against the pre-conflict snapshot
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong.lean",run.lean(changed))["status"]
    end
  end

  def test_two_bad_commits_cannot_cancel
    spec = model
    spec["threads"][0][2][2] = 6
    spec["threads"][1][3][2] = -4
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenWal.new(spec).run(dir)
      assert_equal "violated",r["status"],r.inspect
      assert_equal [6,2,6],r["final"]
      assert_equal "proved",r.dig("certificate","status")
      assert_equal [[0,0],[0,1]],r["violations"]
    end
  end

  def test_bounds_on_each_order
    spec = model.merge("bounds"=>{"a"=>[0,10],"c"=>[0,12]})
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "violated",r["status"],r.inspect
      assert_equal "proved",r.dig("certificate","status")
      assert_equal [11,2,1],r.dig("reverse","fresh")
      assert_equal r["final"],r.dig("reverse","final")
      assert_equal [[1,0,"a",11]],r["bound_violations"]
      assert_empty r["violations"]
      r["bound_violations"].clear
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"missing.lean",run.lean(r))["status"]
    end
  end

  def test_negative_intermediate_balance
    spec = model.merge("bounds"=>{"c"=>[0,20]})
    spec["threads"][1][1][2] = 5
    spec["threads"][1][3][2] = -6
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenWal.new(spec).run(dir)
      assert_equal "violated",r["status"]
      assert_equal [[1,0,"c",-2]],r["bound_violations"]
      assert_equal [9,2,3],r["final"]
    end
  end

  def test_safe_bounds_and_reverse_overflow
    spec = model.merge("bounds"=>{"a"=>[3,11],"c"=>[1,9]})
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenWal.new(spec).run(dir)
      assert_equal "reproduced",r["status"],r.inspect
      assert_equal 517,r.dig("reverse","code")
    end
    spec["threads"][1][1][2] = 2**63 - 6
    assert_raises(ArgumentError) { RailsFormal::GenWal.new(spec) }
  end

  def test_competing_guarded_debits
    spec = model.merge("invariants"=>[[%w[a b c],14]],"guards"=>[["a",">=",5],["a",">=",6]],"bounds"=>{"a"=>[0,8]})
    spec["threads"][1] = [["begin"],["db_add","a",-6],["db_add","b",6],["commit"]]
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r.inspect
      assert_equal [true,true,false],r["decisions"]
      assert_equal [3,2,9],r["final"]
      assert_equal [2,8,4],r.dig("reverse","final")
      assert_equal [true,true,false],r.dig("reverse","decisions")
      r["final"] = [-3,8,9]
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"stale.lean",run.lean(r))["status"]
    end
  end

  def test_retry_can_enable_a_previously_skipped_write
    spec = model.merge("guards"=>[nil,["c",">",4]])
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r.inspect
      assert_equal [true,false,true],r["decisions"]
      assert_equal [6,2,6],r["final"]
      assert_equal [3,2,9],r.dig("reverse","final")
      r["decisions"][1] = true
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrongGuard.lean",run.lean(r))["status"]
    end
    spec["guards"][1][1] = "OR 1=1"
    assert_raises(ArgumentError) { RailsFormal::GenWal.new(spec) }
  end

  def test_guard_boundaries
    [["==","!=",true,false],["<","<=",false,true],[">",">=",false,true]].each do |left,right,x,y|
      spec = model.merge("guards"=>[["a",left,8],["a",right,8]])
      Dir.mktmpdir do |dir|
        r = RailsFormal::GenWal.new(spec).run(dir)
        assert_equal "reproduced",r["status"],r.inspect
        assert_equal [x,y],r["decisions"].take(2)
        assert_equal [y,x],r.dig("reverse","decisions").take(2)
      end
    end
  end

  def test_cross_row_guards
    # Second transaction leaves a unchanged. The first guard must still
    # re-read b after retry, including the exact equality boundary.
    spec = model.merge("invariants"=>[[%w[a b c],14]],
      "guards"=>[["and",["a",">=",5],["not",["a","<=",["row","b"]]]],
                 ["or",["c",">=",6],["b","<",["row","c"]]]])
    spec["threads"][1] = [["begin"],["db_add","b",6],["db_add","c",-6],["commit"]]
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r.inspect
      assert_equal [true,true,true],r["decisions"]
      assert_equal [true,true,false],r.dig("reverse","decisions")
      assert_equal [3,8,3],r["final"]
      assert_equal [8,8,-2],r.dig("reverse","final")
      assert_includes run.lean(r),"theorem funded0"
    end
  end

  def test_rejects_malformed_nested_guards
    bad = ["a","==",1]
    20.times { bad = ["not",bad] }
    [bad,["and"],["or",nil,["a","==",1]],["not",["a","==",1],false],
     ["a","<",["row","missing"]],["b",">",["row","a",2]],
     ["and",["a",">",0],["c","OR 1=1",1]]].each do |condition|
      assert_raises(ArgumentError) { RailsFormal::GenWal.new(model.merge("guards"=>[condition,nil])) }
    end
  end

  def test_sql_and_preflight_agree
    require "sqlite3"
    db = SQLite3::Database.new(":memory:")
    db.execute_batch("CREATE TABLE cells(id INTEGER PRIMARY KEY,v INTEGER); INSERT INTO cells VALUES(0,0),(1,0)")
    keys = %w[and b]
    [-2**63,-1,0,1,2**63-1].repeated_permutation(2) do |x,y|
      db.execute("UPDATE cells SET v=CASE id WHEN 0 THEN ? ELSE ? END",[x,y])
      %w[== != < <= > >=].each do |op|
        condition = ["or",["and",["b",op,["row","and"]],["and",">=",-1]],["not",["b","!=",0]]]
        guard = RailsFormal::GenWalGuard.new(keys,condition)
        expected = (y.public_send(op,x) && x >= -1) || y.zero?
        assert_equal expected,guard.enabled?([x,y])
        assert_equal expected,guard.select(db)
      end
    end
  ensure
    db&.close
  end

  def test_reads_own_writes_and_nested_branches
    spec = model
    spec["threads"][0] = [["begin"],["db_add","a",-5],["db_add","c",5],
      ["db_if",["a","<",["row","c"]],
        [["db_add","a",1],["db_add","c",-1],
         ["db_if",["a","==",4],[["db_add","a",1],["db_add","c",-1]],[]]],
        [["db_add","c",1],["db_add","a",-1]]],
      ["db_if",["a",">=",5],[["db_add","a",-2],["db_add","c",2]],[]],["commit"]]
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r.inspect
      assert_equal [[true,true,true],[]],r["branches"]
      assert_equal [3,2,9],r["fresh"]
      assert_equal [6,2,6],r["final"]
      assert_equal [[],[false,true]],r.dig("reverse","branches")
      r["branches"][0][0] = false
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrongPath.lean",run.lean(r))["status"]
    end
  end

  def test_skipped_branch_is_checked_but_not_executed
    spec = model.merge("guards"=>[["a","==",8],nil])
    other = [["db_add","c",2**63-1]]
    spec["threads"][0] = [["begin"],["db_if",["a","==",8],[],other],["commit"]]
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenWal.new(spec).run(dir)
      assert_equal "reproduced",r["status"],r.inspect
      assert_equal [[true],[]],r["branches"]
      assert_equal [[],[]],r.dig("reverse","branches")
    end
    other << ["db_add","missing",0]
    assert_raises(ArgumentError) { RailsFormal::GenWal.new(spec) }
  end

  def test_crash_inside_branch_before_commit
    spec = model.merge("crash_after"=>[2,nil])
    spec["threads"][0] = [["begin"],["db_add","a",-3],
      ["db_if",["a","<=",8],[["db_add","c",1],["db_add","c",2]],[]],["commit"]]
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r.inspect
      assert_equal "proved",r.dig("certificate","status")
      first,second = r.fetch("crashes").first,r.fetch("reverse").fetch("crashes").first
      assert_equal [5,2,5],first["pending"]
      assert_equal [8,2,4],first["recovered"]
      assert_equal [8,2,2],second["pending"]
      assert_equal [11,2,1],second["recovered"]
      assert_equal [8,2,4],r["final"]
      assert_equal r["final"],r["reverse"]["final"]
      first["recovered"] = first["pending"]
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"dirty.lean",run.lean(r))["status"]
    end
    spec["crash_after"] = [4,nil]
    Dir.mktmpdir do |dir|
      assert_equal "unknown",RailsFormal::GenWal.new(spec).run(dir)["status"]
    end
  end

  def test_ack_loss_after_commit
    spec = model.merge("lost_ack"=>%w[first second])
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r.inspect
      assert_equal "proved",r.dig("certificate","status")
      [r,r["reverse"]].each do |order|
        events = order.fetch("receipts")
        assert_equal [order["fresh"],order["final"],order["final"]],events.map { |e| e["rows"] }
        assert_equal [1,2,2],events.map { |e| e["revision"] }
        assert_equal events.first["reply"],events.last["reply"]
        assert_equal order["fresh"],events.last["reply"]["rows"]
      end
      r["receipts"].last["rows"] = [1,2,11]
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"duplicate.lean",run.lean(r))["status"]
    end
    assert_raises(ArgumentError) { RailsFormal::GenWal.new(spec.merge("lost_ack"=>%w[same same])) }
  end

  def test_cached_rejection_is_not_re_evaluated
    spec = model.merge("guards"=>[["a",">",8],nil],"lost_ack"=>%w[debit credit])
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenWal.new(spec).run(dir)
      assert_equal "reproduced",r["status"],r.inspect
      last = r.fetch("receipts").last
      assert_equal [11,2,1],last["rows"]
      assert_equal false,last.dig("reply","allowed")
      assert_equal [8,2,4],last.dig("reply","rows")
      assert_equal true,r.dig("reverse","receipts",1,"reply","allowed")
    end
  end

  def test_unprotected_retry_duplicates_a_write
    require "sqlite3"
    db = SQLite3::Database.new(":memory:")
    db.execute_batch("CREATE TABLE cells(v INTEGER); INSERT INTO cells VALUES(8)")
    2.times { db.transaction { db.execute("UPDATE cells SET v=v-5") } }
    assert_equal(-2,db.get_first_value("SELECT v FROM cells"))
  ensure
    db&.close
  end

  def test_outbox_recovery_across_separate_databases
    spec = model.merge("lost_ack"=>%w[x y],"outbox"=>true,"guards"=>[["a",">",8],nil])
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r.inspect
      assert_equal "proved",r.dig("certificate","status")
      [r,r["reverse"]].each do |order|
        events = order.fetch("delivery")
        assert_equal [2,1],events.map { |e| e["pending_before_retry"] }
        assert_equal [1,0],events.map { |e| e["pending_after_retry"] }
        assert_equal [order["fresh"],order["final"]],events.map { |e| e["rows"] }
        assert_equal [1,2],events.map { |e| e["received"] }
        assert_equal [1,2],events.map { |e| e["revision"] }
        late = order.fetch("reordered")
        assert_equal [2,1],late.map { |e| e["source_revision"] }
        assert_equal [2,2],late.map { |e| e["revision"] }
        assert_equal [order["final"],order["final"]],late.map { |e| e["rows"] }
        assert_equal events.last["effects"],late.last["effects"]
        assert_equal [1,0],late.map { |e| e["pending_after_retry"] }
      end
      assert_equal [0,1],r["delivery"].map { |e| e["effects"] }
      assert_equal [1,2],r["reverse"]["delivery"].map { |e| e["effects"] }
      r["reordered"].last["rows"] = r["fresh"]
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"older.lean",run.lean(r))["status"]
      r["reordered"].last["rows"] = r["final"]
      r["delivery"].last["effects"] = 2
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"double.lean",run.lean(r))["status"]
    end
    assert_raises(ArgumentError) { RailsFormal::GenWal.new(model.merge("outbox"=>true)) }
  end

  def test_suspended_delta_survives_receiver_exit
    spec = model.merge("lost_ack"=>%w[k1 k2],"outbox"=>"delta")
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec)
      r = run.run(dir)
      assert_equal "reproduced",r["status"],r.inspect
      [r,r["reverse"]].each do |order|
        early,late = order.fetch("reordered")
        assert_equal [0,2],[early["revision"],late["revision"]]
        assert_equal [0,2],[early["effects"],late["effects"]]
        assert_equal [8,2,4],early["rows"]
        assert_equal order["final"],late["rows"]
        assert_equal [1,2],[early["received"],late["received"]]
        assert_equal [order["fresh"],order["final"]],order["delivery"].map { |e| e["rows"] }
      end
      assert_equal [[0,3],[2,-3]],r["reordered"].first.fetch("delta")
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"good.lean",run.lean(r))["status"]
      r["reordered"].first["delta"][0][1] += 1
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"corrupt.lean",run.lean(r))["status"]
    end
  end

  def test_delta_gap_rejects_bad_messages_and_rolls_back_overflow
    require "sqlite3"
    Dir.mktmpdir do |dir|
      path = File.join(dir,"receiver.db")
      SQLite3::Database.open(path) do |db|
        db.execute("CREATE TABLE inbox(id TEXT PRIMARY KEY,body TEXT,revision INTEGER UNIQUE)")
        db.execute("CREATE TABLE projection(data TEXT,revision INTEGER,effects INTEGER)")
        db.execute("INSERT INTO projection VALUES('[0]',0,0)")
        send_patch = lambda do |rev,patch,allowed=true|
          body = JSON.generate("revision"=>rev,"delta"=>patch,"allowed"=>allowed)
          RailsFormal::GenWalOutbox.consume(path,rev.to_s,body)
        end
        [[[-1,1]],[[1,1]],[[0,1],[0,2]],[[0,0]],[[0,1.5]]].each do |bad|
          assert_raises(ArgumentError) { send_patch.call(3,bad) }
        end
        assert_raises(ArgumentError) { send_patch.call(3,[[0,1]],false) }
        assert_equal :new,send_patch.call(3,[[0,1]])
        assert_equal :new,send_patch.call(2,[],false)
        assert_raises(RangeError) { send_patch.call(1,[[0,2**63-1]]) }
        assert_equal 2,db.get_first_value("SELECT count(*) FROM inbox")
        assert_equal ["[0]",0,0],db.get_first_row("SELECT * FROM projection")
        assert_equal :new,send_patch.call(1,[[0,-7]])
        assert_equal ["[-6]",3,2],db.get_first_row("SELECT * FROM projection")
      end
    end
  end

  def test_delivery_schedule
    spec = model.merge("lost_ack"=>%w[k1 k2],"outbox"=>"delta")
    Dir.mktmpdir do |dir|
      run = RailsFormal::GenWal.new(spec.merge("attempts"=>%w[drop lost ok drop ok]))
      r = run.run(dir)
      assert_equal "reproduced",r["status"]
      [r,r["reverse"]].each do |order|
        trace = order.fetch("attempts")
        assert_equal [2,2,1,1,0],trace.map { |e| e["pending"] }
        assert_equal [0,1,1,1,2],trace.map { |e| e["received"] }
        assert_equal [0,0,0,0,2],trace.map { |e| e["revision"] }
        assert_equal order["final"],trace.last["rows"]
      end
      r["attempts"][0]["pending"] = 1
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_attempt.lean",run.lean(r))["status"]
    end
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenWal.new(spec.merge("attempts"=>%w[ok lost])).run(dir)
      assert_equal "unknown",r["status"]
      assert_equal 1,r["attempts"].last["pending"]
      assert_equal r["final"],r["attempts"].last["rows"]
    end
    assert_raises(ArgumentError) { RailsFormal::GenWal.new(spec.merge("attempts"=>["bad"])) }
  end

  def test_invalid
    [nil,1.5,2**63].each do |v|
      spec = model
      spec["threads"][0][1][2] = v
      assert_raises(ArgumentError) { RailsFormal::GenWal.new(spec) }
    end
  end
end
