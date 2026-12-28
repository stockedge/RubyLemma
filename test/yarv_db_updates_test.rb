require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_observed_laws"
require_relative "../lib/rails_formal/yarv_db_trace"

class YarvDbUpdatesTest < Minitest::Test
  U = RailsFormal::YarvDbUpdates
  TARGETS = %w[a b].map { |c| ["UPDATE","ledger",c,"id",7] }
  def test_binds_and_arithmetic
    sql = 'UPDATE "ledger" SET "b" = ?, "a" = ? WHERE "ledger"."id" = ?'
    assert_equal [[false,3],[false,9]],U.parse(TARGETS,sql,[9,3,7])
    assert_nil U.parse(TARGETS,sql,[9,3,8])
    assert_nil U.parse(TARGETS,sql,[9,3,7,1])
    assert_nil U.parse(TARGETS,sql,[9,"3",7])
    assert_equal [[true,-4],[true,4]],U.parse(TARGETS,"UPDATE ledger SET a=a-4,b=b+4 WHERE id=7",[])
    ["a=b","a=a*2","a=a--1","a=2,a=3","c=9","a=1.5"].each do |term|
      assert_nil U.parse(TARGETS,"UPDATE ledger SET #{term} WHERE id=7",[])
    end
  end

  def test_rejects_missing_or_contradictory_evidence
    event = {"op"=>"UPDATE","state"=>[4,6],"connection"=>0,"update"=>[[true,-4],[true,4]]}
    assert_raises(ArgumentError) { U.steps("e"=>[event]) }
    start = {"op"=>"observe","state"=>[8,2],"connection"=>0}
    assert_equal 1,U.steps("e"=>[start,event]).size
    [{"state"=>[5,5]},{"connection"=>1},{"overlap_count"=>2}].each do |change|
      assert_raises(ArgumentError) { U.steps("e"=>[start,event.merge(change)]) }
    end
  end

  def test_sqlite_matches_model_on_unseen_inputs
    require "sqlite3"
    db = SQLite3::Database.new(":memory:")
    db.execute("CREATE TABLE ledger(id INTEGER PRIMARY KEY,a INTEGER,b INTEGER)")
    db.execute("INSERT INTO ledger VALUES (7,9,1)")
    [-11,0,8,9,12].each do |x|
      ["a=a-3,b=b+3","a=4,b=6","a=a-3,b=5"].each do |expr|
        db.execute("UPDATE ledger SET a=?,b=?",[x,10-x])
        sql = "UPDATE ledger SET #{expr} WHERE id=7"
        effect = U.parse(TARGETS,sql,[])
        db.execute(sql)
        actual = db.get_first_row("SELECT a,b FROM ledger")
        predicted = effect.zip([x,10-x]).map { |(keep,n),v| (keep ? v : 0)+n }
        assert_equal predicted,actual
        assert_equal (expr.end_with?("b=5") ? x+2 : 10),actual.sum
      end
    end
  ensure
    db&.close
  end

  def test_pending_frames_and_implicit_release
    tx = RailsFormal::YarvDbTransactions
    before = [8,2]
    after = [5,5]
    event = lambda do |op,state=[],name=nil|
      {"op"=>op,"state"=>state,"savepoint"=>name,"connection"=>0}
    end
    update = event.call("UPDATE",after).merge("update"=>[[true,-3],[true,3]])
    events = [
      event.call("DEFER"),event.call("EMPTY_ROLLBACK",before),
      event.call("IMPLICIT_START",[],"a"),event.call("DEFER_RELEASE",[],"a"),
      event.call("DEFER"),event.call("DEFER_SAVEPOINT",[],"a"),
      event.call("DEFER_SAVEPOINT",[],"b"),event.call("DEFER_ROLLBACK_TO",[],"a"),
      event.call("ACQUIRE",before),update,event.call("ROLLBACK_TO",before,"a"),
      event.call("RELEASE",before,"a"),event.call("COMMIT",before),
      event.call("IMPLICIT_START",[],"a"),event.call("DEFER_SAVEPOINT",[],"a"),
      event.call("ACQUIRE",before),update,event.call("RELEASE",after,"a"),
      event.call("RELEASE",after,"a")
    ]
    traces = {"example"=>events}
    steps = U.steps(traces)
    blocks = tx.blocks(traces,steps)
    assert_equal 3,blocks.size
    assert_equal [before,[],false,before],blocks.first
    assert_equal ["PIN",[0],before],blocks[1][1].first
    assert_equal ["PIN",[0,0],before],blocks[2][1].first
    assert_equal [true,after],blocks.last.last(2)
    invalid = lambda do |trace|
      assert_raises(ArgumentError) { tx.blocks({"e"=>trace},steps) }.message
    end
    assert_equal "open transaction",invalid.call(events.take(18))
    assert_equal "missing acquisition",invalid.call(events.take(8)+events.drop(9))
    assert_equal "invalid acquisition",invalid.call(events.take(8)+[event.call("ACQUIRE",after)])
    assert_equal "unknown savepoint",invalid.call(events.take(8)+[event.call("DEFER_RELEASE",[],"b")])
  end

  def test_reused_savepoint_name_and_discarded_frames
    require "sqlite3"
    db = SQLite3::Database.new(":memory:")
    db.execute("CREATE TABLE ledger(id INTEGER PRIMARY KEY,a INTEGER,b INTEGER)")
    db.execute("INSERT INTO ledger VALUES (7,8,2)")
    commands = ["BEGIN","SAVEPOINT p","UPDATE ledger SET a=a-1,b=b+1 WHERE id=7",
                "SAVEPOINT p","UPDATE ledger SET a=a-1,b=b+1 WHERE id=7",
                "SAVEPOINT q","ROLLBACK TO p","ROLLBACK TO p","RELEASE p",
                "ROLLBACK TO p","RELEASE p","COMMIT"]
    events = commands.map do |sql|
      db.execute(sql)
      op,name = RailsFormal::YarvDbTrace.operation(sql)
      entry = {"op"=>op,"savepoint"=>name,"state"=>db.get_first_row("SELECT a,b FROM ledger"),"connection"=>0}
      entry["update"] = U.parse(TARGETS,sql,[]) if op == "UPDATE"
      entry
    end
    assert_equal [8,8,7,7,6,6,7,7,7,8,8,8],events.map { |e| e["state"].first }
    traces = {"e"=>events}
    steps = U.steps(traces)
    tx = RailsFormal::YarvDbTransactions
    blocks = tx.blocks(traces,steps)
    model = RailsFormal::YarvObservedLaws.new
    rows = [{"actual"=>8,"expected"=>8,"polarity"=>"to","accessor"=>"a"}]
    bounds = {"a"=>{"lower"=>6,"upper"=>8,"step"=>1},
              "sum:a:b"=>{"lower"=>10,"upper"=>10,"step"=>1}}
    cross = {"sum:a:b"=>[0,1,"sum"]}
    base = RailsFormal::YarvObservation.proof(rows) + model.send(:laws,rows,bounds) +
      model.send(:relation_laws,events.map { |e| e["state"] },cross,bounds) + U.proof(steps,cross,bounds)
    Dir.mktmpdir do |dir|
      check = lambda do
        RailsFormal::GenAudit.verify(dir,"nested.lean",base + tx.proof(blocks,cross,bounds))["status"]
      end
      assert_equal "proved",check.call
      actions = blocks.first[1]
      actions[5][2] = [8,2]
      assert_equal "unknown",check.call
      actions[5][2] = [7,3]
      actions[6][1] = 1
      assert_equal "unknown",check.call
      actions[6][1] = 0
      actions << ["ROLLBACK_TO",0,[8,2]]
      assert_equal "unknown",check.call
      actions.pop
      actions[0] = ["PIN",[0],[8,2]]
      assert_equal "proved",check.call
      actions[0] = ["PIN",[],[8,2]]
      assert_equal "unknown",check.call
    end
  ensure
    db&.close
  end

  def test_sqlite_transaction_sequences
    require "sqlite3"
    db = SQLite3::Database.new(":memory:")
    db.execute("CREATE TABLE ledger(id INTEGER PRIMARY KEY,a INTEGER,b INTEGER)")
    db.execute("INSERT INTO ledger VALUES (7,0,10)")
    shifts = ["a=a-3,b=b+3","a=4,b=6"]
    [-2,8,12].each do |initial|
      [true,false].repeated_permutation(3) do |decisions|
        db.execute("UPDATE ledger SET a=?,b=?",[initial,10-initial])
        committed = [initial,10-initial]
        decisions.each_with_index do |commit,i|
          db.execute("BEGIN")
          working = committed
          shifts.rotate(i).take(i == 2 ? 2 : 1).each do |expr|
            sql = "UPDATE ledger SET #{expr} WHERE id=7"
            effect = U.parse(TARGETS,sql,[])
            working = effect.zip(working).map { |(keep,n),v| (keep ? v : 0)+n }
            db.execute(sql)
            assert_equal working,db.get_first_row("SELECT a,b FROM ledger")
          end
          db.execute(commit ? "COMMIT" : "ROLLBACK")
          committed = working if commit
          assert_equal committed,db.get_first_row("SELECT a,b FROM ledger")
          assert_equal 10,committed.sum
        end
      end
    end
  ensure
    db&.close
  end

  def test_commit_and_rollback_are_distinguished_even_with_equal_totals
    tx = RailsFormal::YarvDbTransactions
    steps = [[[8,2],[[true,-3],[true,3]],[5,5]],[[5,5],[[true,-3],[true,3]],[2,8]]]
    events = %w[BEGIN UPDATE COMMIT BEGIN UPDATE ROLLBACK].zip(
      [[8,2],[5,5],[5,5],[5,5],[2,8],[5,5]]
    ).map { |op,state| {"op"=>op,"state"=>state} }
    blocks = tx.blocks({"example"=>events},steps)
    assert_equal [[[8,2],[0],true,[5,5]],[[5,5],[1],false,[5,5]]],blocks
    assert_raises(ArgumentError) { tx.blocks({"example"=>events.take(5)},steps) }
    assert_raises(ArgumentError) { tx.blocks({"example"=>events.drop(1)},steps) }
    assert_raises(ArgumentError) { tx.blocks({"example"=>events.take(3),"other"=>events.drop(4)},steps) }
    model = RailsFormal::YarvObservedLaws.new
    rows = [{"actual"=>8,"expected"=>8,"polarity"=>"to","accessor"=>"a"}]
    bounds = {"a"=>{"lower"=>4,"upper"=>8,"step"=>4},
              "sum:a:b"=>{"lower"=>10,"upper"=>10,"step"=>1}}
    cross = {"sum:a:b"=>[0,1,"sum"]}
    base = RailsFormal::YarvObservation.proof(rows) + model.send(:laws,rows,bounds) +
      model.send(:relation_laws,events.map { |e| e["state"] },cross,bounds) + U.proof(steps,cross,bounds)
    Dir.mktmpdir do |dir|
      check = lambda do
        RailsFormal::GenAudit.verify(dir,"tx.lean",base + tx.proof(blocks,cross,bounds))["status"]
      end
      assert_equal "proved",check.call
      blocks.last[2] = true
      assert_equal "unknown",check.call
      blocks.last[2] = false
      blocks.last[3] = [2,8]
      assert_equal "unknown",check.call
      blocks.last[3] = [5,5]
      blocks.last[1] = [0]
      assert_equal "unknown",check.call
    end
  end

  def test_one_initial_state_does_not_imply_preservation
    model = RailsFormal::YarvObservedLaws.new
    rows = [{"actual"=>8,"expected"=>8,"polarity"=>"to","accessor"=>"a"}]
    bounds = {"a"=>{"lower"=>4,"upper"=>8,"step"=>4},
              "sum:a:b"=>{"lower"=>10,"upper"=>10,"step"=>1}}
    cross = {"sum:a:b"=>[0,1,"sum"]}
    base = RailsFormal::YarvObservation.proof(rows) + model.send(:laws,rows,bounds) +
      model.send(:relation_laws,[[8,2],[5,5]],cross,bounds)
    Dir.mktmpdir do |dir|
      check = lambda do |effect|
        proof = base + U.proof([[[8,2],effect,[5,5]]],cross,bounds)
        RailsFormal::GenAudit.verify(dir,"updates.lean",proof)["status"]
      end
      assert_equal "proved",check.call([[true,-3],[true,3]])
      assert_equal "proved",check.call([[false,5],[false,5]])
      assert_equal "unknown",check.call([[true,-3],[false,5]])
    end
  end
end
