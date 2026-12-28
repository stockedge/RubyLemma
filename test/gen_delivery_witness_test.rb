require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenDeliveryWitnessTest < Minitest::Test
  def test_every_terminal_delivery_rejects_unobserved_failures
    spec = {"jobs"=>["j"],"threads"=>[[["enqueue","j"]],[["once","j",%w[ok retry]],["once","j",["ok"]]]]}
    Dir.mktmpdir do |dir|
      w = RailsFormal::GenAudit.schedule(spec,dir,5000).fetch("delivery_witness")
      assert_equal "delivered",w["reason"]
      assert_equal "reproduced",w.dig("sqlite","status")
      cert = w.fetch("all_deliveries")
      assert_equal "proved",cert["status"],cert["diagnostic"]
      proof = File.read(File.join(dir,cert["file"]),encoding:"UTF-8")
      refute_includes proof,"def schedule :"
      {"drop"=>proof.sub("[.ok,.retry]","[.ok,.drop]"),
       "duplicate"=>proof.sub(".once 0 [.ok,.retry]",".attempt 0 [.ok,.crash]").sub(".once 0 [.ok]",".attempt 0 [.ok]"),
       "blocked"=>proof.sub(".once 0 [.ok]",".enqueue 0")}.each do |name,bad|
        refute_equal proof,bad
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"#{name}.lean",bad)["status"]
      end
    end
  end

  def test_transaction_balance_for_all_delivery_runs
    model = {"jobs"=>["j"],"db"=>{"a"=>9,"b"=>1},"invariants"=>[[%w[a b],10]],
             "threads"=>[[["begin"],["db_add","a",-4],["enqueue","j"],["db_add","b",4],["commit"]],
                         [["once","j",%w[retry ok]],["once","j",["ok"]]]]}
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenAudit.schedule(model,dir,5000)
      assert_equal "checked",r["status"]
      w = r.fetch("delivery_witness")
      assert_equal "proved",w.dig("transaction_balance","status"),w.inspect
      assert_equal({"a"=>5,"b"=>5},w.dig("sqlite","db"))
      proof = File.read(File.join(dir,w["transaction_balance"]["file"]),encoding:"UTF-8")
      bad = proof.sub(".dbAdd 1 (4)",".dbAdd 1 (3)")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"unbalanced.lean",bad)["status"]
      shallow = proof.gsub("balances 7 start","balances 4 start")
      refute_equal proof,shallow
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"unfinished.lean",shallow)["status"]
      hidden = proof.sub(".once 0 [.ok]",".once 0 [.ok],.sql (.dbAdd 0 1)").gsub("balances 7 start","balances 8 start")
      assert_includes hidden,".dbAdd 0 1"
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"late_write.lean",hidden)["status"]
    end
    model["threads"][0][3][2] = 3
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenAudit.schedule(model,dir,5000)
      assert_equal "committed_invariant",r["reason"]
      w = r.fetch("delivery_witness")
      assert_equal "proved",w.dig("certificate","status")
      assert_equal "unknown",w.dig("transaction_balance","status")
      assert_equal({"a"=>5,"b"=>4},w.dig("sqlite","db"))
      assert_equal "reproduced",w.dig("sqlite","status")
    end
  end

  def test_balance_for_two_workers_with_alternative_outcomes
    proof = RailsFormal::GenTraceWitness::MODEL + RailsFormal::GenDeliveryWitness::DELIVERY + <<~LEAN

      open Delivery
      def workers := initial
        [[.enqueue 0, .once 0 [.ok,.crash], .once 0 [.ok]], [.enqueue 1, .attempt 1 [.ok,.retry]]]
        [10,0] .pending 2 [[-2,2],[1,-1]]
      theorem allWorkerRuns (xs : List (Nat × Option Outcome)) (t : Delivery.State)
          (h : run workers xs = some t) : selectedSum t.core.db [0,1] = 10 := by
        rw [jobRunBalance workers t xs [0,1] (by decide) (by decide) h]
        decide
      example : (run workers [(0,none),(1,none),(0,some .crash),(1,some .ok),(0,some .ok)]).map
        (fun t => t.core.db) = some [9,1] := by decide
      example : (run workers [(1,none),(1,some .retry),(0,none),(0,some .ok)]).map
        (fun t => t.core.db) = some [8,2] := by decide
    LEAN
    Dir.mktmpdir do |dir|
      check = RailsFormal::GenAudit.verify(dir,"workers.lean",proof)
      assert_equal "proved",check["status"],check["diagnostic"]
      # Retain both valid executions, but allow a further unbalanced SQL write.
      bad = proof.sub(".attempt 1 [.ok,.retry]",".attempt 1 [.ok,.retry], .sql (.dbAdd 0 1)")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"extra_write.lean",bad)["status"]
    end
  end

  def test_posting_balance_for_both_orders_and_overlapping_invariants
    %w[a b].permutation.each do |order|
      spec = {"jobs"=>order,"db"=>{"x"=>10,"y"=>0,"z"=>1},
              "auto_retry"=>{"a"=>%w[raise_after ok],"b"=>%w[ok]},"max_retries"=>1,
              "job_deltas"=>{"a"=>{"x"=>-4,"y"=>4,"z"=>-4},"b"=>{"x"=>2,"y"=>-2,"z"=>2}},
              "invariants"=>[[%w[x y],10],[%w[y z],1]]}
      Dir.mktmpdir do |dir|
        w = RailsFormal::GenAudit.schedule(spec,dir,5000).fetch("delivery_witness")
        assert_equal "proved",w.dig("posting_balance","status"),w.inspect
        assert_equal %w[arbitraryPostingBalance0 arbitraryPostingBalance1],w.dig("posting_balance","theorems")
        assert_equal %w[deliveryRunBalance0 deliveryRunBalance1],w.dig("posting_balance","run_theorems")
        proof = File.read(File.join(dir,w["certificate"]["file"]),encoding:"UTF-8")
        bad = proof.sub(/def start := initial .*$/) { |line| line.sub(".enqueue 0",".sql (.dbAdd 0 1)") }
        refute_equal proof,bad
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"direct_write.lean",bad)["status"]
        assert_equal "reproduced",w.dig("sqlite","status")
        assert_equal(order.first == "a" ? [6,4,-3] : [12,-2,3],w.dig("sqlite","db_prefixes",3))
        assert_equal [8,2,-1],w.dig("sqlite","db_prefixes",-1)
      end
    end
  end

  def test_arbitrary_posting_prefixes_use_all_jobs_and_selected_cells
    spec = {"jobs"=>%w[a b],"db"=>{"x"=>10,"y"=>7,"other"=>0},
            "auto_retry"=>{"a"=>["ok"],"b"=>["raise_before"]},"max_retries"=>0,
            "job_deltas"=>{"a"=>{"x"=>-2,"y"=>2,"other"=>9},"b"=>{"x"=>1,"y"=>-1}},
            "invariants"=>[[%w[x y],17]]}
    Dir.mktmpdir do |dir|
      w = RailsFormal::GenAudit.schedule(spec,dir,5000).fetch("delivery_witness")
      assert_equal "delivery_incomplete",w["reason"]
      assert_equal "proved",w.dig("posting_balance","status"),w.inspect
      assert_equal "reproduced",w.dig("sqlite","status")
      proof = File.read(File.join(dir,w["certificate"]["file"]),encoding:"UTF-8")
      assert_includes proof,"theorem arbitraryPostingBalance0"
      bad = proof.sub("[1,-1,0]","[1,-2,0]")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"unexecuted.lean",bad)["status"]
    end
    spec["job_deltas"]["b"] = {"x"=>1,"other"=>-1}
    Dir.mktmpdir do |dir|
      w = RailsFormal::GenAudit.schedule(spec,dir,5000).fetch("delivery_witness")
      assert_equal "proved",w.dig("certificate","status")
      assert_equal "unknown",w.dig("posting_balance","status")
      assert_equal "b",w.dig("posting_balance","job")
    end
  end

  def test_partitioned_retry_balances_and_counterexample
    spec = {"jobs"=>["move"],"auto_retry"=>{"move"=>%w[raise_after ok]},
            "max_retries"=>1,"restart_after_retry"=>true,
            "db"=>{"x"=>10,"y"=>4,"z"=>1},"db_partitions"=>[%w[z],%w[x],%w[y]],
            "job_deltas"=>{"move"=>{"x"=>-5,"y"=>3,"z"=>2}},
            "invariants"=>[[%w[x y z],15]]}
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenAudit.schedule(spec,dir,5000)
      assert_equal "checked",r["status"],r["reason"]
      w = r.fetch("delivery_witness")
      assert_equal "proved",w.dig("certificate","status"),w.inspect
      assert_equal "reproduced",w.dig("sqlite","status")
      assert_equal [75,0],w.dig("sqlite","exit_codes")
      assert_equal [{"z"=>3},{"x"=>5},{"y"=>7}],w.dig("sqlite","partitions")
      assert_equal [[10,4,1],[10,4,1],[5,7,3],[5,7,3]],w.dig("sqlite","db_prefixes")
      wrong = [[10,4,1],[10,4,1],[6,6,3],[5,7,3]]
      replay = RailsFormal::GenDeliverySqlite.replay(spec["db"],spec["jobs"],"pending",w["trace"],w["expected"],
        deltas:spec["job_deltas"],routes:[1,2,0],retry_limit:1,db_prefixes:wrong)
      assert_equal "unknown",replay["status"]
      proof = File.read(File.join(dir,w["certificate"]["file"]),encoding:"UTF-8")
      assert_includes proof,"theorem retryBalances"
      assert_includes proof,"theorem retryDatabases"
      wrong_db = proof.sub("[5,7,3],[5,7,3]","[6,6,3],[5,7,3]")
      refute_equal proof,wrong_db
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_db.lean",wrong_db)["status"]
      bad = proof.sub("== (15 : Int)","== (16 : Int)")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_sum.lean",bad)["status"]
    end
    Dir.mktmpdir do |dir|
      r = RailsFormal::GenAudit.schedule(spec.merge("job_deltas"=>{"move"=>{"x"=>-5,"y"=>3}}),dir,5000)
      assert_equal "committed_invariant",r["reason"]
      w = r.fetch("delivery_witness")
      assert_equal "proved",w.dig("certificate","status")
      assert_equal "reproduced",w.dig("sqlite","status")
      assert_equal ["move"],w.dig("sqlite","pending_retries")
      assert_equal [[10,4,1],[10,4,1],[5,7,1]],w.dig("sqlite","db_prefixes")
      assert_includes File.read(File.join(dir,w["certificate"]["file"])),"theorem retryViolation"
    end
  end

  def test_three_files_with_reordered_workers_and_crash
    jobs = %w[a b c]
    model = {"jobs"=>jobs,"db"=>{"a"=>10,"b"=>20,"c"=>30,"d"=>40},
      "db_partitions"=>[%w[d a],%w[c],%w[b]],"invariants"=>[[%w[a b c d],100]],
      "job_deltas"=>{"a"=>{"a"=>-4,"b"=>4},"b"=>{"b"=>-2,"c"=>2},"c"=>{"c"=>-1,"d"=>1}},
      "fifo"=>[[jobs,"crash"],[[],"ok"],[[],"ok"],[[],"ok"]]}
    Dir.mktmpdir do |dir|
      w = RailsFormal::GenAudit.schedule(model,dir,5000).fetch("delivery_witness")
      assert_equal "proved",w.dig("certificate","status"),w.inspect
      assert_equal "reproduced",w.dig("sqlite","status"),w.inspect
      assert_equal [73,0],w.dig("sqlite","exit_codes")
      assert_equal "proved",w.dig("posting_balance","status")
      assert_equal [{"a"=>6,"d"=>41},{"c"=>31},{"b"=>22}],w.dig("sqlite","partitions")
      assert_equal [["c",2],["b",1],["a",1]],w.dig("sqlite","fifo","completions")
      proof = File.read(File.join(dir,w["certificate"]["file"]))
      changed = proof.sub("routes : List Nat := [0,2,1,0]","routes : List Nat := [0,1,2,0]")
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"swapped.lean",changed)["status"]
    end
    [[%w[a b],%w[b c d]],[%w[a b],%w[c]],[%w[a b c d],[]]].each do |bad|
      assert_raises(ArgumentError) { RailsFormal::GenSchedule.new(model.merge("db_partitions"=>bad)) }
    end
  end

  def test_cross_file_abort_and_precommit_process_exit
    require "sqlite3"
    Dir.mktmpdir do |dir|
      path = File.join(dir,"state.sqlite")
      layout = RailsFormal::GenPartitionedCells.new(path,[0,1])
      worker = RailsFormal::GenDeliverySqlite.new(path,{"a"=>5,"b"=>7},1)
      worker.setup({"move"=>{"a"=>-3,"b"=>3}},layout)
      SQLite3::Database.open(path) do |db|
        layout.attach(db)
        db.execute("CREATE TRIGGER part1.fail_write BEFORE UPDATE ON cells BEGIN SELECT RAISE(ABORT,'fail'); END")
        assert_raises(SQLite3::ConstraintException) { worker.apply_once(db,"move") }
        assert_empty db.execute("SELECT * FROM effects")
        db.execute("DROP TRIGGER part1.fail_write")
      end
      original = [{"a"=>5},{"b"=>7}]
      assert_equal original,layout.read(%w[a b])
      code = <<~'RUBY'
        require "sqlite3"
        db = SQLite3::Database.new(ARGV.first)
        worker = RailsFormal::GenDeliverySqlite.allocate
        worker.attach_layout(db,ARGV.first,[0,1])
        db.execute("BEGIN IMMEDIATE")
        worker.apply_once(db,"move")
        raise unless db.get_first_value("SELECT v FROM main.cells") == 2 &&
          db.get_first_value("SELECT v FROM part1.cells") == 10
        exit! 73
      RUBY
      system(RbConfig.ruby,"-r",File.expand_path("../lib/rails_formal/gen_delivery_sqlite.rb",__dir__),"-e",code,path)
      assert_equal 73,$?.exitstatus
      assert_equal original,layout.read(%w[a b])
      SQLite3::Database.open(path) do |db|
        layout.attach(db)
        assert_empty db.execute("SELECT * FROM effects")
        worker.apply_once(db,"move")
      end
      assert_equal [{"a"=>2},{"b"=>10}],layout.read(%w[a b])
    end
  end

  def test_last_posting_failure_rolls_back_marker_and_all_rows
    require "sqlite3"
    Dir.mktmpdir do |dir|
      path = File.join(dir,"ledger.sqlite")
      worker = RailsFormal::GenDeliverySqlite.new(path,{"a"=>10,"b"=>0},1)
      worker.setup({"transfer"=>{"a"=>-3,"b"=>3}})
      SQLite3::Database.open(path) do |db|
        q = RailsFormal::GenDurableFifo.new(db)
        q.enqueue("transfer")
        key = q.claim
        db.execute("CREATE TRIGGER fail_last BEFORE UPDATE ON cells WHEN OLD.id=1 BEGIN SELECT RAISE(ABORT,'last row'); END")
        assert_raises(SQLite3::ConstraintException) { q.with_claim(key) { worker.apply_once(db,key) } }
        assert_equal [10,0],db.execute("SELECT v FROM cells ORDER BY id").flatten
        assert_empty db.execute("SELECT name FROM effects")
        db.execute("DROP TRIGGER fail_last")
        2.times { q.with_claim(key) { worker.apply_once(db,key) } }
        assert_equal [7,3],db.execute("SELECT v FROM cells ORDER BY id").flatten
        assert_equal 1,db.get_first_value("SELECT count(*) FROM effects")
      end
    end
  end

  def test_fifo_shared_balances_survive_crash_and_reversed_completion
    model = {"jobs"=>%w[a b c],"db"=>{"x"=>100,"y"=>20,"z"=>0},
      "job_deltas"=>{"a"=>{"x"=>-30,"y"=>30},"b"=>{"y"=>-10,"z"=>10},"c"=>{"x"=>5,"y"=>-5}},
      "invariants"=>[[%w[x y z],120]],
      "fifo"=>[[%w[a b c],"crash"],[[],"ok"],[[],"ok"],[[],"ok"]]}
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.schedule(model,dir,5000)
      w = result.fetch("delivery_witness")
      assert_equal "proved",result.dig("certificate","status"),result.inspect
      assert_equal "proved",w.dig("certificate","status"),w.inspect
      assert_equal [73,0],w.dig("sqlite","exit_codes")
      assert_equal [["c",2],["b",1],["a",1]],w.dig("sqlite","fifo","completions")
      assert_equal [75,35,10],w.dig("sqlite","db").values_at("x","y","z")
      proof = File.read(File.join(dir,w["certificate"]["file"]))
      bad = proof.sub("-30,30,0","-30,31,0")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_delta.lean",bad)["status"]
      model["job_deltas"]["a"]["y"] = 31
      failed = RailsFormal::GenAudit.schedule(model,dir,5000)
      assert_equal "committed_invariant",failed["reason"]
      assert_equal "proved",failed.dig("delivery_witness","certificate","status"),failed.inspect
      assert_equal [70,51,0],failed.dig("delivery_witness","sqlite","db").values_at("x","y","z")
    end
  end

  def test_overlapping_active_jobs_complete_out_of_order
    jobs = %w[a b c d e]
    model = {"jobs"=>jobs,"fifo"=>[[jobs,"crash"]] + Array.new(5) { [[], "ok"] }}
    Dir.mktmpdir do |dir|
      w = RailsFormal::GenAudit.schedule(model,dir,5000).fetch("delivery_witness")
      assert_equal "proved",w.dig("certificate","status"),w.inspect
      sql = w.fetch("sqlite")
      assert_equal "reproduced",sql["status"],sql.inspect
      assert_equal %w[a b c d e a],sql.dig("fifo","dispatches")
      assert_equal [["c",2],["b",1],["e",2],["d",1],["a",1]],sql.dig("fifo","completions")
      assert_equal [73,0],sql["exit_codes"]
      assert_equal ["reproduced",6,5],sql["active_job"].values_at("status","attempts","job_ids")
      assert_equal [1]*5,sql["effects"].values_at(*jobs)
      proof = File.read(File.join(dir,w["certificate"]["file"]))
      changed = proof.sub("some [(2,2),(1,1)", "some [(1,1),(2,2)")
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_order.lean",changed)["status"]
    end
  end

  def test_worker_replacement_fences_same_job_and_preserves_other_slot
    require "sqlite3"
    SQLite3::Database.open(":memory:") do |db|
      db.execute("CREATE TABLE jobs(name TEXT PRIMARY KEY,phase TEXT)")
      old = RailsFormal::GenDurableFifo.new(db,slot:1)
      %w[a b].each { |key| old.enqueue(key) }
      assert_equal "a",old.claim
      other = RailsFormal::GenDurableFifo.new(db,slot:2)
      assert_equal "b",other.claim
      fresh = RailsFormal::GenDurableFifo.new(db,slot:1)
      assert_equal "a",fresh.claim
      assert_raises(RuntimeError) { old.with_claim("a") { flunk "stale effect" } }
      assert_raises(RuntimeError) { old.finish("a","ok") }
      assert_raises(RuntimeError) { old.claim }
      assert_raises(RuntimeError) { fresh.finish("b","drop") }
      assert_equal ["a"],db.execute("SELECT name FROM recoveries").flatten
      other.finish("b","ok")
      fresh.finish("a","ok")
      assert_equal 2,db.get_first_value("SELECT count(*) FROM jobs WHERE phase='ack'")
    end
  end

  def test_concurrent_connections_dispatch_in_fifo_order
    require "sqlite3"
    Dir.mktmpdir do |dir|
      path = File.join(dir,"parallel.sqlite")
      SQLite3::Database.open(path) do |db|
        db.execute("CREATE TABLE jobs(name TEXT PRIMARY KEY,phase TEXT)")
        producer = RailsFormal::GenDurableFifo.new(db)
        jobs = Array.new(12) { |i| "work-#{i}" }
        jobs.each { |key| producer.enqueue(key) }
        gate = Queue.new
        workers = 3.times.map do |i|
          Thread.new do
            SQLite3::Database.open(path) do |worker_db|
              worker_db.busy_timeout = 5000
              gate.pop
              worker = RailsFormal::GenDurableFifo.new(worker_db,slot:i+2)
              4.times do
                key = worker.claim
                Thread.pass
                worker.finish(key,"ok")
              end
            end
          end
        end
        workers.size.times { gate << true }
        workers.each(&:value)
        assert_equal jobs,db.execute("SELECT name FROM dispatches ORDER BY rowid").flatten
        assert_equal 12,db.get_first_value("SELECT count(*) FROM jobs WHERE phase='ack'")
        assert_empty db.execute("SELECT * FROM inflight")
        assert_empty db.execute("SELECT * FROM recoveries")
      end
    end
  end

  def test_fifo_late_arrivals_and_restart
    model = {"jobs"=>%w[a b c d],"fifo"=>[
      [%w[a b],"retry"],[%w[c],"crash"],[%w[d],"ok"],[[],"retry"],
      [[],"ok"],[[],"ok"],[[],"ok"]]}
    Dir.mktmpdir do |dir|
      w = RailsFormal::GenAudit.schedule(model,dir,5000).fetch("delivery_witness")
      assert_equal "proved",w.dig("certificate","status"),w.inspect
      assert_equal "delivered",w["reason"]
      assert_equal %w[a b a c b d c],w["trace"].filter_map { |_,cmd,r| cmd[1] if r }
      assert_equal %w[a b a c b d c],w.dig("sqlite","fifo","dispatches")
      assert_equal ["b"],w.dig("sqlite","fifo","recovered")
      assert_equal [73,0],w.dig("sqlite","exit_codes")
      assert_equal ["reproduced",7,4],w.dig("sqlite","active_job").values_at("status","attempts","job_ids")
      assert_equal [1,1,1,1],w.dig("sqlite","effects").values_at(*model["jobs"])
      proof = File.read(File.join(dir,w["certificate"]["file"]))
      bad = proof.sub("([0,1],.retry)","([1,0],.retry)")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"overtake.lean",bad)["status"]
    end
  end

  def test_final_crash_recovers_behind_pending_jobs
    model = {"jobs"=>%w[a b c],"fifo"=>[[%w[a b c],"crash"],[[],"crash"]]}
    Dir.mktmpdir do |dir|
      w = RailsFormal::GenAudit.schedule(model,dir,5000).fetch("delivery_witness")
      assert_equal "proved",w.dig("certificate","status"),w.inspect
      assert_equal "delivery_incomplete",w["reason"]
      assert_equal [73,73,0],w.dig("sqlite","exit_codes")
      assert_equal %w[a b],w.dig("sqlite","fifo","recovered")
      assert_equal %w[c a b],w.dig("sqlite","fifo","pending")
      assert_equal [1,1,0],w.dig("sqlite","effects").values_at(*model["jobs"])
    end
  end

  def test_fifo_rejects_reversed_dispatch_even_when_effects_match
    jobs = %w[a b]
    trace = jobs.map { |j| [0,["enqueue",j]] } + jobs.reverse.map { |j| [0,["once",j,["ok"]],"ok"] }
    expected = {"db"=>{},"queue"=>jobs.to_h { |j| [j,"ack"] },"effects"=>jobs.to_h { |j| [j,1] }}
    replay = RailsFormal::GenDeliverySqlite.replay({},jobs,"pending",trace,expected,fifo:[])
    assert_equal "unknown",replay["status"]
  end

  def test_repeated_restart_does_not_duplicate_a_claim
    require "sqlite3"
    SQLite3::Database.open(":memory:") do |db|
      db.execute("CREATE TABLE jobs(name TEXT PRIMARY KEY,phase TEXT)")
      queue = RailsFormal::GenDurableFifo.new(db)
      %w[a b].each { |key| queue.enqueue(key) }
      assert_equal "a",queue.claim
      2.times { queue = RailsFormal::GenDurableFifo.new(db) }
      assert_equal %w[b a],db.execute("SELECT name FROM ready ORDER BY seq").flatten
      assert_equal ["a"],db.execute("SELECT name FROM recoveries").flatten
      assert_equal "b",queue.claim
      assert_raises(RuntimeError) { queue.finish("a","ok") }
      assert_equal "b",db.get_first_value("SELECT name FROM inflight")
    end
  end

  def test_fifo_rejects_invalid_dispatch_and_leaves_exhausted_jobs_pending
    [[[%w[a a],"ok"]],[[[],"ok"]],[[%w[a],"ok"],[[],"retry"]],
     [[%w[b],"ok"]],[[%w[a],"unknown"]]].each do |batches|
      assert_raises(ArgumentError) { RailsFormal::GenSchedule.new({"jobs"=>%w[a],"fifo"=>batches}) }
    end
    Dir.mktmpdir do |dir|
      model = {"jobs"=>%w[a b],"fifo"=>[[%w[a],"retry"],[%w[b],"ok"]]}
      w = RailsFormal::GenAudit.schedule(model,dir,5000).fetch("delivery_witness")
      assert_equal "delivery_incomplete",w["reason"]
      assert_equal "proved",w.dig("certificate","status")
      assert_equal ["ack","pending"],w.dig("sqlite","queue").values_at("a","b")
    end
  end

  def test_round_robin_preserves_idle_slots_across_restart
    model = {"jobs"=>%w[a b c],"round_robin"=>{"c"=>%w[retry ok],"b"=>%w[ok],"a"=>%w[retry crash ok]}}
    Dir.mktmpdir do |dir|
      w = RailsFormal::GenAudit.schedule(model,dir,5000).fetch("delivery_witness")
      assert_equal "proved",w.dig("certificate","status"),w.inspect
      assert_equal "delivered",w["reason"]
      assert_equal [73,0],w.dig("sqlite","exit_codes")
      assert_equal [6,3],w.dig("sqlite","active_job").values_at("attempts","job_ids")
      assert_equal %w[retry ok retry crash - ok ok - -],w["trace"].drop(3).map { |e| e[2] || "-" }
      proof = File.read(File.join(dir,w["certificate"]["file"]))
      bad = proof.sub(":= [[.retry,.crash,.ok]",":= [[.crash,.retry,.ok]")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"reordered.lean",bad)["status"]
    end
  end

  def test_rotation_does_not_infer_success
    {"retry"=>"delivery_incomplete","drop"=>"lost_job"}.each do |last,reason|
      model = {"jobs"=>%w[a b],"round_robin"=>{"a"=>%w[ok],"b"=>["retry",last]}}
      Dir.mktmpdir do |dir|
        w = RailsFormal::GenAudit.schedule(model,dir,5000).fetch("delivery_witness")
        assert_equal reason,w["reason"]
        assert_equal "proved",w.dig("certificate","status"),w.inspect
        assert_equal 0,w.dig("sqlite","effects","b")
      end
    end
    [%w[ok retry],%w[retry],[],%w[other]].each do |bad|
      assert_raises(ArgumentError) do
        RailsFormal::GenSchedule.new({"jobs"=>%w[a b],"round_robin"=>{"a"=>bad,"b"=>%w[retry ok]}})
      end
    end
  end

  def spec(mode,worker)
    {"jobs"=>["mail"],"publication"=>mode,"db"=>{"balance"=>10},
     "threads"=>[[["begin"],["db_add","balance",7],["enqueue","mail"],["commit"]],
                 [["publish","mail",["crash","ok"]],["publish","mail",["ok"]]],
                 [[worker,"mail",["crash","ok"]],[worker,"mail",["ok"]]]]}
  end

  def test_commit_and_crash_paths
    [["callback","once","lost_job",0],["outbox","attempt","duplicate_effect",2],
     ["outbox","once","delivered",1]].each do |mode,worker,reason,count|
      Dir.mktmpdir do |dir|
        model = spec(mode,worker)
        r = RailsFormal::GenAudit.schedule(model,dir,5000)
        w = r.fetch("delivery_witness")
        assert_equal reason,w["reason"]
        assert_equal "proved",w.dig("certificate","status"),w.inspect
        assert_equal "reproduced",w.dig("sqlite","status"),w.inspect
        assert_includes w.dig("sqlite","exit_codes"),73
        assert_equal 17,w.dig("sqlite","db","balance")
        assert_equal count,w.dig("sqlite","effects","mail")
        if reason == "delivered"
          aj = w.fetch("sqlite").fetch("active_job")
          assert_equal "reproduced",aj["status"]
          assert_equal 2,aj["attempts"]
          assert_equal 1,aj["job_ids"]
          assert_equal 2,w["trace"].count { |event| event[2] == "crash" }
          original = File.read(File.join(dir,w["certificate"]["file"]))
          wrong = original.gsub(/^(def start := .*?)$/) { |line| line.gsub(".once ", ".attempt ") }
          refute_equal original,wrong
          assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong.lean",wrong)["status"]
        end
      end
    end
  end
  def test_reject_tampered_retry_after_restart
    require "sqlite3"
    worker = File.expand_path("../lib/rails_formal/gen_delivery_sqlite.rb",__dir__)
    Dir.mktmpdir do |dir|
      db = File.join(dir,"job.sqlite")
      file = File.join(dir,"segment.json")
      RailsFormal::GenDeliverySqlite.new(db,{},1).setup
      run = lambda do |events,restart|
        File.binwrite(file,JSON.generate([[],"pending",events,false,nil,1,restart]))
        system(RbConfig.ruby,worker,file,db)
        $?.exitstatus
      end
      assert_equal 75,run.call([[0,["enqueue","a"]],[0,["once","a",["raise_after"]],"raise_after"]],true)
      next_event = [[0,["once","a",["ok"]],"ok"]]
      sql = SQLite3::Database.new(db)
      begin
        original = JSON.parse(sql.get_first_value("SELECT payload FROM retries"))
        [{"executions"=>0},{"job_id"=>"other"},{"arguments"=>["b"]}].each do |change|
          sql.execute("UPDATE retries SET payload=?",[JSON.generate(original.merge(change))])
          assert_equal 74,run.call(next_event,false)
          assert_equal 1,sql.get_first_value("SELECT count(*) FROM attempts")
        end
        sql.execute("UPDATE retries SET payload=?",[JSON.generate(original)])
        assert_equal 0,run.call(next_event,false)
        assert_equal 1,sql.get_first_value("SELECT count(*) FROM effects")
        assert_equal 0,sql.get_first_value("SELECT count(*) FROM retries")
      ensure
        sql.close
      end
    end
  end

  def test_process_exit_between_retry_read_and_attempt_record
    check_interrupted_attempt("raise_after")
  end

  def test_process_exit_during_effect_and_ack
    check_interrupted_attempt("raise_before")
  end

  def test_attached_retry_rollback
    check_interrupted_attempt("raise_before",partitioned:true)
  end

  def check_interrupted_attempt(initial_error,partitioned:false)
    require "sqlite3"
    worker = File.expand_path("../lib/rails_formal/gen_delivery_sqlite.rb",__dir__)
    Dir.mktmpdir do |dir|
      db = File.join(dir,"retry.sqlite")
      file = File.join(dir,"segment.json")
      routes = [0,1] if partitioned
      layout = RailsFormal::GenPartitionedCells.new(db,routes) if partitioned
      RailsFormal::GenDeliverySqlite.new(db,{"a"=>9,"b"=>2},1).setup({"a"=>{"a"=>-3,"b"=>3}},layout)
      initial = [[0,["enqueue","a"]],[0,["once","a",[initial_error]],initial_error]]
      File.binwrite(file,JSON.generate([%w[a b],"pending",initial,false,routes,2,true]))
      system(RbConfig.ruby,worker,file,db)
      assert_equal 75,$?.exitstatus
      prepare = lambda do |r|
        File.binwrite(file,JSON.generate([%w[a b],"pending",[[0,["once","a",[r]],r]],false,routes,2,false]))
      end
      inject = <<~'RUBY'
        require "sqlite3"
        worker = ARGV.shift
        require worker
        require File.join(File.dirname(worker),"gen_delivery_job")
        point = ARGV.pop
        if point == "attached"
          RailsFormal::GenPartitionedCells.prepend(Module.new do
            def attach(conn)
              super
              conn.create_function("stop_now",0) { exit! 85 }
              conn.execute("CREATE TEMP TRIGGER stop_part AFTER UPDATE ON part1.cells BEGIN SELECT stop_now(); END")
            end
          end)
        elsif point == "execute"
          ActiveJob::Base.define_singleton_method(:execute) do |data|
            exit! 76
          end
        else
          trigger,code = {"delete"=>["DELETE ON retries",77],
                          "redelivery"=>["INSERT ON redeliveries",78],
                          "attempt"=>["INSERT ON attempts",79],
                          "effect"=>["INSERT ON effects",80],
                          "ack"=>["UPDATE ON jobs",81],
                          "error"=>["INSERT ON body_errors",82],
                          "retry"=>["INSERT ON retries",83],
                          "posting"=>["UPDATE ON cells",84]}.fetch(point)
          SQLite3::Database.prepend(Module.new do
            define_method(:initialize) do |*args,**kwargs|
              super(*args,**kwargs)
              create_function("stop_now",0) { exit! code }
              execute("CREATE TEMP TRIGGER stop_retry AFTER #{trigger} BEGIN SELECT stop_now(); END")
            end
          end)
        end
        RailsFormal::GenDeliverySqlite.segment(*ARGV)
      RUBY
      sql = SQLite3::Database.new(db)
      begin
        saved = sql.get_first_value("SELECT payload FROM retries")
        refute_nil saved
        points = initial_error == "raise_after" ? {"execute"=>76,"delete"=>77,"redelivery"=>78,"attempt"=>79} :
          {"effect"=>80,"ack"=>81,"error"=>82,"retry"=>83,"posting"=>84}
        points = {"posting"=>84,"attached"=>85,"ack"=>81} if partitioned
        balances = -> { layout ? layout.read(%w[a b]).map { |row| row.values.first } : sql.execute("SELECT v FROM cells ORDER BY id").flatten }
        points.each do |point,code|
          prepare.call(code >= 82 ? "raise_after" : "ok")
          system(RbConfig.ruby,"-e",inject,worker,file,db,point)
          assert_equal code,$?.exitstatus
          assert_equal saved,sql.get_first_value("SELECT payload FROM retries")
          assert_equal 0,sql.get_first_value("SELECT count(*) FROM redeliveries")
          assert_equal 1,sql.get_first_value("SELECT count(*) FROM attempts")
          assert_equal(initial_error == "raise_after" ? 1 : 0,sql.get_first_value("SELECT count(*) FROM effects"))
          assert_equal "pending",sql.get_first_value("SELECT phase FROM jobs")
          assert_equal 1,sql.get_first_value("SELECT count(*) FROM body_errors")
          assert_equal(initial_error == "raise_after" ? [6,5] : [9,2],balances.call)
        end
        prepare.call("ok")
        assert system(RbConfig.ruby,worker,file,db)
        assert_equal "ack",sql.get_first_value("SELECT phase FROM jobs")
        assert system(RbConfig.ruby,worker,file,db)
        assert_equal [6,5],balances.call
        assert_equal 2,sql.get_first_value("SELECT count(*) FROM attempts")
        assert_equal 1,sql.get_first_value("SELECT count(*) FROM effects")
        assert_equal [["a",2]],sql.execute("SELECT * FROM redeliveries")
      ensure
        sql.close
      end
    end
  end

  def test_restart_after_retry_registration
    spec = {"jobs"=>%w[a b],"max_retries"=>2,"restart_after_retry"=>true,
            "db"=>{"left"=>10,"right"=>0},"job_deltas"=>{"a"=>{"left"=>-3,"right"=>3},"b"=>{"left"=>-1,"right"=>1}},
            "auto_retry"=>{"a"=>%w[raise_after raise_before ok],"b"=>%w[raise_before raise_after raise_after ok]}}
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.schedule(spec,dir,5000)
      assert_equal "delivery_incomplete",result["reason"]
      w = result.fetch("delivery_witness")
      assert_equal "proved",w.dig("certificate","status"),w.inspect
      sql = w.fetch("sqlite")
      assert_equal "reproduced",sql["status"]
      assert_equal [75,75,75,75,0],sql["exit_codes"]
      assert_equal({"left"=>6,"right"=>4},sql["db"])
      assert_equal [["a",2],["a",3],["b",2],["b",3]],sql["redeliveries"]
      assert_equal 2,sql.dig("active_job","job_ids")
      assert_equal 6,sql.dig("active_job","attempts")
      assert_equal({"a"=>"ack","b"=>"pending"},sql["queue"])
      assert_equal({"a"=>1,"b"=>1},sql["effects"])
    end
  end

  def test_auto_retry_zero_and_last_allowed_success
    [0,2].each do |limit|
      spec = {"jobs"=>["mail"],"max_retries"=>limit,"auto_retry"=>{"mail"=>%w[raise_after raise_after ok]}}
      Dir.mktmpdir do |dir|
        result = RailsFormal::GenAudit.schedule(spec,dir,5000)
        w = result.fetch("delivery_witness")
        assert_equal(limit.zero? ? "refuted" : "checked",result["status"])
        assert_equal(limit.zero? ? "delivery_incomplete" : "delivered",w["reason"])
        assert_equal(limit.zero? ? "unknown" : "proved",w.dig("all_deliveries","status"))
        assert_equal "proved",w.dig("certificate","status"),w.inspect
        assert_equal "reproduced",w.dig("sqlite","status")
        assert_equal limit+1,w.dig("sqlite","active_job","attempts")
        assert_equal 1,w.dig("sqlite","effects","mail")
        assert_equal limit,w.dig("sqlite","redeliveries").size
      end
    end
  end

  def test_automatic_retry_stops_at_success_or_limit
    spec = {"jobs"=>%w[a b],"max_retries"=>1,"auto_retry"=>{
      "a"=>%w[raise_after ok raise_before],"b"=>%w[raise_before raise_after ok]}}
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.schedule(spec,dir,5000)
      assert_equal "delivery_incomplete",result["reason"]
      w = result.fetch("delivery_witness")
      assert_equal "proved",w.dig("certificate","status"),w.inspect
      assert_equal "reproduced",w.dig("sqlite","status")
      assert_equal({"a"=>"ack","b"=>"pending"},w.dig("sqlite","queue"))
      assert_equal({"a"=>1,"b"=>1},w.dig("sqlite","effects"))
      assert_equal 4,w.dig("sqlite","active_job","attempts")
      assert_equal 2,w.dig("sqlite","active_job","job_ids")
      assert_equal [["a",2],["b",2]],w.dig("sqlite","redeliveries")
      proof = File.read(File.join(dir,w["certificate"]["file"]),encoding:"UTF-8")
      bad = proof.sub("def retryLimit : Nat := 1","def retryLimit : Nat := 2")
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_limit.lean",bad)["status"]
    end
    assert_raises(ArgumentError) { RailsFormal::GenSchedule.new(spec.merge("auto_retry"=>{"a"=>["ok"],"b"=>["raise_after"]})) }
  end

  def test_job_body_exceptions_before_and_after_effect
    %w[once attempt].each do |op|
      ops = [["enqueue","work"],[op,"work",["raise_before"]],[op,"work",["raise_after"]],[op,"work",["ok"]]]
      Dir.mktmpdir do |dir|
        result = RailsFormal::GenAudit.schedule({"jobs"=>["work"],"threads"=>[ops]},dir,5000)
        w = result.fetch("delivery_witness")
        assert_equal(op == "once" ? "delivered" : "duplicate_effect",w["reason"])
        assert_equal "proved",w.dig("certificate","status"),w.inspect
        assert_equal "reproduced",w.dig("sqlite","status")
        assert_equal [0],w.dig("sqlite","exit_codes")
        assert_equal 3,w.dig("sqlite","active_job","attempts")
        assert_equal 1,w.dig("sqlite","active_job","job_ids")
        assert_equal [["work","raise_before",0],["work","raise_after",1]],w.dig("sqlite","body_errors")
        assert_equal(op == "once" ? 1 : 2,w.dig("sqlite","effects","work"))
        if op == "attempt"
          proof = File.read(File.join(dir,w["certificate"]["file"]),encoding:"UTF-8")
          bad = proof.gsub("(bodyFailure true)","(bodyFailure false)")
          refute_equal proof,bad
          assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"no_effect.lean",bad)["status"]
        end
      end
    end
  end

  def test_unrelated_failure_keeps_staged_delivery
    ops = [["begin"],["savepoint"],["enqueue","mail"],["db_add","x",2],["release"],["commit"]]
    spec = {"jobs"=>["mail"],"publication"=>"outbox","db"=>{"x"=>1},
            "threads"=>[ops,[["raise","KeyError"]]]}
    model = RailsFormal::GenSchedule.new(spec)
    state = model.initial_state
    trace = [0,0,0,0,1,0,0].map do |i|
      state,event = model.successors(state,i).fetch(0)
      event
    end
    assert_equal "outbox",state[:queue]["mail"]
    assert_equal 3,state["db"]["x"]
    row = {"reason"=>"worker_exception","status"=>"refuted","trace"=>trace,"state"=>state}
    Dir.mktmpdir do |dir|
      w = model.delivery_witness(row,dir)
      assert_equal "proved",w.dig("certificate","status")
      assert_equal "reproduced",w.dig("sqlite","status")
      assert_equal [[1,"KeyError"]],w.dig("sqlite","failures")
      bad = trace + [[1,["db_add","x",0]]]
      probe = RailsFormal::GenDeliverySqlite.replay(spec["db"],spec["jobs"],"outbox",bad,w["expected"])
      assert_equal "unknown",probe["status"]
    end
  end

  def test_worker_failure_discards_only_staged_jobs
    %w[outbox callback].each do |mode|
      ops = [["begin"],["enqueue","kept"],["db_add","x",3],["commit"],
             ["publish","kept",["ok"]],["once","kept",["ok"]],
             ["begin"],["enqueue","discard"],["savepoint"],["db_add","x",7],
             ["enqueue","inner"],["raise","TypeError"],["commit"]]
      spec = {"jobs"=>%w[kept discard inner],"publication"=>mode,"db"=>{"x"=>2},"threads"=>[ops]}
      Dir.mktmpdir do |dir|
        result = RailsFormal::GenAudit.schedule(spec,dir,5000)
        assert_equal "worker_exception",result["reason"]
        w = result.fetch("delivery_witness")
        assert_equal "worker_exception",w["reason"]
        assert_equal "proved",w.dig("certificate","status"),w.inspect
        assert_equal "reproduced",w.dig("sqlite","status")
        assert_equal({"kept"=>"ack"},w.dig("sqlite","queue"))
        assert_equal [1,0,0],w.dig("sqlite","effects").values_at(*spec["jobs"])
        assert_equal 5,w.dig("sqlite","db","x")
        assert_equal [[0,"TypeError"]],w.dig("sqlite","failures")
        proof = File.read(File.join(dir,w["certificate"]["file"]),encoding:"UTF-8")
        bad = proof.sub(".fault \"TypeError\"",".fault \"RangeError\"")
        refute_equal proof,bad
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong.lean",bad)["status"]
        result["state"][:queue]["inner"] = "pending"
        assert_equal "unknown",RailsFormal::GenSchedule.new(spec).delivery_witness(result,dir)["status"]
      end
    end
  end

  def test_rollback_discards_staged_job_and_retry_is_not_an_effect
    model = spec("outbox","once")
    model["threads"][0].insert(1,["savepoint"],["enqueue","mail"],["db_add","balance",20],["rollback_to"])
    model["threads"][1] = [["publish","mail",["crash"]],["recover","mail"]]
    model["threads"][2] = [["attempt","mail",["retry"]],["once","mail",["ok"]]]
    Dir.mktmpdir do |dir|
      w = RailsFormal::GenAudit.schedule(model,dir,5000).fetch("delivery_witness")
      assert_equal "delivered",w["reason"]
      assert_equal "proved",w.dig("certificate","status"),w.inspect
      assert_equal "reproduced",w.dig("sqlite","status")
      assert_equal [73,0],w.dig("sqlite","exit_codes")
      assert_equal 2,w.dig("sqlite","active_job","attempts")
      refute_includes File.read(File.join(dir,w["certificate"]["file"])),"theorem jointContinuation"
      assert_equal 1,w.dig("sqlite","active_job","job_ids")
      assert_equal 17,w.dig("sqlite","db","balance")
      assert_equal 1,w.dig("sqlite","effects","mail")
    end
  end
  def test_new_callback_created_after_worker_restart_is_still_live
    model = {"publication"=>"callback","jobs"=>%w[first later],"threads"=>[
      [["enqueue","first"],["once","first",["crash"]],["once","first",["ok"]],
       ["begin"],["enqueue","later"],["commit"]]]}
    Dir.mktmpdir do |dir|
      w = RailsFormal::GenAudit.schedule(model,dir,5000).fetch("delivery_witness")
      assert_equal "delivery_incomplete",w["reason"]
      assert_equal "proved",w.dig("certificate","status")
      assert_equal "callback",w.dig("sqlite","queue","later")
    end
  end
  def test_interleaved_retry_and_crash_settle_independently
    jobs = %w[notify settle index]
    program = jobs.map { |j| ["enqueue",j] }
    [%w[notify retry], %w[settle crash], %w[index ok], %w[notify crash],
     %w[settle ok], %w[notify ok]].each { |j,r| program << ["once",j,[r]] }
    Dir.mktmpdir do |dir|
      model = {"jobs"=>jobs,"threads"=>[program]}
      w = RailsFormal::GenAudit.schedule(model,dir,5000).fetch("delivery_witness")
      assert_equal "proved",w.dig("certificate","status"),w.inspect
      assert_equal [73,73,0],w.dig("sqlite","exit_codes")
      assert_equal [1,1,1],w.dig("sqlite","effects").values_at(*jobs)
      assert_equal ["ack"]*3,w.dig("sqlite","queue").values_at(*jobs)
      assert_equal ["reproduced",6,3],w.dig("sqlite","active_job").values_at("status","attempts","job_ids")
      actual = w.fetch("observed_budgets").values_at(*jobs).map do |row|
        row.values_at("window","failures","deadline_steps")
      end
      assert_equal [[4,2,12],[5,1,10],[6,0,6]],actual
      proof = File.read(File.join(dir,w["certificate"]["file"]))
      assert_includes proof,"theorem jointContinuation"
      ["(0,3,2,9)","(0,4,1,8)","(0,4,2,11)"].each do |bad|
        changed = proof.sub("(0,4,2,12)",bad)
        refute_equal proof,changed
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"understated.lean",changed)["status"]
      end
    end
  end

  def test_multiple_active_jobs_preserve_identity_across_restart
    spec = {"jobs"=>%w[first second],"threads"=>[
      [["enqueue","first"],["enqueue","second"],["once","first",["crash"]],
       ["once","second",["ok"]],["once","first",["ok"]]]]}
    Dir.mktmpdir do |dir|
      w = RailsFormal::GenAudit.schedule(spec,dir,5000).fetch("delivery_witness")
      assert_equal "proved",w.dig("certificate","status"),w.inspect
      assert_equal [73,0],w.dig("sqlite","exit_codes")
      assert_equal [1,1],w.dig("sqlite","effects").values_at("first","second")
      assert_equal ["reproduced","test",3,2],w.dig("sqlite","active_job").values_at("status","adapter","attempts","job_ids")
      proof = File.read(File.join(dir,w["certificate"]["file"]))
      assert_includes proof,"theorem stableAck"
      assert_includes proof,"theorem jointContinuation"
      truncated = proof.sub("workerTicks start schedule","workerTicks start schedule.dropLast")
      refute_equal proof,truncated
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"incomplete.lean",truncated)["status"]
      assert_includes proof,"theorem endlessCrash"
      assert_includes proof,"theorem permanentDrop"
      assert_includes proof,"theorem ackRequiresSuccess"
      false_ack = proof.sub("(fun _ => .crash) (n+1) = (.pending,1)", "(fun _ => .crash) (n+1) = (.ack,1)")
      refute_equal proof,false_ack
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"false_ack.lean",false_ack)["status"]
    end
  end
end
