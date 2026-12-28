require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_observation"
require_relative "../lib/rails_formal/yarv_db_trace"

class YarvDbIsolationTest < Minitest::Test
  MAP = {"balance"=>["UPDATE","accounts","amount","id",8]}.freeze
  PREAMBLE = <<~'SPEC'
    require "active_record"
    class ReaderBase < ActiveRecord::Base
      self.abstract_class = true
      establish_connection adapter:"sqlite3",database:File.expand_path("balance.sqlite3")
    end
    class WriterBase < ActiveRecord::Base
      self.abstract_class = true
      establish_connection adapter:"sqlite3",database:File.expand_path("balance.sqlite3")
    end
    RSpec.describe "snapshot isolation" do
      before(:all) do
        db = WriterBase.connection
        db.execute("PRAGMA journal_mode=WAL")
        db.execute("CREATE TABLE accounts(id INTEGER PRIMARY KEY, amount INTEGER)")
        db.execute("INSERT INTO accounts VALUES(8,1)")
        ReaderBase.connection.execute("PRAGMA journal_mode=WAL")
      end
      def balance
        ReaderBase.connection.select_value("SELECT amount FROM accounts WHERE id=8")
      end
      it "isolates dirty writes and retains the old read view until commit" do
        reader, writer = ReaderBase.connection, WriterBase.connection
  SPEC

  def scenario(steps)
    PREAMBLE + steps + "  end\nend\n"
  end

  def test_wal_and_inconsistent_histories
    spec = scenario(<<~STEPS)
      writer.execute("BEGIN")
      writer.execute("UPDATE accounts SET amount=2")
      expect(balance).to eq(1)
      reader.execute("BEGIN DEFERRED")
      expect(balance).to eq(1)
      writer.execute("COMMIT")
      expect(balance).to eq(1)
      reader.execute("COMMIT")
      expect(balance).to eq(2)
      writer.execute("BEGIN")
      writer.execute("UPDATE accounts SET amount=3")
      writer.execute("ROLLBACK")
      expect(balance).to eq(2)
    STEPS
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","wal_spec.rb"),spec)
      report = RailsFormal::YarvObservation.analyze(root:root,dir:root,mapping:MAP)
      assert_equal "observed", report["status"], report["reason"] || report["issues"].inspect
      assert_equal "unknown", report["project_proof"]
      assert_equal [1,1,1,2,2], report["events"].map { |e| e["actual"] }
      assert_equal [0,1], report["traces"].values.first.map { |e| e["connection"] }.uniq
      reject = lambda do |&mutation|
        doc = Marshal.load(Marshal.dump(report)).merge("db_errors"=>[])
        rows = doc["events"]
        mutation.call(doc["traces"].values.first,rows)
        source = RailsFormal::YarvObservation.proof(rows) + RailsFormal::YarvDbHistory.proof(rows,doc,MAP)
        assert_equal "unknown", RailsFormal::GenAudit.verify(root,"mutated.lean",source)["status"]
      end
      reject.call do |events,rows|
        events.find { |e| e["event"] == 0 }["state"] = [2]
        rows.first["actual"] = rows.first["expected"] = 2
      end
      reject.call { |events| events.insert(events.index { |e| e["event"] == 0 },{"connection"=>1,"worker"=>0,"op"=>"UPDATE","state"=>[3]}) }
      reject.call do |events|
        index = events.index { |e| e["op"] == "COMMIT" && e["connection"] == 1 }
        events.insert(index,{"connection"=>1,"worker"=>0,"op"=>"UPDATE","state"=>[1]})
      end
      reject.call { |events| events.find { |e| e["op"] == "COMMIT" }["state"] = [1] }
      assert_raises(ArgumentError) { reject.call { |events| events.first.delete("connection") } }
      assert_raises(ArgumentError) { reject.call { |events| events.first["connection"] = 3 } }
    end
  end

  def test_first_table_access_determines_snapshot
    spec = scenario(<<~STEPS)
      reader.execute("BEGIN DEFERRED")
      reader.select_value("SELECT 1")
      writer.execute("UPDATE accounts SET amount=2")
      expect(balance).to eq(2)
      writer.execute("UPDATE accounts SET amount=4")
      expect(balance).to eq(2)
      reader.execute("COMMIT")
      expect(balance).to eq(4)
      reader.execute("BEGIN")
      writer.execute("UPDATE accounts SET amount=5")
      reader.execute("ROLLBACK")
      expect(balance).to eq(5)
    STEPS
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","deferred_spec.rb"),spec)
      report = RailsFormal::YarvObservation.analyze(root:root,dir:root,mapping:MAP)
      assert_equal "observed",report["status"],report["issues"].inspect
      assert_equal [2,2,4,5],report["events"].map { |e| e["actual"] }
      trace = report["traces"].values.first
      assert_equal %w[DEFER UPDATE ACQUIRE observe UPDATE observe COMMIT observe DEFER UPDATE EMPTY_ROLLBACK observe],
        trace.map { |e| e["op"] }
      assert_equal [],trace.first["state"]
      assert_equal [2],trace[2]["state"]
      [->(t) { t.delete_at(2) }, ->(t) { t[2]["state"] = [1] },
       ->(t) { t.delete_at(10) }, ->(t) { t[2]["connection"] = 1 }].each do |change|
        doc = Marshal.load(Marshal.dump(report)).merge("db_errors"=>[])
        change.call(doc["traces"].values.first)
        rows = doc["events"]
        code = RailsFormal::YarvObservation.proof(rows) + RailsFormal::YarvDbHistory.proof(rows,doc,MAP)
        assert_equal "unknown",RailsFormal::GenAudit.verify(root,"changed.lean",code)["status"]
      end
    end
  end

  def test_pending_savepoints_before_first_table_read
    spec = scenario(<<~STEPS)
      reader.execute("BEGIN DEFERRED")
      reader.execute("SAVEPOINT first")
      reader.execute("SAVEPOINT first")
      reader.execute("SAVEPOINT deeper")
      reader.execute("ROLLBACK TO first")
      reader.execute("RELEASE first")
      writer.execute("UPDATE accounts SET amount=2")
      expect(balance).to eq(2)
      writer.execute("UPDATE accounts SET amount=4")
      reader.execute("ROLLBACK TO first")
      expect(balance).to eq(2)
      reader.execute("RELEASE first")
      reader.execute("COMMIT")
      expect(balance).to eq(4)
      reader.execute("SAVEPOINT outermost")
      reader.execute("SAVEPOINT inner_one")
      reader.execute("RELEASE inner_one")
      writer.execute("UPDATE accounts SET amount=6")
      expect(balance).to eq(6)
      writer.execute("UPDATE accounts SET amount=8")
      reader.execute("RELEASE outermost")
      expect(balance).to eq(8)
      reader.execute("SAVEPOINT unused")
      reader.execute("RELEASE unused")
      expect(balance).to eq(8)
    STEPS
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","save_spec.rb"),spec)
      report = RailsFormal::YarvObservation.analyze(root:root,dir:root,mapping:MAP)
      assert_equal "observed",report["status"],report["issues"].inspect
      assert_equal [2,2,4,6,8,8],report["events"].map { |e| e["actual"] }
      trace = report["traces"].values.first
      assert_equal [[2],[6]],trace.select { |e| e["op"] == "ACQUIRE" }.map { |e| e["state"] }
      assert_equal %w[DEFER DEFER_SAVEPOINT DEFER_SAVEPOINT DEFER_SAVEPOINT DEFER_ROLLBACK_TO DEFER_RELEASE],
        trace.take(6).map { |e| e["op"] }
      assert trace.take(6).all? { |e| e["state"].empty? }
      [
        ->(t) { t.fetch(4)["savepoint"] = "absent" },
        ->(t) { t.fetch(5)["savepoint"] = "deeper" },
        ->(t) { t.fetch(2)["state"] = [1] },
        ->(t) { t.fetch(4)["op"] = "DEFER_RELEASE" },
        ->(t) { t.delete(t.reverse.find { |e| e["op"] == "DEFER_RELEASE" }) }
      ].each do |change|
        doc = Marshal.load(Marshal.dump(report)).merge("db_errors"=>[])
        change.call(doc["traces"].values.first)
        rows = doc["events"]
        code = RailsFormal::YarvObservation.proof(rows) + RailsFormal::YarvDbHistory.proof(rows,doc,MAP)
        assert_equal "unknown",RailsFormal::GenAudit.verify(root,"changed.lean",code)["status"]
      end
    end
  end

  def test_threaded_transaction_and_nested_expectation
    spec = scenario(<<~'STEPS')
      expect(balance).to eq(1)
      ready, resume = Queue.new, Queue.new
      worker = Thread.new(2) do |amount|
        WriterBase.connection_pool.with_connection do |db|
          db.execute("BEGIN")
          db.execute("UPDATE accounts SET amount=#{amount}")
          ready << true
          resume.pop
          db.execute("COMMIT")
        end
        Thread.start { expect(balance).to eq(2) }.value
      end
      begin
        raise "timeout" unless ready.pop(timeout: 10)
        expect(balance).to eq(1)
      ensure
        resume << true
        worker.value
      end
      expect(balance).to eq(2)
    STEPS
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","worker_spec.rb"),spec)
      report = RailsFormal::YarvObservation.analyze(root:root,dir:root,mapping:MAP)
      assert_equal "observed",report["status"],report.inspect
      rows = report["events"]
      assert_equal [[1,0],[1,0],[2,2],[2,0]],rows.map { |e| e.values_at("actual","worker") }
      trace = report["traces"].values.first
      assert_equal %w[observe DEFER ACQUIRE UPDATE observe COMMIT observe observe],trace.map { |e| e["op"] }
      assert_equal [0,1,1,1,0,1,2,0],trace.map { |e| e["worker"] }
      doc = report.merge("db_errors"=>[])
      child = trace.find { |e| e["worker"] == 2 }
      child["worker"] = 0
      code = RailsFormal::YarvObservation.proof(rows) + RailsFormal::YarvDbHistory.proof(rows,doc,MAP)
      assert_equal "unknown",RailsFormal::GenAudit.verify(root,"wrong_worker.lean",code)["status"]
      trace.first.delete("worker")
      assert_raises(ArgumentError) { RailsFormal::YarvDbHistory.proof(rows,doc,MAP) }
    end
  end

  def test_overlapping_read_and_write_require_prior_snapshot
    spec = scenario(<<~'STEPS')
      ready, resume = Queue.new, Queue.new
      reader.execute("BEGIN DEFERRED")
      expect(balance).to eq(1)
      reader.raw_connection.create_function("pause_read",1) do |fn,value|
        ready << true
        raise "timeout" unless resume.pop(timeout: 15)
        fn.result = value
      end
      worker = Thread.new do
        begin
          raise "timeout" unless ready.pop(timeout: 15)
          WriterBase.connection_pool.with_connection do |db|
            db.execute("UPDATE accounts SET amount=2")
          end
        ensure
          resume << true
        end
      end
      value = reader.select_value("SELECT pause_read(amount) FROM accounts WHERE id=8")
      worker.value
      raise "dirty read" unless value == 1
      expect(balance).to eq(1)
      reader.execute("COMMIT")
      expect(balance).to eq(2)
    STEPS
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","overlap_spec.rb"),spec)
      report = RailsFormal::YarvObservation.analyze(root:root,dir:root,mapping:MAP)
      assert_equal "observed",report["status"],report["reason"]
      assert_equal [1,1,2],report["events"].map { |e| e["actual"] }
      reader,writer = report.fetch("intervals").values.first
      assert reader["start"] < writer["start"] && writer["stop"] < reader["stop"]
      assert_equal [true,false],[reader["read"],writer["read"]]
      refute_equal reader["connection"],writer["connection"]
      [
        ->(a,b) { a["start"] = 0 },
        ->(a,b) { b["read"] = true },
        ->(a,b) { b["stop"] = 0 },
        ->(a,b) { b["fiber"] = a["fiber"] },
        ->(a,b) { a["connection"] = b["connection"] }
      ].each do |change|
        doc = Marshal.load(Marshal.dump(report)).merge("db_errors"=>[])
        change.call(*doc["intervals"].values.first)
        rows = doc["events"]
        code = RailsFormal::YarvObservation.proof(rows) + RailsFormal::YarvDbHistory.proof(rows,doc,MAP)
        assert_equal "unknown",RailsFormal::GenAudit.verify(root,"invalid_interval.lean",code)["status"]
      end
      doc = report.merge("db_errors"=>[],"intervals"=>{})
      assert_raises(ArgumentError) { RailsFormal::YarvDbHistory.proof(report["events"],doc,MAP) }
    end
  end

  def test_unfinished_worker_invalidates_example
    spec = scenario(<<~'STEPS')
      $gate = Queue.new
      $late = Thread.fork { $gate.pop }
      expect(balance).to eq(1)
    STEPS
    spec << "RSpec.configure { |c| c.after(:suite) { $gate << true; $late.value } }\n"
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","late_spec.rb"),spec)
      doc,exit_code = RailsFormal::GenRuntime.execute(root,"spec",observe_eq:true,db_snapshots:MAP)
      assert_equal 0,exit_code
      assert doc.fetch("db_errors").any? { |error| error.include?("unfinished worker") }
      assert_raises(ArgumentError) { RailsFormal::YarvDbHistory.proof(doc["events"],doc,MAP) }
    end
  end

  def test_ambiguous_intervals_and_unattributed_sql
    errors = []
    tracker = Class.new(RailsFormal::YarvDbWorkers) { attr_accessor :current }.new(errors)
    tracker.begin_example("one")
    tracker.current = "one"
    first,second = {},{}
    tracker.enter(first)
    tracker.enter(second)
    tracker.leave(second)
    assert_empty errors
    Thread.new { tracker.enter(second); tracker.leave(second) }.value
    tracker.leave(first)
    tracker.current = nil
    tracker.enter({})
    tracker.end_example("one")
    tracker.current = "one"
    tracker.enter({})
    assert_equal ["overlapping SQL for one","unattributed or late SQL","unattributed or late SQL"],errors
  end

  def test_distinct_memory_databases_cannot_share_history

    require "sqlite3"
    trace = RailsFormal::YarvDbTrace.new(MAP)
    databases = Array.new(2) { SQLite3::Database.new(":memory:") }
    adapters = databases.map do |db|
      db.execute("CREATE TABLE accounts(id INTEGER PRIMARY KEY, amount INTEGER)")
      Object.new.tap { |a| a.instance_variable_set(:@raw_connection,db) }
    end
    trace.record("example",adapters.first,"BEGIN")
    assert_raises(ArgumentError) { trace.record("example",adapters.last,"BEGIN") }
  ensure
    databases&.each(&:close)
  end
end
