require "minitest/autorun"
require "tmpdir"
require "sqlite3"
require_relative "../lib/rails_formal/gen_audit"

class GenRecoveryTest < Minitest::Test
  def model(mode)
    {"publication"=>mode,"jobs"=>["msg"],"db"=>{"balance"=>10},"final"=>{"db"=>{"balance"=>17}},
     "threads"=>[[["begin"],["db_add","balance",7],["enqueue","msg"],["commit"]],
                 [["publish","msg",%w[crash ok]],["publish","msg",["ok"]]],
                 [["once","msg",%w[crash ok]],["once","msg",["ok"]]]]}
  end

  def test_recovery_constraints
    no_recovery = model("outbox")
    no_recovery["threads"][1].pop
    assert_equal "deadlock",RailsFormal::GenSchedule.new(no_recovery).explore["reason"]
    unsafe = model("outbox")
    unsafe["threads"][2].each { |cmd| cmd[0] = "attempt" }
    assert_equal "duplicate_effect",RailsFormal::GenSchedule.new(unsafe).explore["reason"]
    assert_raises(ArgumentError) { RailsFormal::GenSchedule.new(model("unknown")) }
    assert_raises(ArgumentError) { RailsFormal::GenSchedule.new(model("outbox").except("publication")) }
  end

  def test_process_exit_and_restart
    Dir.mktmpdir do |dir|
      file = File.join(dir,"ledger.sqlite3")
      script = File.join(dir,"worker.rb")
      File.write(script,<<~'RUBY')
        require "sqlite3"
        db = SQLite3::Database.new(ARGV.first)
        case ARGV.last
        when "outbox","callback"
          db.execute_batch("CREATE TABLE account(n INTEGER); INSERT INTO account VALUES (10);
            CREATE TABLE outbox(id TEXT PRIMARY KEY, ack INTEGER DEFAULT 0);
            CREATE TABLE effects(id TEXT PRIMARY KEY);")
          db.transaction do
            db.execute("UPDATE account SET n=n+7")
            db.execute("INSERT INTO outbox(id) VALUES ('msg')") if ARGV.last == "outbox"
          end
          exit! 71
        else
          db.execute("SELECT id FROM outbox WHERE ack=0").each do |id,|
            db.execute("INSERT OR IGNORE INTO effects VALUES (?)",[id])
            exit! 72 if ARGV.last == "effect"
            db.execute("UPDATE outbox SET ack=1 WHERE id=?",[id])
          end
        end
      RUBY
      run = lambda do |phase,code|
        system(RbConfig.ruby,script,file,phase)
        assert_equal code,$?.exitstatus
      end
      snapshot = lambda do
        SQLite3::Database.open(file) do |db|
          db.get_first_row("SELECT n,(SELECT COUNT(*) FROM outbox WHERE ack=0),(SELECT COUNT(*) FROM effects) FROM account")
        end
      end
      run.call("callback",71)
      run.call("recover",0)
      assert_equal [17,0,0],snapshot.call
      file = File.join(dir,"durable.sqlite3")
      run.call("outbox",71)
      assert_equal [17,1,0],snapshot.call
      run.call("effect",72)
      assert_equal [17,1,1],snapshot.call
      run.call("recover",0)
      assert_equal [17,0,1],snapshot.call
      failed = RailsFormal::GenSchedule.new(model("callback")).explore
      assert_equal "lost_job",failed["reason"]
      assert_equal 17,failed["state"]["db"]["balance"]
      result = RailsFormal::GenAudit.schedule(model("outbox"),dir,5000,nil)
      assert_equal "checked",result["status"],result.inspect
      assert_equal "proved",result.dig("certificate","status")
    end
  end
end
