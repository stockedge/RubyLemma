require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenDbDeltaTest < Minitest::Test
  MODEL = {"db"=>{"a"=>100,"b"=>20},"db_operations"=>{
    "a"=>["UPDATE","accounts","balance","id",1],"b"=>["UPDATE","accounts","balance","id",2]},
    "threads"=>[[["begin"],["db_add","a",-7,1],["db_add","b",7,1],["commit"]]],
    "invariants"=>[[["a","b"],120]],"final"=>{"db"=>{"a"=>93,"b"=>27}}}
  SRC = <<~'RUBY'
    require "active_record"
    ActiveRecord::Base.establish_connection(adapter:"sqlite3",database:":memory:")
    ActiveRecord::Schema.define { create_table(:accounts) { |t| t.integer :balance,null:false } }
    class Account < ActiveRecord::Base; end
    Account.create!(balance:100)
    Account.create!(balance:20)
    RSpec.describe "transfer" do
      it do
        Account.transaction do
          Account.where(id:1).update_all("balance = balance - 7")
          Account.where(id:2).update_counters(balance:7)
        end
        expect(Account.order(:id).pluck(:balance)).to eq([93,27])
      end
    end
  RUBY
  def test_reject_other_statements
    parser = RailsFormal::GenDbDelta
    sql = 'UPDATE "accounts" SET "balance" = ("accounts"."balance" + 7) WHERE "accounts"."id" = ?'
    assert_equal parser.digest(7),parser.extract(sql,[2])["delta_digest"]
    [sql+" OR id=3",sql+"; DELETE FROM accounts",sql.sub("+ 7","* 7"),
     sql.sub("balance","other"),sql.sub(" + 7"," + ?"),sql.sub("WHERE","WHERE active AND")].each do |bad|
      assert_nil parser.extract(bad,[2]),bad
    end
    assert_nil parser.extract(sql,[2,3])
    assert_nil parser.extract(sql,["2"])
    assert_nil parser.extract(sql,-> { raise "not evaluated" })
  end

  def test_unbalanced_live_transfer
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      wrong = SRC.sub("balance:7","balance:8").sub("[93,27]","[93,28]")
      File.write(File.join(dir,"spec","bad_spec.rb"),wrong)
      doc,code = RailsFormal::GenRuntime.execute(dir,File.join(dir,"spec"),audit:true,db_deltas:true)
      assert_equal 0,code
      graph = RailsFormal::GenSchedule.new(MODEL)
      graph.explore
      assert_equal "mismatch",graph.project_jobs(doc)["status"]
    end
  end

  def test_snapshot_mismatch_with_identical_deltas
    spec = MODEL.merge("db_snapshots"=>true)
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      file = File.join(dir,"spec","transfer_spec.rb")
      graph = RailsFormal::GenSchedule.new(spec)
      assert_equal "checked",graph.explore["status"]
      wrong = SRC.sub("balance:100","balance:101").sub("[93,27]","[94,27]")
      trigger = SRC.sub("RSpec.describe",%q{Account.connection.execute("CREATE TRIGGER extra AFTER UPDATE ON accounts WHEN NEW.id = 2 BEGIN UPDATE accounts SET balance = balance + 1 WHERE id = 1; END")
RSpec.describe}).sub("[93,27]","[94,27]")
      [SRC,wrong,trigger].each_with_index do |src,i|
        File.write(file,src)
        doc,code = RailsFormal::GenRuntime.execute(dir,File.join(dir,"spec"),audit:true,db_deltas:true,db_snapshots:spec["db_operations"])
        assert_equal 0,code
        expected = i.zero? ? "compatible" : "mismatch"
        assert_equal expected,graph.project_jobs(doc)["status"]
        events = doc["events"].select { |e| e["snapshot_digest"] }
        assert_equal 2,events.size
        if i.zero?
          result = RailsFormal::GenAudit.schedule(spec,dir,5000,doc)
          assert_equal "proved",result.dig("certificate","status")
        end
        events.last.delete("snapshot_digest")
        assert_equal "unknown",graph.project_jobs(doc)["status"]
      end
    end
  end

  def test_snapshot_rollback
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      src = SRC.sub("update_counters(balance:7)","update_counters(balance:7); raise ActiveRecord::Rollback").sub("[93,27]","[100,20]")
      File.write(File.join(dir,"spec","rollback_spec.rb"),src)
      doc,code = RailsFormal::GenRuntime.execute(dir,File.join(dir,"spec"),audit:true,db_deltas:true,db_snapshots:MODEL["db_operations"])
      assert_equal 0,code
      steps = MODEL["threads"].first.take(3) + [["rollback"]]
      spec = MODEL.merge("db_snapshots"=>true,"threads"=>[steps],"final"=>{"db"=>MODEL["db"]})
      result = RailsFormal::GenAudit.schedule(spec,dir,5000,doc)
      assert_equal "compatible",result.dig("projection","status")
      assert_equal "proved",result.dig("certificate","status")
      assert_equal 1,doc["events"].filter_map { |e| e["snapshot_digest"] }.uniq.size
    end
  end

  def test_live_transfer



    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","transfer_spec.rb"),SRC)
      doc,code = RailsFormal::GenRuntime.execute(dir,File.join(dir,"spec"),audit:true,db_deltas:true)
      assert_equal 0,code
      result = RailsFormal::GenAudit.schedule(MODEL,dir,5000,doc)
      assert_equal "compatible",result.dig("projection","status"),result.inspect
      assert_equal "proved",result.dig("certificate","status")
      writes = doc["events"].select { |e| e["operation"] == "UPDATE" }
      assert_equal [1,1],writes.map { |e| e["affected_rows"] }
      graph = RailsFormal::GenSchedule.new(MODEL)
      graph.explore
      writes.last["delta_digest"] = RailsFormal::GenDbDelta.digest(8)
      assert_equal "mismatch",graph.project_jobs(doc)["status"]
      writes.last.delete("delta_digest")
      assert_equal "unknown",graph.project_jobs(doc)["status"]
    end
  end
end
