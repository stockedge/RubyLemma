require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenDbProjectionTest < Minitest::Test
  SPEC = {"db"=>{"a"=>0,"b"=>0},"db_operations"=>{"a"=>["INSERT","credits"],"b"=>["INSERT","debits"]},
          "threads"=>[[["begin"],["db_add","a",1],["db_add","b",1],["commit"]]]}
  def execute
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","ledger_spec.rb"),<<~'RUBY')
        require "active_record"
        ActiveRecord::Base.establish_connection(adapter:"sqlite3",database:":memory:")
        ActiveRecord::Schema.define do
          create_table :credits
          create_table :debits
        end
        class Credit < ActiveRecord::Base; end
        class Debit < ActiveRecord::Base; end
        RSpec.describe "transaction" do
          it { expect { Credit.transaction { Credit.create!; Debit.create! } }.to change(Credit,:count).by(1).and change(Debit,:count).by(1) }
          it { expect { Credit.transaction { Credit.create!; Debit.create!; raise ActiveRecord::Rollback } }.to change(Credit,:count).by(0).and change(Debit,:count).by(0) }
          it { Credit.create!; Debit.create! }
          it { Credit.transaction { Credit.create!; Debit.transaction(requires_new:true) { Debit.create! } } }
          it do
            expect { Credit.transaction { Credit.create!; Debit.transaction(requires_new:true) {
              Debit.create!; raise ActiveRecord::Rollback } } }.to change(Credit,:count).by(1).and change(Debit,:count).by(0)
          end
          it do
            expect { Credit.transaction { Credit.create!; Debit.transaction(requires_new:true) {
              Debit.create! }; raise ActiveRecord::Rollback } }.to change(Credit,:count).by(0).and change(Debit,:count).by(0)
          end
        end
      RUBY

      doc,code = RailsFormal::GenRuntime.execute(root,File.join(root,"spec"),audit:true)
      assert_equal 0,code
      return doc
    end
  end

  def test_real_boundaries
    doc = execute
    model = RailsFormal::GenSchedule.new(SPEC)
    assert_equal "checked",model.explore["status"]
    docs = doc["examples"].keys.sort.map do |id|
      doc.merge("events"=>doc["events"].select { |e| e["example"] == id })
    end
    assert_equal %w[compatible mismatch mismatch unknown unknown unknown],docs.map { |d| model.project_jobs(d)["status"] }
    refute doc["events"].any? { |e| e.key?("sql") || e.key?("table") }
    partial = docs.first.merge("events"=>docs.first["events"].reject { |e| e["event"] == "transaction.active_record" })
    assert_equal "unknown",model.project_jobs(partial)["status"]
    swapped = Marshal.load(Marshal.dump(docs.first))
    writes = swapped["events"].select { |e| e["table_digest"] }
    assert_equal 2,writes.size
    writes[0]["table_digest"],writes[1]["table_digest"] = writes[1]["table_digest"],writes[0]["table_digest"]
    assert_equal "mismatch",model.project_jobs(swapped)["status"]
    writes[0]["connection"] = -1
    assert_equal "unknown",model.project_jobs(swapped)["status"]
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.schedule(SPEC,dir,5000,docs.first)
      assert_equal "proved",result.dig("certificate","status")
      assert_equal "compatible",result.dig("projection","status")
    end
  end
  def test_nested_transaction_projection
    doc = execute
    [["release","commit",1,1],["rollback_to","commit",1,0],["release","rollback",0,0]].each_with_index do |(inner,outer,a,b),i|
      id = doc["examples"].keys.sort.fetch(3+i)
      sample = doc.merge("events"=>doc["events"].select { |e| e["example"] == id })
      steps = [["begin"],["db_add","a",1],["savepoint"],["db_add","b",1],[inner],[outer]]
      spec = SPEC.merge("threads"=>[steps],"final"=>{"db"=>{"a"=>a,"b"=>b}})
      Dir.mktmpdir do |dir|
        result = RailsFormal::GenAudit.schedule(spec,dir,5000,sample)
        assert_equal "compatible",result.dig("projection","status"),result.inspect
        assert_equal "proved",result.dig("certificate","status")
      end
      broken = sample.merge("events"=>sample["events"].reject { |e| e["operation"] == "SAVEPOINT" })
      model = RailsFormal::GenSchedule.new(spec)
      model.explore
      assert_equal "unknown",model.project_jobs(broken)["status"]
      wrong_name = Marshal.load(Marshal.dump(sample))
      wrong_name["events"].find { |e| e["operation"] == "SAVEPOINT" }["savepoint_digest"] = "wrong"
      assert_equal "unknown",model.project_jobs(wrong_name)["status"]
    end
  end

  def test_nested_outbox_and_invalid_ownership
    steps = [["begin"],["savepoint"],["savepoint"],["enqueue","x"],["release"],["rollback_to"],
             ["enqueue","x"],["commit"],["once","x",["ok"]]]
    assert_equal "checked",RailsFormal::GenSchedule.new({"threads"=>[steps],"jobs"=>["x"]}).explore["status"]
    cross = RailsFormal::GenSchedule.new({"threads"=>[[["begin"],["savepoint"],["release"],["commit"]],[["rollback_to"]]]})
    assert_equal "savepoint ownership",cross.explore["reason"]
    [[["release"]],[["begin"],["savepoint"],["commit"]],[["rollback_to"]]].each do |bad|
      assert_equal "unknown",RailsFormal::GenSchedule.new({"threads"=>[bad]}).explore["status"]
    end
  end

  def test_joint_projection_requires_one_path_for_both_streams
    root = File.expand_path("fixtures/gen_extended/compound",__dir__)
    doc,code = RailsFormal::GenRuntime.execute(root,File.join(root,"spec"),audit:true)
    assert_equal 0,code
    id = doc["examples"].keys.sort.first
    doc["events"].select! { |e| e["example"] == id }
    spec = SPEC.merge("jobs"=>["post"],"job_classes"=>{"post"=>"PostJob"},
      "db_operations"=>{"a"=>["INSERT","receipts"],"b"=>["INSERT","entries"]})
    jobs = [["enqueue","post"],["once","post",["ok"]]]
    writes = [["begin"],["db_add","a",1],["commit"],["begin"],["db_add","b",1],["commit"]]
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.schedule(spec.merge("threads"=>[jobs+writes]),dir,5000,doc)
      assert_equal "compatible",result.dig("projection","status")
      assert_equal "proved",result.dig("certificate","status")
      strict = RailsFormal::GenAudit.schedule(spec.merge("job_outcomes"=>true,"threads"=>[jobs+writes]),dir,5000,doc)
      assert_equal "compatible",strict.dig("projection","status")
      assert_equal "proved",strict.dig("certificate","status")
      reversed = RailsFormal::GenSchedule.new(spec.merge("threads"=>[writes+jobs]))
      assert_equal "checked",reversed.explore["status"]
      assert_equal "mismatch",reversed.project_jobs(doc)["status"]
    end
  end
end
