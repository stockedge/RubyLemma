require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_db_trace"
require_relative "../lib/rails_formal/yarv_observation"

class YarvDbHistoryTest < Minitest::Test
  MAPPING = {"balance"=>["UPDATE","accounts","amount","id",8]}.freeze
  def setup
    @rows = [4,7,4].each_with_index.map do |x,i|
      {"example"=>"one","event"=>i,"accessor"=>"balance","actual"=>x,"expected"=>x,"polarity"=>"to"}
    end
    @events = [
      {"op"=>"observe","event"=>0,"state"=>[4]},
      {"op"=>"BEGIN","state"=>[4]},
      {"op"=>"UPDATE","state"=>[7]},
      {"op"=>"observe","event"=>1,"state"=>[7]},
      {"op"=>"ROLLBACK","state"=>[4]},
      {"op"=>"observe","event"=>2,"state"=>[4]}
    ]
    @doc = {"examples"=>{"one"=>"passed"},"db_errors"=>[],"traces"=>{"one"=>@events}}
  end

  def history
    RailsFormal::YarvDbHistory.proof(@rows,@doc,MAPPING)
  end

  def status
    Dir.mktmpdir do |dir|
      source = RailsFormal::YarvObservation.proof(@rows) + history
      RailsFormal::GenAudit.verify(dir,"test.lean",source)["status"]
    end
  end

  def test_delta_certificate_uses_both_write_and_rollback
    require_relative "../lib/rails_formal/yarv_observed_laws"
    model = RailsFormal::YarvObservedLaws.new
    pairs = model.send(:transitions,@rows,MAPPING)
    bounds = {"balance"=>{"lower"=>4,"upper"=>7,"step"=>3},
              "delta:balance"=>{"lower"=>-3,"upper"=>3,"step"=>6}}
    Dir.mktmpdir do |dir|
      check = lambda do
        source = RailsFormal::YarvObservation.proof(@rows) + history +
          model.send(:laws,@rows,bounds) + model.send(:delta_laws,pairs,bounds)
        RailsFormal::GenAudit.verify(dir,"test.lean",source)["status"]
      end
      assert_equal "proved",check.call
      bounds["delta:balance"]["lower"] = 3
      assert_equal "unknown",check.call
    end
  end

  def test_rollback_and_commit
    assert_equal "proved",status
    @events[4]["op"] = "COMMIT"
    assert_equal "unknown",status
    @events[4]["op"] = "ROLLBACK"
    @events[4]["state"] = [7]
    assert_equal "unknown",status
  end

  def test_wrong_cell_value_even_if_comparison_passes
    @rows[1].merge!("expected"=>6,"actual"=>6)
    assert_equal "unknown",status
  end

  def test_rejects_reordering_and_cross_example_binding
    @events[3]["event"] = 0
    assert_raises(ArgumentError) { history }
    @events[3]["event"] = 1
    @rows[1]["example"] = "two"
    assert_raises(ArgumentError) { history }
  end

  def test_requires_complete_instrumentation_and_valid_targets
    @doc["db_errors"] << "unhandled transaction"
    assert_raises(ArgumentError) { history }
    assert_raises(ArgumentError) { RailsFormal::YarvDbHistory.validate({"bad"=>["UPDATE","t;", "col","id",1]}) }
  end

  def test_live_sqlite_rollback
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","balance_spec.rb"),<<~SPEC)
        require "active_record"
        ActiveRecord::Base.establish_connection(adapter:"sqlite3",database:":memory:")
        ActiveRecord::Base.connection.create_table(:accounts) { |t| t.integer :amount }
        class Account < ActiveRecord::Base; end
        RSpec.describe "account" do
          def balance
            Account.find(8).amount
          end
          it "undoes the update" do
            Account.create!(id:8,amount:4)
            expect(balance).to eq(4)
            Account.transaction do
              Account.find(8).update!(amount:7)
              expect(balance).to eq(7)
              raise ActiveRecord::Rollback
            end
            expect(balance).to eq(4)
          end
        end
      SPEC
      r = RailsFormal::YarvObservation.analyze(root:root,dir:root,mapping:MAPPING)
      assert_equal "observed",r["status"],r.inspect
      events = r["traces"].values.first
      assert_equal [[4],[7],[4]],events.select { |e| e["op"] == "observe" }.map { |e| e["state"] }
      assert_equal [4],events.find { |e| e["op"] == "ROLLBACK" }["state"]
    end
  end

  def test_named_savepoints_and_duplicate_names
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","nested_spec.rb"),<<~SPEC)
        require "active_record"
        ActiveRecord::Base.establish_connection(adapter:"sqlite3",database:":memory:")
        db = ActiveRecord::Base.connection
        db.execute("CREATE TABLE accounts(id INTEGER PRIMARY KEY, amount INTEGER)")
        db.execute("INSERT INTO accounts VALUES(8,1)")
        RSpec.describe "nested" do
          def balance
            ActiveRecord::Base.connection.select_value("SELECT amount FROM accounts WHERE id=8")
          end
          it "restores the newest frame, retains it, then exposes the older one" do
            db.execute("SAVEPOINT first")
            db.execute("UPDATE accounts SET amount=2")
            db.execute("SAVEPOINT FIRST")
            db.execute("UPDATE accounts SET amount=3")
            db.execute("SAVEPOINT deeper")
            db.execute("UPDATE accounts SET amount=4")
            db.execute("ROLLBACK TO first")
            expect(balance).to eq(2)
            db.execute("UPDATE accounts SET amount=5")
            db.execute("ROLLBACK TO SAVEPOINT first")
            expect(balance).to eq(2)
            db.execute("RELEASE first")
            db.execute("ROLLBACK TO first")
            expect(balance).to eq(1)
            db.execute("RELEASE first")
          end
        end
      SPEC
      r = RailsFormal::YarvObservation.analyze(root:root,dir:root,mapping:MAPPING)
      assert_equal "observed",r["status"],r.inspect
      trace = r["traces"].values.first
      rollbacks = trace.select { |e| e["op"] == "ROLLBACK_TO" }
      assert_equal [[2],[2],[1]],rollbacks.map { |e| e["state"] }
      @doc = r.merge("db_errors"=>[])
      @rows = r["events"]
      rollbacks[1]["savepoint"] = "deeper"
      assert_equal "unknown",status
      rollbacks[1]["savepoint"] = "first"
      trace.pop
      assert_equal "unknown",status
    end
  end

  def test_savepoint_parser
    parser = RailsFormal::YarvDbTrace
    assert_equal ["ROLLBACK_TO","alpha"],parser.operation('ROLLBACK TRANSACTION TO SAVEPOINT "Alpha";')
    assert_equal ["RELEASE","alpha"],parser.operation("release savepoint Alpha")
    ["ROLLBACK TO", "SAVEPOINT a; DELETE FROM accounts", "ROLLBACK TO 'bad name'"].each do |sql|
      assert_raises(ArgumentError) { parser.operation(sql) }
    end
  end
end
