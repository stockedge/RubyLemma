require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenDbCountsTest < Minitest::Test
  def spec(counts)
    commands = [["begin"],["db_add","created",2],["db_add","removed",0],
                ["db_add","changed",2],["db_add","removed",1],["rollback"]]
    counts.each_with_index { |n,i| commands[i+1] << n }
    {"db"=>{"created"=>0,"removed"=>0,"changed"=>0},
      "db_operations"=>{"created"=>["INSERT","items"],"changed"=>["UPDATE","items"],"removed"=>["DELETE","items"]},
      "final"=>{"db"=>{"created"=>0,"removed"=>0,"changed"=>0}},"threads"=>[commands]}
  end

  def model(counts)
    RailsFormal::GenSchedule.new(spec(counts))
  end

  def test_batch_writes_and_rollback
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","batch_spec.rb"),<<~'RUBY')
        require "active_record"
        ActiveRecord::Base.establish_connection(adapter:"sqlite3",database:":memory:")
        ActiveRecord::Schema.define { create_table(:items) { |t| t.integer :amount } }
        class Item < ActiveRecord::Base; end
        RSpec.describe "batch" do
          it do
            Item.transaction do
              Item.insert_all!([{amount:1},{amount:2}])
              expect(Item.where(amount:3).delete_all).to eq(0)
              expect(Item.update_all(amount:4)).to eq(2)
              expect(Item.where(id:1).delete_all).to eq(1)
              expect(Item.count).to eq(1)
              raise ActiveRecord::Rollback
            end
            expect(Item.count).to eq(0)
          end
        end
      RUBY
      doc,code = RailsFormal::GenRuntime.execute(root,File.join(root,"spec"),audit:true)
      assert_equal 0,code
      writes = doc["events"].select { |e| e["table_digest"] }
      assert_equal [2,0,2,1],writes.map { |e| e["affected_rows"] }
      [[2,0,2,1],[2,1,2,1],[2,0,0,1]].each_with_index do |counts,i|
        graph = model(counts)
        assert_equal "checked",graph.explore["status"]
        assert_equal(i.zero? ? "compatible" : "mismatch",graph.project_jobs(doc)["status"])
      end
      report = RailsFormal::GenAudit.schedule(spec([2,0,2,1]),root,5000,doc)
      assert_equal "proved",report.dig("certificate","status")
      assert_equal "compatible",report.dig("projection","status")
      writes.last.delete("affected_rows")
      graph = model([2,0,2,1])
      graph.explore
      assert_equal "unknown",graph.project_jobs(doc)["status"]
      assert_raises(ArgumentError) { model([2,0]) }
      assert_raises(ArgumentError) { model([2,-1,2,2]) }
    end
  end
end
