require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenOutboxEvidenceTest < Minitest::Test
  SPEC = {"publication"=>"outbox","outbox_table"=>["messages","event_id"],
    "jobs"=>["send"],"job_classes"=>{"send"=>"Dispatch"},"job_outcomes"=>true,"job_delivery"=>true,
    "db"=>{"m"=>0},"db_operations"=>{"m"=>["INSERT","messages"]},
    "threads"=>[[["begin"],["db_add","m",1],["enqueue","send"],["commit"],
                 ["publish","send",["ok"]],["once","send",["ok"]]]]}
  def test_reopened_sqlite_rows
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","dispatch_spec.rb"),<<~'RUBY')
        require "active_record"
        require "active_job"
        ActiveRecord::Base.establish_connection(adapter:"sqlite3",database:File.join(__dir__,"jobs.sqlite3"))
        db = ActiveRecord::Base.connection
        db.execute("CREATE TABLE messages(event_id TEXT)")
        db.execute("INSERT INTO messages VALUES ('already-present')")
        ActiveJob::Base.include ActiveJob::EnqueueAfterTransactionCommit
        ActiveJob::Base.queue_adapter = :test
        class Dispatch < ActiveJob::Base
          self.enqueue_after_transaction_commit = true
          def perform; end
        end
        RSpec.describe Dispatch do
          [:valid,:wrong,:stale,:duplicate,:shadow].each do |mode|
            it do
              db.raw_connection.execute("CREATE TEMP TABLE messages(event_id TEXT)") if mode == :shadow
              job = Dispatch.new
              job.job_id = "already-present" if mode == :stale
              value = db.quote(mode == :wrong ? "wrong-id" : job.job_id)
              ActiveRecord::Base.transaction do
                db.execute("INSERT INTO messages VALUES (#{value})" + (mode == :duplicate ? ",(#{value})" : ""))
                job.enqueue
              end
              ActiveJob::Base.execute(Dispatch.queue_adapter.enqueued_jobs.shift)
            ensure
              db.raw_connection.execute("DROP TABLE IF EXISTS temp.messages") if mode == :shadow
            end
          end
        end
      RUBY
      doc,code = RailsFormal::GenRuntime.execute(root,File.join(root,"spec"),audit:true,job_delivery:true,
        outbox_table:SPEC["outbox_table"])
      assert_equal 0,code
      graph = RailsFormal::GenSchedule.new(SPEC)
      assert_equal "checked",graph.explore["status"]
      samples = doc["examples"].keys.sort.map { |id| doc.merge("events"=>doc["events"].select { |e| e["example"] == id }) }
      assert_equal %w[compatible mismatch mismatch mismatch mismatch],samples.map { |d| graph.project_jobs(d)["status"] }
      result = RailsFormal::GenAudit.schedule(SPEC,root,5000,samples.first)
      assert_equal "proved",result.dig("certificate","status")
      assert_includes result.dig("projection","examples",0,"observations"),["commit","outbox","send"]
      broken = Marshal.load(Marshal.dump(samples.first))
      broken["events"].find { |e| e["event"] == "transaction.active_record" }["outbox_rows"] = [nil]
      assert_equal "unknown",graph.project_jobs(broken)["status"]
      samples.first["events"].each { |e| e.delete("outbox_rows") }
      assert_equal "unknown",graph.project_jobs(samples.first)["status"]
      refute_includes JSON.generate(doc["events"].select { |e| e["kind"] == "notification" }),"already-present"
      assert_raises(ArgumentError) { RailsFormal::GenSchedule.new(SPEC.merge("outbox_table"=>["messages","bad;sql"])) }
    end
  end
end
