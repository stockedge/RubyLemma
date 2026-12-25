require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenOutboxPayloadTest < Minitest::Test
  SPEC = {"publication"=>"outbox","outbox_table"=>["mailbox","uid","body"],
    "jobs"=>["send"],"job_classes"=>{"send"=>"Dispatch"},"job_outcomes"=>true,"job_delivery"=>true,
    "db"=>{"m"=>0},"db_operations"=>{"m"=>["INSERT","mailbox"]},
    "threads"=>[[["begin"],["db_add","m",1],["enqueue","send"],["commit"],
                 ["publish","send",["ok"]],["once","send",["ok"]]]]}
  def test_worker_reads_committed_payload
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","dispatch_spec.rb"),<<~'RUBY')
        require "active_record"
        require "active_job"
        path = File.join(__dir__,"worker.sqlite3")
        ActiveRecord::Base.establish_connection(adapter:"sqlite3",database:path)
        db = ActiveRecord::Base.connection
        db.execute("CREATE TABLE mailbox(uid TEXT PRIMARY KEY,body TEXT NOT NULL)")
        ActiveJob::Base.include ActiveJob::EnqueueAfterTransactionCommit
        ActiveJob::Base.queue_adapter = :test
        class Dispatch < ActiveJob::Base
          self.enqueue_after_transaction_commit = true
          def perform(value); end
        end
        RSpec.describe Dispatch do
          [:valid,:changed,:skip,:wrong_file,:mutated,:ambiguous,:repeat].each do |mode|
            it do
              job = Dispatch.new("private-value")
              data = job.serialize
              data["arguments"] = ["changed"] if mode == :changed
              body = JSON.generate(data)
              body = body.sub('"arguments":','"arguments":[],"arguments":') if mode == :ambiguous
              ActiveRecord::Base.transaction do
                db.execute("INSERT INTO mailbox VALUES (#{db.quote(job.job_id)},#{db.quote(body)})")
                job.enqueue
              end
              queued = Dispatch.queue_adapter.enqueued_jobs.shift
              worker = mode == :wrong_file ? path + ".copy" : path
              if mode == :wrong_file
                SQLite3::Database.open(worker) do |copy|
                  copy.execute("CREATE TABLE mailbox(uid TEXT,body TEXT)")
                  copy.execute("INSERT INTO mailbox VALUES (?,?)",[job.job_id,body])
                end
              end
              if mode == :skip
                ActiveJob::Base.execute(queued)
              else
                SQLite3::Database.open(worker,readonly:true) do |reader|
                  text = reader.get_first_value("SELECT body FROM main.mailbox WHERE uid = ?",[job.job_id])
                  reader.get_first_value("SELECT body FROM main.mailbox WHERE uid = ?",[job.job_id]) if mode == :repeat
                  restored = JSON.parse(text)
                  restored["priority"] = 71 if mode == :mutated
                  ActiveJob::Base.execute(restored)
                end
              end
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
      assert_equal %w[compatible mismatch unknown mismatch mismatch unknown unknown],samples.map { |d| graph.project_jobs(d)["status"] }
      read = samples.first["events"].find { |e| e["event"] == "outbox_read" }
      assert read
      late = (samples.first["events"] - [read]) + [read]
      assert_equal "unknown",graph.project_jobs(samples.first.merge("events"=>late))["status"]
      result = RailsFormal::GenAudit.schedule(SPEC,root,5000,samples.first)
      assert_equal "proved",result.dig("certificate","status")
      assert_equal "sqlite_payload_read",result.dig("projection","delivery")
      refute_includes JSON.generate(doc["events"].select { |e| e["event"] == "outbox_read" }),"private-value"
    end
  end
end
