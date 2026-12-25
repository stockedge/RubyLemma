require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenWorkerProcessTest < Minitest::Test
  SPEC = {"publication"=>"outbox","outbox_table"=>["mailbox","uid","body"],"worker_process"=>true,
    "jobs"=>["send"],"job_classes"=>{"send"=>"Dispatch"},"job_outcomes"=>true,"job_delivery"=>true,
    "db"=>{"m"=>0},"db_operations"=>{"m"=>["INSERT","mailbox"]},
    "threads"=>[[["begin"],["db_add","m",1],["enqueue","send"],["commit"],
                 ["publish","send",["ok"]],["once","send",["ok"]]]]}
  def test_child_worker
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"worker.rb"),<<~'RUBY')
        require "active_job"
        require "sqlite3"
        class Dispatch < ActiveJob::Base
          def perform(value); raise unless value == "work"; end
        end
        path,id,mode = ARGV
        SQLite3::Database.open(path,readonly:true) do |reader|
          data = JSON.parse(reader.get_first_value("SELECT body FROM main.mailbox WHERE uid = ?",[id]))
          data["priority"] = 4 if mode == "changed"
          ActiveJob::Base.execute(data)
        end
        exit 9 if mode == "failure"
        exit! 71 if mode == "crash"
        exit! 0 if mode == "missing"
      RUBY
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
          %w[valid changed crash missing failure].each do |mode|
            it do
              job = Dispatch.new("work")
              body = JSON.generate(job.serialize)
              ActiveRecord::Base.transaction do
                db.execute("INSERT INTO mailbox VALUES (#{db.quote(job.job_id)},#{db.quote(body)})")
                job.enqueue
              end
              ok = RailsFormal::GenAuditHook.run_worker("worker.rb",path,job.job_id,mode)
              expect(ok).to eq(%w[valid changed].include?(mode))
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
      assert_equal %w[compatible mismatch unknown unknown unknown],samples.map { |d| graph.project_jobs(d)["status"] }
      result = RailsFormal::GenAudit.schedule(SPEC,root,5000,samples.first)
      assert_equal "proved",result.dig("certificate","status")
      assert_equal "sqlite_worker_process",result.dig("projection","delivery")
      read = samples.first["events"].find { |e| e["event"] == "outbox_read" }
      assert read["worker_pid"]
      batch = samples.first["events"].find { |e| e["event"] == "worker_batch" }
      assert_equal batch["worker_run"],read["worker_run"]
      [read.merge("worker_run"=>"0"*32),read.merge("example"=>"other"),read.merge("thread"=>1)].each do |bad|
        altered = samples.first["events"].map { |e| e.equal?(read) ? bad : e }
        assert_equal "unknown",graph.project_jobs(samples.first.merge("events"=>altered))["status"]
      end
      truncated = samples.first["events"].dup
      last = truncated.index(batch) + batch.fetch("count")
      assert_equal batch["worker_run"],truncated.delete_at(last)["worker_run"]
      assert_equal "unknown",graph.project_jobs(samples.first.merge("events"=>truncated))["status"]
      assert_raises(ArgumentError) { RailsFormal::GenSchedule.new(SPEC.merge("outbox_table"=>["mailbox","uid"])) }
      read["worker_pid"] += 1
      assert_equal "unknown",graph.project_jobs(samples.first)["status"]
    end
  end
end
