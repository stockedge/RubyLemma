require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenParallelWorkersTest < Minitest::Test
  SPEC = {"publication"=>"outbox","outbox_table"=>["mailbox","uid","body"],"worker_process"=>true,
    "jobs"=>%w[a b],"job_classes"=>{"a"=>"First","b"=>"Second"},"job_outcomes"=>true,"job_delivery"=>true,
    "db"=>{"m"=>0},"db_operations"=>{"m"=>["INSERT","mailbox"]},
    "threads"=>[[["begin"],["db_add","m",1],["enqueue","a"],["db_add","m",1],["enqueue","b"],["commit"],
                 ["publish","a",["ok"]],["publish","b",["ok"]],["once","b",["ok"]],["once","a",["ok"]]]]}
  def test_interleaved_receivers
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"worker.rb"),<<~'RUBY')
        require "sqlite3"
        require "timeout"
        class First < ActiveJob::Base
          def perform
            File.write("a.started","1")
          end
        end
        class Second < ActiveJob::Base
          def perform
            File.write("b.started","1")
            Timeout.timeout(10) { sleep 0.01 until File.exist?("a.started") }
          end
        end
        path,id,role = ARGV
        SQLite3::Database.open(path,readonly:true) do |reader|
          data = JSON.parse(reader.get_first_value("SELECT body FROM main.mailbox WHERE uid = ?",[id]))
          Timeout.timeout(10) { sleep 0.01 until File.exist?("b.started") } if role == "a"
          ActiveJob::Base.execute(data)
        end
      RUBY
      File.write(File.join(root,"spec","parallel_spec.rb"),<<~'RUBY')
        require "active_record"
        require "active_job"
        path = File.join(__dir__,"worker.sqlite3")
        ActiveRecord::Base.establish_connection(adapter:"sqlite3",database:path)
        db = ActiveRecord::Base.connection
        db.execute("CREATE TABLE mailbox(uid TEXT PRIMARY KEY,body TEXT NOT NULL)")
        ActiveJob::Base.include ActiveJob::EnqueueAfterTransactionCommit
        ActiveJob::Base.queue_adapter = :test
        class First < ActiveJob::Base
          self.enqueue_after_transaction_commit = true
        end
        class Second < First; end
        RSpec.describe "workers" do
          it do
            jobs = [First.new,Second.new]
            ActiveRecord::Base.transaction do
              jobs.each do |job|
                body = JSON.generate(job.serialize)
                db.execute("INSERT INTO mailbox VALUES (#{db.quote(job.job_id)},#{db.quote(body)})")
                job.enqueue
              end
            end
            tasks = jobs.zip(%w[a b]).map { |job,role| ["worker.rb",path,job.job_id,role] }
            expect(RailsFormal::GenAuditHook.run_workers(tasks)).to be(true)
          end
        end
      RUBY
      doc,code = RailsFormal::GenRuntime.execute(root,File.join(root,"spec"),audit:true,job_delivery:true,
        outbox_table:SPEC["outbox_table"])
      assert_equal 0,code
      events = doc["events"].select { |e| e["worker_pid"] }
      assert_equal 2,events.map { |e| e["worker_pid"] }.uniq.size
      assert_equal %w[Second First],events.select { |e| e["event"] == "perform_start.active_job" }.map { |e| e["job_class"] }
      assert_equal (0...events.size).to_a,events.map { |e| e["worker_seq"] }
      result = RailsFormal::GenAudit.schedule(SPEC,root,5000,doc)
      assert_equal "compatible",result.dig("projection","status"),result.inspect
      assert_equal "proved",result.dig("certificate","status")
      graph = RailsFormal::GenSchedule.new(SPEC)
      graph.explore
      reversed = SPEC["threads"].first.dup
      reversed[-2],reversed[-1] = reversed[-1],reversed[-2]
      wrong = RailsFormal::GenSchedule.new(SPEC.merge("threads"=>[reversed]))
      assert_equal "checked",wrong.explore["status"]
      assert_equal "mismatch",wrong.project_jobs(doc)["status"]
      shortened = doc["events"] - [events[1]]
      assert_equal "unknown",graph.project_jobs(doc.merge("events"=>shortened))["status"]
      swapped = doc["events"].dup
      i = swapped.index(events.first)
      swapped[i],swapped[i+1] = swapped[i+1],swapped[i]
      assert_equal "unknown",graph.project_jobs(doc.merge("events"=>swapped))["status"]
      events.last["worker_seq"] = 0
      assert_equal "unknown",graph.project_jobs(doc)["status"]
    end
  end
end
