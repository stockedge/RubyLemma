require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenProducerRestartTest < Minitest::Test
  SPEC = {"publication"=>"outbox","outbox_table"=>["mailbox","uid","body"],"worker_process"=>true,
    "jobs"=>["send"],"job_classes"=>{"send"=>"Dispatch"},"job_outcomes"=>true,"job_delivery"=>true,
    "db"=>{"m"=>0},"db_operations"=>{"m"=>["INSERT","mailbox"]},
    "threads"=>[[["begin"],["db_add","m",1],["enqueue","send"],["commit"],
                 ["publish","send",["crash"]],["recover","send"],["once","send",["ok"]]]]}
  def test_exit_before_after_commit_and_restart
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"producer.rb"),<<~'RUBY')
        require "active_record"
        ActiveRecord::Base.establish_connection(adapter:"sqlite3",database:ARGV.first)
        db = ActiveRecord::Base.connection
        ActiveJob::Base.include ActiveJob::EnqueueAfterTransactionCommit
        ActiveJob::Base.queue_adapter = :test
        class Dispatch < ActiveJob::Base
          self.enqueue_after_transaction_commit = true
        end
        job = Dispatch.new("work")
        job.job_id = ARGV[1]
        body = JSON.generate(job.serialize)
        ActiveRecord::Base.transaction do
          db.execute("INSERT INTO mailbox VALUES (#{db.quote(job.job_id)},#{db.quote(body)})")
          job.enqueue
          exit! 73 if ARGV.last == "early"
        end
        File.write("after_commit","unexpected")
      RUBY
      File.write(File.join(root,"worker.rb"),<<~'RUBY')
        require "sqlite3"
        class Dispatch < ActiveJob::Base
          def perform(value); raise unless value == "work"; end
        end
        SQLite3::Database.open(ARGV.first,readonly:true) do |reader|
          text = reader.get_first_value("SELECT body FROM main.mailbox WHERE uid = ?",[ARGV[1]])
          data = JSON.parse(text)
          data["priority"] = 77 if ARGV.last == "changed"
          ActiveJob::Base.execute(data)
        end
      RUBY
      File.write(File.join(root,"spec","restart_spec.rb"),<<~'RUBY')
        require "sqlite3"
        require "active_job"
        path = File.join(__dir__,"worker.sqlite3")
        SQLite3::Database.open(path) { |db| db.execute("CREATE TABLE mailbox(uid TEXT PRIMARY KEY,body TEXT NOT NULL)") }
        RSpec.describe "restart" do
          %w[valid changed early].each do |mode|
            it do
              id = SecureRandom.uuid
              hook = RailsFormal::GenAuditHook
              stopped = hook.stop_after_commit("producer.rb",path,id,mode)
              expect(stopped).to eq(mode != "early")
              expect(File.exist?("after_commit")).to be(false)
              SQLite3::Database.open(path) do |db|
                expect(db.get_first_value("SELECT count(*) FROM mailbox WHERE uid=?",[id])).to eq(stopped ? 1 : 0)
              end
              expect(hook.run_worker("worker.rb",path,id,mode)).to be(true) if stopped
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
      assert_equal %w[compatible mismatch unknown],samples.map { |d| graph.project_jobs(d)["status"] }
      result = RailsFormal::GenAudit.schedule(SPEC,root,5000,samples.first)
      assert_equal "proved",result.dig("certificate","status")
      assert_includes result.dig("projection","examples",0,"observations"),["recover","send"]
      events = samples.first["events"]
      stop = events.find { |e| e["event"] == "producer_stopped" }
      read = events.find { |e| e["event"] == "outbox_read" }
      refute_equal stop["worker_run"],read["worker_run"]
      assert_includes result.dig("projection","examples",0,"observations"),["publish","send","crash"]
      refute events.any? { |e| e["event"] == "raw_enqueue_return" }
      forged = events.map { |e| e["event"] == "deserialize" ? e.merge("recovered"=>true) : e }
      assert_equal "unknown",graph.project_jobs(samples.first.merge("events"=>forged))["status"]
      samples.first["events"].reject! { |e| e["event"] == "producer_stopped" }
      assert_equal "unknown",graph.project_jobs(samples.first)["status"]
    end
  end
end
