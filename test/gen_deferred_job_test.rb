require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenDeferredJobTest < Minitest::Test
  def test_commit_rollback_and_rejected_callback
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","deferred_spec.rb"),<<~'RUBY')
        require "active_job"
        require "active_record"
        ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:")
        ActiveJob::Base.include ActiveJob::EnqueueAfterTransactionCommit
        class QueueProbe < ActiveJob::QueueAdapters::TestAdapter
          def enqueue_at(job,time)
            raise ActiveJob::EnqueueError if job.arguments.first == :reject
            super
          end
        end
        class Deferred < ActiveJob::Base
          self.queue_adapter = QueueProbe.new
          self.enqueue_after_transaction_commit = true
          retry_on ArgumentError, wait: 1
          def perform(mode)
            raise ArgumentError if executions == 1
          end
        end
        RSpec.describe Deferred do
          [:commit,:rollback,:reject].each do |mode|
            it do
              job = Deferred.new(mode)
              queue = Deferred.queue_adapter.enqueued_jobs
              queue.clear
              ActiveRecord::Base.transaction do
                ActiveRecord::Base.connection.execute("SELECT 1")
                job.perform_now
                expect(queue).to be_empty
                raise ActiveRecord::Rollback if mode == :rollback
              end
              expect(queue.length).to eq(mode == :commit ? 1 : 0)
              job.perform_now
            end
          end
        end
      RUBY
      doc,code = RailsFormal::GenRuntime.execute(root,File.join(root,"spec"),audit:true)
      assert_equal 0,code
      spec = {"jobs"=>["d"],"job_classes"=>{"d"=>"Deferred"},"job_outcomes"=>true,
              "threads"=>[[["enqueue","d"],["once","d",%w[retry ok]],["once","d",["ok"]]]]}
      graph = RailsFormal::GenSchedule.new(spec)
      assert_equal "checked",graph.explore["status"]
      samples = doc["examples"].keys.sort.map { |id| doc.merge("events"=>doc["events"].select { |e| e["example"] == id }) }
      assert_equal %w[compatible unknown mismatch],samples.map { |d| graph.project_jobs(d)["status"] }
      events = samples.first["events"]
      raw = events.find { |e| e["event"] == "raw_enqueue_return" }
      commit = events.find { |e| e["event"] == "transaction.active_record" && e["outcome"] == "commit" }
      assert_operator events.index(commit), :<, events.index(raw)
      [events - [raw],events.flat_map { |e| e == raw ? [raw,raw] : [e] },
       events.map { |e| e == raw ? raw.merge("job_object"=>-1) : e },
       events.map { |e| e == raw ? raw.merge("thread"=>-1) : e },
       (events - [raw]) + [raw]].each do |bad|
        assert_equal "unknown",graph.project_jobs(doc.merge("events"=>bad))["status"]
      end
      result = RailsFormal::GenAudit.schedule(spec,root,5000,samples.first)
      assert_equal "proved",result.dig("certificate","status")
    end
  end
end
