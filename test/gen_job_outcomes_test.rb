require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenJobOutcomesTest < Minitest::Test
  SPEC = {"jobs"=>["work"],"job_classes"=>{"work"=>"Work"},"job_outcomes"=>true,
          "threads"=>[[["enqueue","work"],["once","work",%w[retry ok]],["once","work",["ok"]]]]}
  def test_real_outcomes
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","jobs_spec.rb"),<<~'RUBY')
        require "active_job"
        class SelectiveAdapter < ActiveJob::QueueAdapters::TestAdapter
          def enqueue_at(job, time)
            raise ActiveJob::EnqueueError if job.arguments.first == :reject
            super
          end
        end
        ActiveJob::Base.queue_adapter = SelectiveAdapter.new
        class Work < ActiveJob::Base
          retry_on ArgumentError, wait: 1
          discard_on KeyError
          before_enqueue { throw :abort if arguments.first == :cancel }
          before_perform { throw :abort if arguments.first == :abort }
          def perform(mode)
            raise ArgumentError if %i[retry cancel reject].include?(mode) && executions == 1
            raise KeyError if mode == :discard
            raise RuntimeError if mode == :fail
          end
        end
        RSpec.describe "outcomes" do
          it { Work.perform_now(:ok) }
          it { job = Work.new(:retry); job.perform_now; job.perform_now }
          it { Work.perform_now(:discard) }
          it { Work.perform_now(:abort) }
          it { expect { Work.perform_now(:fail) }.to raise_error(RuntimeError) }
          it { Work.perform_now(:retry) }
          it { job = Work.new(:cancel); job.perform_now; job.perform_now }
          it { job = Work.new(:reject); job.perform_now; job.perform_now }
        end
      RUBY
      doc,code = RailsFormal::GenRuntime.execute(root,File.join(root,"spec"),audit:true)
      assert_equal 0,code
      graph = RailsFormal::GenSchedule.new(SPEC)
      assert_equal "checked",graph.explore["status"]
      samples = doc["examples"].keys.sort.map { |id| doc.merge("events"=>doc["events"].select { |e| e["example"] == id }) }
      assert_equal %w[compatible compatible mismatch mismatch mismatch mismatch mismatch mismatch],
                   samples.map { |d| graph.project_jobs(d)["status"] }
      events = samples[1]["events"]
      enqueue = events.find { |e| e["event"] == "enqueue_at.active_job" }
      [events - [enqueue],events.flat_map { |e| e == enqueue ? [e,e] : [e] },
       events.reject { |e| e["event"] == "enqueue_retry.active_job" },
       events.map { |e| e == enqueue ? e.reject { |k,_| k == "enqueued" } : e }].each do |bad|
        assert_equal "unknown",graph.project_jobs(doc.merge("events"=>bad))["status"]
      end
      result = RailsFormal::GenAudit.schedule(SPEC,root,5000,samples[1])
      assert_equal "proved",result.dig("certificate","status"),result.inspect
      assert_equal [["job","work","retry"],["job","work","ok"]],result.dig("projection","examples",0,"observations")
      finish = samples.first["events"].find { |e| e["event"] == "perform.active_job" }
      start = samples.first["events"].find { |e| e["event"] == "perform_start.active_job" }
      duplicated = [start,start.merge("thread"=>-1),finish,finish.merge("thread"=>-1)]
      assert_equal "unknown",graph.project_jobs(doc.merge("events"=>duplicated))["status"]
      [finish.reject { |k,_| k == "aborted" },finish.merge("job_digest"=>"other")].each do |bad|
        assert_equal "unknown",graph.project_jobs(doc.merge("events"=>[start,bad]))["status"]
      end
      forged = [start.merge("observed_outcome"=>"ok"),finish]
      assert_equal "unknown",graph.project_jobs(doc.merge("events"=>forged))["status"]
      finish["thread"] = -1
      assert_equal "unknown",graph.project_jobs(samples.first)["status"]
      samples.first["events"].delete(finish)
      assert_equal "unknown",graph.project_jobs(samples.first)["status"]
    end
  end
end
