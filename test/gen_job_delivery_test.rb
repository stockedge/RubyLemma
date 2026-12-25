require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenJobDeliveryTest < Minitest::Test
  SPEC = {"jobs"=>["work"],"job_classes"=>{"work"=>"Work"},"job_outcomes"=>true,
          "job_delivery"=>true,"threads"=>[[["enqueue","work"],["once","work",%w[retry ok]],["once","work",["ok"]]]]}
  def test_serialized_delivery
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","delivery_spec.rb"),<<~'RUBY')
        require "active_job"
        ActiveJob::Base.queue_adapter = :test
        class Work < ActiveJob::Base
          retry_on ArgumentError, wait: 1
          def perform(value)
            raise ArgumentError if value == "retry" && executions == 1
          end
        end
        RSpec.describe Work do
          [:ok,:manual,:tamper,:duplicate,:retry,:replay].each do |mode|
            it do
              queue = Work.queue_adapter.enqueued_jobs
              queue.clear
              job = Work.perform_later([:retry,:replay].include?(mode) ? "retry" : "private-value")
              data = queue.shift
              data["arguments"] = ["changed"] if mode == :tamper
              mode == :manual ? job.perform_now : ActiveJob::Base.execute(data)
              ActiveJob::Base.execute(data) if [:duplicate,:replay].include?(mode)
              ActiveJob::Base.execute(queue.shift) if mode == :retry
            end
          end
        end
      RUBY
      doc,code = RailsFormal::GenRuntime.execute(root,File.join(root,"spec"),audit:true,job_delivery:true)
      assert_equal 0,code
      graph = RailsFormal::GenSchedule.new(SPEC)
      assert_equal "checked",graph.explore["status"]
      samples = doc["examples"].keys.sort.map { |id| doc.merge("events"=>doc["events"].select { |e| e["example"] == id }) }
      assert_equal %w[compatible unknown mismatch mismatch compatible mismatch],
        samples.map { |sample| graph.project_jobs(sample)["status"] }
      events = samples.first["events"]
      %w[serialize deserialize raw_enqueue_return].each do |name|
        incomplete = events.reject { |e| e["event"] == name }
        assert_equal "unknown",graph.project_jobs(samples.first.merge("events"=>incomplete))["status"]
      end
      refute_includes JSON.generate(events.select { |e| e["kind"] == "delivery" }),"private-value"
      result = RailsFormal::GenAudit.schedule(SPEC,root,5000,samples[4])
      assert_equal "proved",result.dig("certificate","status")
      assert_equal "serialized_once",result.dig("projection","delivery")
      assert_raises(ArgumentError) { RailsFormal::GenSchedule.new(SPEC.merge("job_outcomes"=>false)) }
    end
  end
end
