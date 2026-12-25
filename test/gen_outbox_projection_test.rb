require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenOutboxTest < Minitest::Test
  SPEC = {"jobs"=>["post"],"job_classes"=>{"post"=>"Post"},"job_outcomes"=>true,"job_delivery"=>true,
    "db"=>{"n"=>0},"db_operations"=>{"n"=>["INSERT","entries"]},
    "threads"=>[[["begin"],["db_add","n",1],["enqueue","post"],["commit"],["once","post",["ok"]]]]}
  def test_publication_order
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","post_spec.rb"),<<~'RUBY')
        require "active_record"
        require "active_job"
        ActiveRecord::Base.establish_connection(adapter:"sqlite3",database:":memory:")
        ActiveRecord::Base.connection.execute("CREATE TABLE entries (id INTEGER)")
        ActiveJob::Base.include ActiveJob::EnqueueAfterTransactionCommit
        ActiveJob::Base.queue_adapter = :test
        class Post < ActiveJob::Base
          def perform; end
        end
        RSpec.describe Post do
          [:deferred,:early,:outside].each do |mode|
            it do
              Post.enqueue_after_transaction_commit = mode == :deferred
              queue = Post.queue_adapter.enqueued_jobs
              queue.clear
              ActiveRecord::Base.transaction do
                ActiveRecord::Base.connection.execute("INSERT INTO entries VALUES (1)")
                Post.perform_later unless mode == :outside
                expect(queue.size).to eq(mode == :early ? 1 : 0)
              end
              Post.perform_later if mode == :outside
              ActiveJob::Base.execute(queue.shift)
            end
          end
          [:release,:rollback_to,:outer_abort].each do |mode|
            it do
              Post.enqueue_after_transaction_commit = true
              queue = Post.queue_adapter.enqueued_jobs
              queue.clear
              ActiveRecord::Base.transaction do
                ActiveRecord::Base.connection.execute("INSERT INTO entries VALUES (2)")
                ActiveRecord::Base.transaction(requires_new:true) do
                  ActiveRecord::Base.connection.execute("INSERT INTO entries VALUES (3)")
                  Post.perform_later
                  raise ActiveRecord::Rollback if mode == :rollback_to
                end
                expect(queue).to be_empty
                Post.perform_later if mode == :rollback_to
                raise ActiveRecord::Rollback if mode == :outer_abort
              end
              expect(queue.size).to eq(mode == :outer_abort ? 0 : 1)
              Post.perform_later if mode == :outer_abort
              ActiveJob::Base.execute(queue.shift)
            end
          end
        end
      RUBY
      doc,code = RailsFormal::GenRuntime.execute(root,File.join(root,"spec"),audit:true,job_delivery:true)
      assert_equal 0,code
      graph = RailsFormal::GenSchedule.new(SPEC)
      assert_equal "checked",graph.explore["status"]
      samples = doc["examples"].keys.sort.map { |id| doc.merge("events"=>doc["events"].select { |e| e["example"] == id }) }
      assert_equal %w[compatible mismatch mismatch],samples.first(3).map { |sample| graph.project_jobs(sample)["status"] }
      assert_equal "published_before_commit",graph.project_jobs(samples[1])["reason"]
      [["release","commit"],["rollback_to","commit"],["release","rollback"]].each_with_index do |(inner,outer),i|
        steps = [["begin"],["db_add","n",1],["savepoint"],["db_add","n",1],["enqueue","post"],[inner]]
        steps << ["enqueue","post"] if inner == "rollback_to"
        steps << [outer]
        steps << ["enqueue","post"] if outer == "rollback"
        steps << ["once","post",["ok"]]
        nested = RailsFormal::GenSchedule.new(SPEC.merge("threads"=>[steps]))
        assert_equal "checked",nested.explore["status"]
        assert_equal "compatible",nested.project_jobs(samples[3+i])["status"],inner+outer
      end
      steps = SPEC["threads"].first.dup.insert(4,["publish","post",["ok"]])
      explicit = SPEC.merge("threads"=>[steps],"publication"=>"callback")
      callback = RailsFormal::GenAudit.schedule(explicit,root,5000,samples.first)
      assert_equal "compatible",callback.dig("projection","status")
      assert_includes callback.dig("projection","examples",0,"observations"),["publish","post","ok"]
      assert_equal "proved",callback.dig("certificate","status")
      durable = RailsFormal::GenSchedule.new(explicit.merge("publication"=>"outbox"))
      assert_equal "checked",durable.explore["status"]
      assert_equal "unknown",durable.project_jobs(samples.first)["status"]
      result = RailsFormal::GenAudit.schedule(SPEC,root,5000,samples.first)
      assert_equal "proved",result.dig("certificate","status")
      assert_includes result.dig("projection","examples",0,"observations"),["enqueue","post"]
    end
  end
end
