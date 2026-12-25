require "minitest/autorun"
require "tmpdir"
require "open3"
require_relative "../lib/rails_formal/gen_app"

class GenActiveJobTest < Minitest::Test
  def test_real_enqueue_constraints_and_default_exact_count
    Dir.mktmpdir do |dir|
      env = File.expand_path("fixtures/gen09/w1/rails_app/config/environment", __dir__)
      File.binwrite(File.join(dir,"setup.rb"), <<~APP)
        require #{env.inspect}
        require "active_job"
        require "rspec/rails/matchers/base_matcher"
        require "rspec/rails/matchers/active_job"
        RSpec.configure { |c| c.include RSpec::Rails::Matchers }
        ActiveJob::Base.queue_adapter = :test
        class NoticeJob < ActiveJob::Base
          def perform(id); end
        end
        class Dispatch
          def self.submit(n)
            n.times { NoticeJob.perform_later(42) }
          end
        end
      APP
      path = File.join(dir,"dispatch_spec.rb")
      source = <<~SPEC
        require_relative "setup"
        RSpec.describe Dispatch do
          it { expect { Dispatch.submit(1) }.to have_enqueued_job(NoticeJob).with(42) }
          it { expect { Dispatch.submit(2) }.to have_enqueued_job(NoticeJob).with(42).twice }
          it { expect { Dispatch.submit(2) }.to have_enqueued_job(NoticeJob).with(42).at_most(3).times }
          it { expect { Dispatch.submit(0) }.not_to have_enqueued_job(NoticeJob).with(42) }
        end
      SPEC
      File.binwrite(path,source)
      spec = -> { Open3.capture3(RbConfig.ruby,"-S","rspec",path,chdir:dir) }
      out,err,status = spec.call
      assert status.success?, out + err
      assert_includes out, "4 examples, 0 failures"
      app = RailsFormal::GenApp
      scan = app.analyze(dir, {}, nil)
      assert_equal 1, scan["groups"].size, scan["issues"].inspect
      rule = {scan["groups"][0]["target"]=>{"pre"=>{"op"=>"const","value"=>true},"body"=>{"op"=>"var","name"=>"x"}}}
      [false,true].each do |runtime|
        r = app.analyze(dir, rule, nil, runtime: runtime)
        assert_equal "proved", r["status"], r["issues"].inspect
        assert_equal 4, r.dig("counts","proved_assertions")
        refute r["groups"].first["expectations"].any? { |e| e.key?("actual") }
      end
      File.binwrite(path,source.sub("submit(1)", "submit(2)"))
      refute spec.call.last.success?
      refute_equal "proved", app.analyze(dir, rule, nil)["status"]
    end
  end
end
