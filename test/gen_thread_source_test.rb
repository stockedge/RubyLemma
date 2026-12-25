require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenThreadSourceTest < Minitest::Test
  def source(body)
    <<~RUBY
      def tally
        count = 5
        guard = Mutex.new
        left = Thread.new { #{body} }
        right = Thread.new { #{body} }
        left.join
        right.join
        count
      end
    RUBY
  end

  def test_extracted_schedules
    Dir.mktmpdir do |dir|
      safe = source("guard.synchronize { count += 4 }")
      assert_equal 13,Class.new { class_eval(safe) }.new.tally
      File.write(File.join(dir,"guard.rb"),safe)
      File.write(File.join(dir,"race.rb"),source("count += 4"))
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--out",out]) }
      data = JSON.parse(File.binread(File.join(out,"audit.json")))
      a,b = data.fetch("thread_schedules")
      assert_equal "checked",a.dig("result","status")
      assert_equal "proved",a.dig("result","certificate","status")
      assert_equal 13,a.dig("model","final","memory","count")
      assert_equal "stale_write",b.dig("result","reason")
      assert_equal 9,b.dig("result","replay","memory","count")
      assert_equal "unknown",data["whole_program"]
    end
  end

  def test_rspec_nested_locks_without_running_the_spec
    Dir.mktmpdir do |dir|
      File.write(File.join(dir,"deadlock_spec.rb"),<<~'RUBY')
        RSpec.describe "locks" do
          it do
            a = Mutex.new
            b = Mutex.new
            x = 10
            one = Thread.new { a.synchronize { b.synchronize { x += 2 } } }
            two = Thread.new { b.synchronize { a.synchronize { x -= 3 } } }
            two.join
            one.join
          end
        end
      RUBY
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--out",out]) }
      row = JSON.parse(File.binread(File.join(out,"audit.json"))).fetch("thread_schedules").first
      assert_equal 9,row.dig("model","final","memory","x")
      assert_equal "unknown",row["model_correspondence"]
      assert_equal "deadlock",row.dig("result","reason")
      assert_equal "proved",row.dig("result","cycle_certificate","status")
      assert_equal "reproduced",row.dig("result","replay","status")
    end
  end

  def test_explicit_expectation_overrides_inferred_sum
    text = source("guard.synchronize { count += 4 }").sub("def tally","it do").sub("  count\n","  expect(count).to eq(99)\n")
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(text,"wrong_spec.rb")
    model = scan.units.first.fetch("thread_models").first.fetch("model")
    assert_equal 99,model.dig("final","memory","count")
    assert_equal "final_state",RailsFormal::GenSchedule.new(model).explore["reason"]
  end

  def test_reject_unmodeled_effects


    ["|;count| count = 0; count += 1","guard&.synchronize { count += 1 }",
     "count += 1; log(count)","count += foo","count += 1 if flag"].each do |body|
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(source(body),"bad.rb")
      assert_empty scan.units.first.fetch("thread_models",[])
      assert_equal "compiled",scan.units.first["status"]
    end
  end
end
