require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_locks"

class YarvLocksTest < Minitest::Test
  MIXED = <<~'SPEC'
    RSpec.describe "completion wait" do
      it do
        lock = Mutex.new
        worker = nil
        lock.synchronize do
          worker = Thread.new { lock.synchronize { 42 } }
          worker.join
        end
        expect(worker.value).to eq(42)
      end
    end
  SPEC

  def test_completion_wait
    %w[join join(nil) value].each do |call|
      method = call.split("(").first
      result = observe(MIXED.sub("worker.join","worker.#{call}"))
      assert_equal "refuted", result["status"], result.inspect
      rows = result.fetch("cycle")
      waiter = rows.find { |r| r["method"] == method }
      assert_equal (rows - [waiter]).first["thread"], waiter["target"]
      waiter["target"] += 100
      Dir.mktmpdir do |dir|
        code = RailsFormal::YarvLocks.proof(rows)
        assert_equal "unknown", RailsFormal::GenAudit.verify(dir,"bad.lean",code)["status"]
      end
    end
  end

  def test_timed_join
    result = observe(MIXED.sub("worker.join","expect(worker.join(0.15)).to be_nil"))
    assert_equal "observed", result["status"], result.inspect
  end

  def test_wait_releases_mutex_and_reacquires_before_return
    %w[condition sleep].each do |mode|
      result = observe(<<~SPEC)
        RSpec.describe "temporary release" do
          it do
            lock, cv, ready = Mutex.new, ConditionVariable.new, Queue.new
            done = false
            waiter = Thread.new do
              lock.synchronize do
                ready << true
                until done
                  #{mode == "condition" ? "cv.wait(lock, 2)" : "lock.sleep(0.02)"}
                end
                lock.owned?
              end
            end
            ready.pop
            lock.synchronize do
              done = true
              cv.signal
              sleep 0.12
            end
            expect(waiter.value).to be(true)
          end
        end
      SPEC
      assert_equal "observed", result["status"], result.inspect
      assert_equal 2, result["completed"]
    end
  end

  def test_mutual_join
    rejected = observe('RSpec.describe { it { Thread.new { Thread.main.join }.value } }')
    assert_equal "unknown", rejected["status"]
    assert_equal 1, rejected["process_exit"]
    result = observe(<<~'SPEC')
      RSpec.describe "mutual join" do
        it do
          gate = Queue.new
          left = Thread.new { gate.pop.join }
          right = Thread.new { left.join }
          gate << right
          left.join
        end
      end
    SPEC
    assert_equal "refuted", result["status"], result.inspect
    assert_equal %w[join join], result["cycle"].map { |r| r["method"] }
  end

  CYCLE = <<~'SPEC'
    RSpec.describe "real wait" do
      it "cycles" do
        locks = Array.new(3) { Mutex.new }
        ready, go = Queue.new, Queue.new
        workers = locks.each_with_index.map do |lock, i|
          Thread.new do
            lock.synchronize do
              ready << true
              go.pop
              locks[(i+1)%locks.size].lock
            end
          end
        end
        locks.size.times { ready.pop }
        locks.size.times { go << true }
        workers.each(&:join)
      end
    end
  SPEC

  def observe(source)
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","locks_spec.rb"),source)
      RailsFormal::YarvLocks.analyze(root:root,dir:root)
    end
  end

  def test_actual_cycle_and_broken_certificates
    result = observe(CYCLE)
    assert_equal "refuted",result["status"],result.inspect
    assert_equal "unknown",result["project_proof"]
    assert_equal "proved",result.dig("certificate","status")
    assert_equal 86,result["process_exit"]
    rows = result.fetch("cycle")
    assert_equal 3,rows.size
    rows.each_with_index do |row,i|
      assert_equal [row["requested"]],rows[(i+1)%rows.size]["held"]
    end
    Dir.mktmpdir do |dir|
      [->(r) { r.first["held"].clear },
       ->(r) { r.first["requested"] = r.first["held"].first },
       ->(r) { r.first["thread"] = r.last["thread"] },
       ->(r) { r.first["held"].concat(r.last["held"]) }].each do |change|
        bad = Marshal.load(Marshal.dump(rows))
        change.call(bad)
        code = RailsFormal::YarvLocks.proof(bad)
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad.lean",code)["status"]
      end
    end
  end

  def test_two_blocking_synchronize_calls
    result = observe(CYCLE.sub("Array.new(3)","Array.new(2)").sub("].lock","].synchronize {}"))
    assert_equal "refuted",result["status"],result.inspect
    assert_equal %w[synchronize synchronize],result.fetch("cycle").map { |row| row["method"] }
  end

  def test_different_orders_do_not_imply_a_cycle
    result = observe(<<~'SPEC')
      RSpec.describe "controlled order" do
        it "takes opposite orders without overlap" do
          a, b = Mutex.new, Mutex.new
          x = 0
          Thread.new { a.synchronize { b.synchronize { x += 2 } } }.value
          Thread.new { b.synchronize { a.synchronize { x += 3 } } }.value
          expect(x).to eq(5)
        end
      end
    SPEC
    assert_equal "observed",result["status"],result.inspect
    assert_equal "unknown",result["project_proof"]
    assert_equal 4,result["completed"]
    refute result.key?("cycle")
  end

  def test_failed_spec_and_absent_mutex_are_unknown
    ['expect(1).to eq(1)', 'Mutex.new.synchronize { raise "not a deadlock" }'].each do |body|
      assert_equal "unknown",observe("RSpec.describe { it { #{body} } }")["status"]
    end
  end

  def test_long_contention_and_shared_update_without_cycle
    result = observe(<<~'SPEC')
      RSpec.describe "shared memory" do
        it "releases after a one-way wait" do
          guard = Mutex.new
          counter = 0
          ready = Queue.new
          worker = nil
          guard.synchronize do
            worker = Thread.new do
              ready << true
              guard.synchronize { counter += 7 }
            end
            ready.pop
            Thread.pass until worker.status == "sleep"
            sleep 0.12
            counter += 4
          end
          worker.value
          expect(counter).to eq(11)
        end
      end
    SPEC
    assert_equal "observed",result["status"],result.inspect
    assert_equal 0,result["process_exit"]
    refute result.key?("cycle")
  end
end
