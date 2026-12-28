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

  def test_array_join_rejections
    ["[left,left].each(&:join)", "[left].each(&:join)", "[left,count].each(&:join)", "[left,right]&.each(&:join)", "[left,right].each { |t| left.join }", "[left,right].each { |t| t.join(1) }", "[left,right].each { |t| t.join; log(t) }", "[left,right].each(&:kill)", "[*left,right].each(&:join)", "[left,right].each { |t=nil| t.join }"].each do |replacement|
      text = source("guard.synchronize { count += 4 }").sub(/left\.join\s+right\.join/, replacement)
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(text, "bad.rb")
      assert_equal "compiled", scan.units.first["status"]
      assert_empty scan.units.first.fetch("thread_models", [])
    end
  end

  def test_memory_branch
    Dir.mktmpdir do |dir|
      spec_dir = File.join(dir, "spec")
      out = File.join(dir, "out")
      FileUtils.mkdir_p(spec_dir)

      source = <<~RUBY
        RSpec.describe "memory branch" do
          it "increments count at most once" do
            count = 0
            lock = Mutex.new
            workers = 2.times.map do
              Thread.new { lock.synchronize { count += 1 if count < 1 } }
            end
            workers.each(&:join)
            expect(count).to eq(1)
          end
        end
      RUBY
      spec_path = File.join(spec_dir, "memory_branch_spec.rb")
      File.write(spec_path, source)

      assert_equal 0, RailsFormal::GenRuntime.execute(dir, spec_dir, audit: true).last
      capture_io { assert_equal 1, RailsFormal::GenAudit.run(["--app", dir, "--out", out]) }

      audit = JSON.parse(File.read(File.join(out, "audit.json")))
      schedule = audit.fetch("thread_schedules").first.fetch("result")
      assert_equal "checked", schedule.fetch("status")
      assert_equal "proved", schedule.dig("certificate", "status")

      wrong_expectation = source.sub("expect(count).to eq(1)", "expect(count).to eq(2)")
      wrong_scan = RailsFormal::GenSourceAudit.new
      wrong_scan.scan(wrong_expectation, spec_path)
      wrong_model = wrong_scan.units.first.fetch("thread_models").first.fetch("model")
      wrong_result = RailsFormal::GenSchedule.new(wrong_model).explore
      assert_equal "final_state", wrong_result.fetch("reason")

      racy_source = source.sub(
        "lock.synchronize { count += 1 if count < 1 }",
        "count += 1 if count < 1"
      )
      racy_scan = RailsFormal::GenSourceAudit.new
      racy_scan.scan(racy_source, spec_path)
      racy_model = racy_scan.units.first.fetch("thread_models").first.fetch("model")
      racy_result = RailsFormal::GenSchedule.new(racy_model).explore
      assert_includes ["stale_write", "final_state"], racy_result.fetch("reason")
    end
  end

  def test_memory_comparisons
    %w[== != < <= > >=].each do |op|
      [0, 1, 2].each do |initial|
        expected = initial.public_send(op, 1) ? 1 : 0
        spec = {
          "threads" => [
            [["branch_memory", "x", op, 1, 1], ["add", "y", 1]],
            [["add", "z", 1]]
          ],
          "memory" => { "x" => initial, "y" => 0, "z" => 0 },
          "final" => { "memory" => { "y" => expected } }
        }

        assert_equal "checked", RailsFormal::GenSchedule.new(spec).explore["status"]
      end
    end

    [['x','send',1,1],['x','==',1,0],['x','==',1,2],['q','==',1,1],['x','==','1',1]].each do |args|
      spec = {
        "threads" => [
          [["branch_memory", *args], ["add", "y", 1]],
          [["add", "z", 1]]
        ],
        "memory" => { "x" => 0, "y" => 0, "z" => 0 },
        "final" => { "memory" => { "y" => 0 } }
      }

      assert_raises(ArgumentError) { RailsFormal::GenSchedule.new(spec).explore }
    end
  end

  def test_shared_guard_after_write
    model = RailsFormal::GenSchedule.new({
      "threads" => [
        [["read", "x", 3], ["inc", 2, 3], ["write", "x", 3], ["branch_memory", "x", ">=", 2, 1], ["add", "y", 1]],
        [["add", "z", 1]]
      ],
      "memory" => { "x" => 0, "y" => 0, "z" => 0 },
      "final" => { "memory" => { "y" => 0 } }
    })

    result = model.explore
    assert_equal "refuted", result.fetch("status")
    assert_equal "final_state", result["reason"]
    assert_equal "reproduced", model.replay(result)["status"]
    forged = result["trace"].reject { |_,cmd| cmd == ["add", "y", 1] }
    refute model.trace_prefix?(forged, [], "final_state", {})

    model.define_singleton_method(:trace_prefix?) do |*args|
      ok = super(*args)
      args.last.transform_values! { |value| !value }
      ok
    end
    assert_equal "unknown", model.replay(result)["status"]
  end

  def test_shared_guard_deadlock
    source = <<~RUBY
      RSpec.describe "locks" do
        it "guards" do
          x = 0
          a = Mutex.new
          b = Mutex.new
          left = Thread.new { a.synchronize { b.synchronize { x += 1 } } if x < 1 }
          right = Thread.new { b.synchronize { a.synchronize { x += 1 } } unless x >= 1 }
          left.join
          right.join
          expect(x).to eq(1)
        end
      end
    RUBY

    scan = RailsFormal::GenSourceAudit.new
    scan.scan(source, "lock_spec.rb")
    spec = scan.units.first.fetch("thread_models").first.fetch("model")

    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.schedule(spec, dir, 5000)

      assert_equal "deadlock", result.fetch("reason")
      assert_equal "proved", result.fetch("trace_certificate").fetch("status")
      assert_equal "proved", result.fetch("cycle_certificate").fetch("status")
      assert_equal "reproduced", result.dig("replay", "status")
    end
  end

  def test_indexed_lock_order
    safe = <<~RUBY
      def tally
        x = 0
        a = Mutex.new
        b = Mutex.new
        workers = 2.times.map do |i|
          Thread.new do
            if i.even?
              a.synchronize { b.synchronize { x += 1 } }
            else
              a.synchronize { b.synchronize { x += 2 } }
            end
          end
        end
        workers.each(&:join)
        x
      end
    RUBY
    assert_equal 3, Class.new { class_eval(safe) }.new.tally

    opposite = safe.sub(
      "a.synchronize { b.synchronize { x += 2 } }",
      "b.synchronize { a.synchronize { x += 2 } }"
    )

    Dir.mktmpdir do |dir|
      safe_dir = File.join(dir, "safe")
      opposite_dir = File.join(dir, "opposite")
      FileUtils.mkdir_p(safe_dir)
      FileUtils.mkdir_p(opposite_dir)
      File.write(File.join(safe_dir, "safe.rb"), safe)
      File.write(File.join(opposite_dir, "opposite.rb"), opposite)

      safe_out = File.join(dir, "safe-out")
      opposite_out = File.join(dir, "opposite-out")
      capture_io do
        assert_equal 1, RailsFormal::GenAudit.run(["--app", safe_dir, "--out", safe_out])
      end
      capture_io do
        assert_equal 1, RailsFormal::GenAudit.run(["--app", opposite_dir, "--out", opposite_out])
      end

      safe_rows = JSON.parse(File.binread(File.join(safe_out, "audit.json"))).fetch("thread_schedules")
      opposite_rows = JSON.parse(File.binread(File.join(opposite_out, "audit.json"))).fetch("thread_schedules")

      checked = safe_rows.find { |row| row.dig("result", "status") == "checked" }
      deadlock = opposite_rows.find { |row| row.dig("result", "reason") == "deadlock" }

      assert_equal "proved", checked.dig("result", "certificate", "status")
      assert_equal 3, checked.dig("model", "final", "memory", "x")
      assert_equal "proved", deadlock.dig("result", "cycle_certificate", "status")
      assert_equal "reproduced", deadlock.dig("result", "replay", "status")
      assert_equal "unknown", deadlock["model_correspondence"]
    end
  end

  def test_indexed_branch_guards
    {
      "i * 2 >= 2" => [7, -2],
      "i.odd?" => [7, -2],
      "i.zero?" => [-2, 7],
      "count < 2" => [],
      "i&.odd?" => [],
      "i.odd?(1)" => [],
      "i.foo" => [],
      "i < count" => []
    }.each do |condition, expected|
      text = <<~RUBY
        def tally
          count = 5
          workers = 2.times.map { |i| Thread.new { unless #{condition}; count += 7; else; count -= 2; end } }
          workers.each(&:join)
          count
        end
      RUBY

      scan = RailsFormal::GenSourceAudit.new
      scan.scan(text, "branch.rb")
      models = scan.units.first.fetch("thread_models", [])
      actual = models.map do |entry|
        model = entry.fetch("model")
        model["threads"].map { |cmds| cmds.find { |cmd| cmd.first == "inc" }[1] }
      end

      assert_equal expected.empty? ? [] : [expected], actual, condition
    end
  end

  def test_indexed_workers
    safe = <<~RUBY
      def tally
        count = 5
        guard = Mutex.new
        workers = 2.times.map { |i| Thread.new { guard.synchronize { count += (i * 3 + 2) } } }
        workers.each(&:join)
        count
      end
    RUBY
    assert_equal 12, Class.new { class_eval(safe) }.new.tally

    Dir.mktmpdir do |dir|
      File.write(File.join(dir, "guard.rb"), safe)
      race = safe.sub("guard.synchronize { count += (i * 3 + 2) }", "count += (i * 3 + 2)")
      File.write(File.join(dir, "race.rb"), race)
      out = File.join(dir, "out")
      capture_io { assert_equal 1, RailsFormal::GenAudit.run(["--app", dir, "--out", out]) }
      rows = JSON.parse(File.binread(File.join(out, "audit.json"))).fetch("thread_schedules")
      checked = rows.find { |row| row.dig("result", "status") == "checked" }
      raced = rows.find { |row| row.dig("result", "reason") == "stale_write" }
      assert_equal "proved", checked.dig("result", "certificate", "status")
      assert_equal 12, checked.dig("model", "final", "memory", "count")
      assert_equal [2, 5], checked.dig("model", "threads").map { |commands| commands.find { |cmd| cmd.first == "inc" }[1] }
      assert_equal "stale_write", raced.dig("result", "reason")
      assert_includes [7, 10], raced.dig("result", "replay", "memory", "count")
    end
  end

  def test_mapped_workers
    safe = <<~RUBY
      def tally
        count = 5
        guard = Mutex.new
        workers = 2.times.map { Thread.new { guard.synchronize { count += 4 } } }
        workers.each(&:join)
        count
      end
    RUBY
    assert_equal 13, Class.new { class_eval(safe) }.new.tally

    Dir.mktmpdir do |dir|
      File.write(File.join(dir, "guard.rb"), safe)
      race = safe.sub("guard.synchronize { count += 4 }", "count += 4")
      File.write(File.join(dir, "race.rb"), race)
      out = File.join(dir, "out")
      capture_io { assert_equal 1, RailsFormal::GenAudit.run(["--app", dir, "--out", out]) }
      rows = JSON.parse(File.binread(File.join(out, "audit.json"))).fetch("thread_schedules")
      checked = rows.find { |row| row.dig("result", "status") == "checked" }
      raced = rows.find { |row| row.dig("result", "reason") == "stale_write" }
      assert_equal "proved", checked.dig("result", "certificate", "status")
      assert_equal 13, checked.dig("model", "final", "memory", "count")
      assert_equal 2, checked.dig("model", "threads").size
      assert_equal "stale_write", raced.dig("result", "reason")
      assert_equal 9, raced.dig("result", "replay", "memory", "count")
    end
  end

  def test_mapped_rejections
    invalid_workers = [
      "2.times.map { |i| Thread.new { i = 7; count += i } }",
      "2.times.map { |i| Thread.new { count += count + i } }",
      "2.times.map { |i| Thread.new { count += i / 2 } }",
      "2.times.map { |i, j| Thread.new { count += i } }",
      "2.times.map { |i| Thread.new { |;i| count += i } }",
      "0.times.map { Thread.new { guard.synchronize { count += 4 } } }",
      "9.times.map { Thread.new { guard.synchronize { count += 4 } } }",
      "count.times.map { Thread.new { guard.synchronize { count += 4 } } }",
      "2.times.map { |i| Thread.new { guard.synchronize { count += 4 } } }",
      "2.times.map { Thread.new { guard.synchronize { count += 4 }; log(count) } }",
      "2.times.map { Thread.new { other.synchronize { count += 4 } } }"
    ]
    invalid_workers.each do |worker|
      text = <<~RUBY
        def tally
          count = 5
          guard = Mutex.new
          workers = #{worker}
          workers.each(&:join)
          count
        end
      RUBY
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(text, "bad.rb")
      assert_equal "compiled", scan.units.first["status"]
      assert_empty scan.units.first.fetch("thread_models", [])
    end
  end

  def test_array_join_schedules
    Dir.mktmpdir do |dir|
      safe = source("guard.synchronize { count += 4 }").sub(/left\.join\s+right\.join/, "[right,left].each(&:join)")
      assert_equal 13, Class.new { class_eval(safe) }.new.tally
      File.write(File.join(dir, "guard.rb"), safe)
      File.write(File.join(dir, "deadlock_spec.rb"), <<~'RUBY')
        RSpec.describe "locks" do
          it do
            one_lock = Mutex.new
            two_lock = Mutex.new
            x = 10
            one = Thread.new { one_lock.synchronize { two_lock.synchronize { x += 2 } } }
            two = Thread.new { two_lock.synchronize { one_lock.synchronize { x -= 3 } } }
            [one, two].each { |worker| worker.value }
          end
        end
      RUBY
      out = File.join(dir, "out")
      capture_io { assert_equal 1, RailsFormal::GenAudit.run(["--app", dir, "--out", out]) }
      rows = JSON.parse(File.binread(File.join(out, "audit.json"))).fetch("thread_schedules")
      checked = rows.find { |row| row.dig("result", "status") == "checked" }
      deadlock = rows.find { |row| row.dig("result", "reason") == "deadlock" }
      assert_equal "proved", checked.dig("result", "certificate", "status")
      assert_equal 13, checked.dig("model", "final", "memory", "count")
      assert_equal "proved", deadlock.dig("result", "cycle_certificate", "status")
      assert_equal "reproduced", deadlock.dig("result", "replay", "status")
      assert_equal "unknown", deadlock["model_correspondence"]
    end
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
