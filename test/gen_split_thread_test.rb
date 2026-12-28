require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenSplitThreadTest < Minitest::Test
  def program(left,right=left)
    <<~RUBY
      def tally
        count = 5
        a = Mutex.new
        b = Mutex.new
        left = Thread.new { #{left} }
        right = Thread.new { #{right} }
        left.join
        right.join
        count
      end
    RUBY
  end

  def extract(source)
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(source,"split.rb")
    scan.units.first.fetch("thread_models",[]).first
  end

  # Force both workers to reach the real Thread.pass call before either
  # continues. Keep CRuby's fatal deadlock detection in a disposable process.
  def runtime(source)
    harness = <<~'RUBY'
      gate = Queue.new
      lock = Mutex.new
      arrived = 0
      trace = TracePoint.new(:c_call) do |tp|
        next unless tp.self.equal?(Thread) && tp.method_id == :pass
        lock.synchronize do
          arrived += 1
          if arrived == 2
            warn "both workers reached pass"
            2.times { gate << true }
          end
        end
        gate.pop
      end
      trace.enable
      puts tally
    RUBY
    Dir.mktmpdir do |dir|
      path = File.join(dir,"run.rb")
      log = File.join(dir,"result")
      File.write(path,source + harness)
      pid = Process.spawn(RbConfig.ruby,path,out:log,err:[:child,:out])
      begin
        deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + 10
        until Process.waitpid(pid,Process::WNOHANG)
          flunk "runtime deadline" if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
          sleep 0.02
        end
        pid = nil
        [$?.success?,File.read(log)]
      ensure
        if pid
          Process.kill("KILL",pid) rescue nil
          Process.waitpid(pid)
        end
      end
    end
  end

  def schedule(source)
    row = extract(source)
    assert_equal "unknown",row["model_correspondence"]
    Dir.mktmpdir { |dir| RailsFormal::GenAudit.schedule(row.fetch("model"),dir,5000) }
  end

  def test_only_locking_the_write_loses_an_update
    source = program("saved = count; Thread.pass; a.synchronize { count = saved + 4 }")
    ok,output = runtime(source)
    assert ok,output
    assert_equal ["both workers reached pass","9"],output.lines.map(&:strip)
    result = schedule(source)
    assert_equal "stale_write",result["reason"]
    assert_equal 9,result.dig("replay","memory","count")
    assert_equal "proved",result.dig("trace_certificate","status")
  end

  def test_mutex_owner_joins_worker_waiting_for_it
    left = "Thread.pass; a.synchronize { count += 4 }"
    right = "a.synchronize { Thread.pass; left.join; count += 1 }"
    source = program(left,right)
    ok,output = runtime(source)
    refute ok
    assert_includes output,"both workers reached pass"
    assert_match(/No live threads left.*Deadlock/i,output)
    result = schedule(source)
    assert_equal "deadlock",result["reason"]
    assert_equal %w[join mutex],result["wait_cycle"].map { |edge| edge["kind"] }.sort
    assert_equal "proved",result.dig("cycle_certificate","status")
    assert_equal "proved",result.dig("trace_certificate","status")
    assert_equal "reproduced",result.dig("replay","status")

    safe = program(left,"Thread.pass; left.value; a.synchronize { count += 1 }")
    ok,output = runtime(safe)
    assert ok,output
    assert_equal ["both workers reached pass","10"],output.lines.map(&:strip)
    assert_equal "checked",schedule(safe)["status"]
    probe = extract(program(left,"left.join(0); count += 1"))
    assert_equal ["join_poll",0],probe.dig("model","threads",1,0)
    assert_equal "stale_write",RailsFormal::GenSchedule.new(probe.fetch("model")).explore["reason"]
    assert_nil extract(program(left,"count.join; count += 1"))
  end

  def test_finite_wait_releases_mutex_without_completing_target
    left = "Thread.pass; a.synchronize { count += 4 }"
    right = "a.synchronize { Thread.pass; left.join(0.01); count += 1 }"
    source = program(left,right)
    ok,output = runtime(source)
    assert ok,output
    assert_equal ["both workers reached pass","10"],output.lines.map(&:strip)
    result = schedule(source)
    assert_equal "checked",result["status"]
    assert_equal "proved",result.dig("certificate","status")
    blocking = program(left,right.sub("0.01","nil"))
    assert_equal "deadlock",schedule(blocking)["reason"]
    %w[left.join(count) left.join(0,1) left.value(0) left&.join(0) left.join(1e999)].each do |call|
      assert_nil extract(program(left,"#{call}; count += 1")),call
    end
  end

  def test_join_result_selects_one_update
    left = "Thread.pass; a.synchronize { count += 4 }"
    right = "a.synchronize { Thread.pass; if left.join(0.01); count += 2; else; count += 1; end }"
    source = program(left,right)
    ok,output = runtime(source)
    assert ok,output
    assert_equal ["both workers reached pass","10"],output.lines.map(&:strip)
    assert_nil extract(source)
    spec = source.sub("def tally","it do").sub("  count\n","  expect(count).to eq(10)\n")
    result = schedule(spec)
    assert_equal "final_state",result["reason"]
    assert_equal 11,result.dig("state","memory","count")
    assert_equal "proved",result.dig("trace_certificate","status")
    assert_equal "reproduced",result.dig("replay","status")
    assert_equal "exited",result.dig("replay","join_polls",0,"outcome")
    model = RailsFormal::GenSchedule.new(extract(spec).fetch("model"))
    truncated = result.merge("trace"=>result.fetch("trace")[0...-1])
    assert_equal "unknown",model.replay(truncated)["status"]
    Dir.mktmpdir do |dir|
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"unfinished.lean",model.trace_lean(truncated))["status"]
    end
    timeout = schedule(spec.sub("eq(10)","eq(11)"))
    assert_equal "proved",timeout.dig("trace_certificate","status")
    assert_equal 10,timeout.dig("replay","memory","count")
    assert_equal "timeout",timeout.dig("replay","join_polls",0,"outcome")
    equal = source.sub("count += 2","count = count + 1")
    assert_equal "checked",schedule(equal)["status"]
    assert_nil extract(equal.sub("left.join(0.01)","left.join(count)"))
    assert_nil extract(equal.sub("count = count + 1","tmp = count"))
  end

  def test_join_branch_witness_rejects_skipped_update
    worker = "saved = count; Thread.pass; unless left.join(0); count = saved + 2; else; count = saved + 2; end"
    source = program("old = count; Thread.pass; count = old + 4",worker)
    ok,output = runtime(source)
    assert ok,output
    assert_includes ["7","9"],output.lines.last.strip
    model = RailsFormal::GenSchedule.new(extract(source).fetch("model"))
    result = model.explore
    assert_equal "stale_write",result["reason"]
    assert_equal "reproduced",model.replay(result)["status"]
    Dir.mktmpdir do |dir|
      verify = -> { RailsFormal::GenAudit.verify(dir,"branch.lean",model.trace_lean(result))["status"] }
      assert_equal "proved",verify.call
      trace = result.fetch("trace")
      pos = trace.index { |_,cmd| cmd.first == "join_branch" }
      trace.insert(pos+1,[1,["skip",2]])
      assert_equal "unknown",model.replay(result)["status"]
      assert_equal "unknown",verify.call
    end
  end

  def test_handler_order_else_and_nested_ensure
    cases = {
      "begin; count += 1; raise KeyError; count += 100; rescue ArgumentError; count += 50; " \
      "rescue IndexError; count += 2; rescue; count += 40; else; count += 4; ensure; count += 3; end"=>16,
      "begin; count += 1; rescue; count += 2; else; count += 4; ensure; count += 3; end"=>18,
      "begin; begin; raise ArgumentError; ensure; count += 1; raise RuntimeError; end; " \
      "rescue RuntimeError; count += 2; ensure; count += 4; end"=>17,
      "begin; begin; raise ArgumentError; rescue; count += 1; raise; ensure; count += 2; end; " \
      "rescue TypeError, ArgumentError; count += 4; end"=>17
    }
    cases.each do |body,total|
      source = program(body,"left.join; count += 5")
      ok,output = runtime(source)
      assert ok,output
      assert_equal total.to_s,output.strip
      assert_equal total,extract(source).dig("model","final","memory","count")
      assert_equal "checked",schedule(source)["status"]
    end
  end

  def test_handler_lean_checks_extracted_updates_and_rethrow
    source = program("begin; count += 1; raise KeyError; rescue IndexError; count += 2; " \
                     "raise; ensure; count += 4; end","left.join")
    ops = extract(source).dig("model","threads",0)
    assert_equal ["raise","KeyError"],ops.last
    updates = ops.filter_map { |op,n| n if op == "inc" }
    theory = File.read(File.expand_path("../lib/rails_formal/thread_handlers.lean",__dir__),encoding:"UTF-8")
    proof = theory + <<~LEAN
      open ThreadHandlers
      def result : Outcome Int :=
        protect ⟨[1], some "KeyError"⟩
          [(fun e => e == "KeyError" || e == "IndexError", fun e => ⟨[2],some e⟩)]
          ⟨[],none⟩ (fun _ => ⟨[4],none⟩)
      example : result.code = #{updates.inspect} ∧ result.pending = some #{ops.last.last.dump} := by decide
    LEAN
    Dir.mktmpdir do |dir|
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"handlers.lean",proof)["status"]
      forged = proof.sub("result.code = #{updates.inspect}","result.code = [1,4,2]")
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_order.lean",forged)["status"]
    end
  end

  def test_handler_unwind_releases_mutex_before_rescue
    body = "begin; a.synchronize { count += 1; raise TypeError }; rescue TypeError; " \
           "a.synchronize { count += 2 }; raise; ensure; count += 4; end; count += 8"
    source = program(body,"left.value")
    probe = source.sub("  left.join\n  right.join\n  count\n",<<~'RUBY')
      errors = [left,right].map do |t|
        begin
          t.join
        rescue TypeError => e
          e.class.name
        end
      end
      [errors,count,a.locked?]
    RUBY
    ok,output = runtime("Thread.report_on_exception = false\n" + probe)
    assert ok,output
    assert_equal %w[TypeError TypeError 12 false],output.lines.map(&:strip)
    result = schedule(source)
    assert_equal "proved",result.dig("trace_certificate","status")
    assert_equal %w[TypeError TypeError],result.dig("replay","failures")
    assert_equal 12,result.dig("replay","memory","count")
    assert_empty result["state"][:locks]
    assert_nil extract(source.sub("rescue TypeError","rescue UnknownError"))
    assert_nil extract(source.sub("rescue TypeError","rescue TypeError => error"))
    assert_nil extract(source.sub("raise TypeError","raise dynamic_error"))
    assert_nil extract(source.sub("raise TypeError","a.synchronize { count += 3 }"))
    assert_nil extract(program("a.synchronize { #{body} }","left.join"))
    assert_nil extract(program("count += 1","begin; left.join(count); ensure; count += 1; end"))
  end

  def test_guarded_join_distinguishes_timeout_and_rescue
    body = "begin; left.join(0); count += 1; rescue IndexError; count += 2; " \
           "else; count += 4; ensure; count += 8; end; count += 16"
    source = program("raise KeyError",body)
    # Queue barriers make each outcome deterministic on the actual runtime.
    [true,false].each do |finished|
      probe = source.sub("  left =","  gate = Queue.new\n  left =")
                    .sub("raise KeyError","gate.pop; raise KeyError")
                    .sub("  left.join\n  right.join","  right.join")
      if finished
        probe = probe.sub("  right =","  gate << true\n  sleep(0.001) while left.alive?\n  right =")
      else
        probe = probe.sub("  right.join","  right.join\n  gate << true\n  sleep(0.001) while left.alive?")
      end
      ok,output = runtime("Thread.report_on_exception = false\n" + probe)
      assert ok,output
      assert_equal finished ? "31" : "34",output.strip
    end
    result = schedule(source)
    assert_equal "proved",result.dig("trace_certificate","status")
    assert_equal ["KeyError",nil],result.dig("replay","failures")
    assert_equal 31,result.dig("replay","memory","count")
    model = RailsFormal::GenSchedule.new(extract(source).fetch("model"))
    state = model.initial_state
    trace = []
    32.times do |step|
      choice = model.successors(state,step == 1 ? 0 : 1).first
      break unless choice
      state,event = choice
      trace << event
    end
    timed = result.merge("trace"=>trace,"state"=>state)
    replay = model.replay(timed)
    assert_equal "timeout",replay.dig("join_polls",0,"outcome")
    assert_equal 34,replay.dig("memory","count")
    Dir.mktmpdir do |dir|
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"timeout.lean",model.trace_lean(timed))["status"]
      trace[0],trace[1] = trace[1],trace[0]
      assert_equal "unknown",model.replay(timed)["status"]
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_path.lean",model.trace_lean(timed))["status"]
    end
  end

  def test_nested_wait_unwinds_after_inner_cleanup_before_outer_rescue
    body = "begin; a.synchronize { begin; left.join; count += 32; ensure; count += 1; end }; " \
           "count += 16; rescue IndexError; a.synchronize { count += 2 }; ensure; count += 4; end"
    source = program("raise KeyError",body)
    probe = source.sub("  left.join\n  right.join","  right.join")
                  .sub("ensure; count += 1","ensure; puts a.owned?; count += 1")
                  .sub("rescue IndexError;","rescue IndexError; puts a.owned?;")
                  .sub("count += 2","puts a.owned?; count += 2")
    ok,output = runtime("Thread.report_on_exception = false\n" + probe)
    assert ok,output
    assert_equal %w[true false true 12],output.lines.map(&:strip)
    result = schedule(source)
    assert_equal "proved",result.dig("trace_certificate","status")
    assert_equal ["KeyError",nil],result.dig("replay","failures")
    assert_equal 12,result.dig("replay","memory","count")
    ops = result["trace"].filter_map { |i,cmd| cmd if i == 1 && %w[lock unlock inc].include?(cmd.first) }
    assert_equal [["lock","a"],["inc",1],["unlock","a"],["lock","a"],["inc",2],["unlock","a"],["inc",4]],ops
    model = RailsFormal::GenSchedule.new(extract(source).fetch("model"))
    result["trace"].delete_at(result["trace"].index { |_,cmd| cmd.first == "unlock" })
    assert_equal "unknown",model.replay(result)["status"]
    Dir.mktmpdir do |dir|
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"missing_unlock.lean",model.trace_lean(result))["status"]
    end
    assert_nil extract(source.sub("left.join;","a.synchronize { left.join };"))
  end

  def test_nested_wait_keeps_active_exception_and_distinguishes_cycle
    body = "begin; raise ArgumentError; rescue; begin; a.synchronize { left.value }; " \
           "rescue KeyError; count += 2; end; raise; ensure; count += 4; end"
    result = schedule(program("raise KeyError",body))
    assert_equal "proved",result.dig("trace_certificate","status")
    assert_equal %w[KeyError ArgumentError],result.dig("replay","failures")
    assert_equal 11,result.dig("replay","memory","count")
    source = program("a.synchronize { count += 1 }",
                     "begin; a.synchronize { b.synchronize { left.join } }; ensure; b.synchronize { count += 2 }; end")
    blocked = schedule(source)
    assert_equal "deadlock",blocked["reason"]
    assert_equal "proved",blocked.dig("trace_certificate","status")
    assert_equal "reproduced",blocked.dig("replay","status")
    timed = source.sub("left.join }","left.join(0) }")
    race = schedule(timed)
    assert_equal "stale_write",race["reason"]
    assert_equal "proved",race.dig("trace_certificate","status")
    assert_equal "reproduced",race.dig("replay","status")
    assert_equal "checked",schedule(timed.sub("ensure; b.synchronize","ensure; a.synchronize"))["status"]
  end

  def test_clause_waits_bypass_siblings_and_cleanup_can_replace_failure
    body = "begin; raise ArgumentError; rescue ArgumentError; count += 1; left.join; count += 8; " \
           "rescue KeyError; count += 16; ensure; count += 2; other.value; count += 4; end"
    source = program("raise KeyError",body)
      .sub("  right =", "  other = Thread.new { raise RangeError }\n  right =")
      .sub("  right.join","  other.join\n  right.join")
    probe = source.sub("  left.join\n  other.join\n  right.join\n  count\n",<<~'RUBY')
      begin
        right.join
      rescue StandardError => e
        [e.class.name,count]
      end
    RUBY
    ok,output = runtime("Thread.report_on_exception = false\n" + probe)
    assert ok,output
    assert_equal %w[RangeError 8],output.lines.map(&:strip)
    result = schedule(source)
    assert_equal "proved",result.dig("trace_certificate","status")
    assert_equal %w[KeyError RangeError RangeError],result.dig("replay","failures")
    assert_equal 8,result.dig("replay","memory","count")
    assert_equal [0,1],result.dig("replay","join_polls").map { |p| p["target"] }
    model = RailsFormal::GenSchedule.new(extract(source).fetch("model"))
    result["state"][:failures][2] = "KeyError"
    assert_equal "unknown",model.replay(result)["status"]
    Dir.mktmpdir do |dir|
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_cleanup.lean",model.trace_lean(result))["status"]
    end
    assert_nil extract(source.sub("other.value","other.join(count)"))
  end

  def test_else_wait_failure_and_timed_ensure_rethrow
    source = program("raise KeyError","begin; count += 1; rescue KeyError; count += 16; " \
                     "else; left.join; count += 8; ensure; count += 2; end")
    result = schedule(source)
    assert_equal "proved",result.dig("trace_certificate","status")
    assert_equal %w[KeyError KeyError],result.dig("replay","failures")
    assert_equal 8,result.dig("replay","memory","count")
    source = program("raise KeyError","begin; raise TypeError; ensure; left.join(0); raise; end")
    probe = source.sub("  left =", "  gate = Queue.new\n  left =")
                  .sub("raise KeyError","gate.pop; raise KeyError")
                  .sub("  left.join\n  right.join\n  count\n",<<~'RUBY')
      begin
        right.join
      rescue TypeError => error
        error.class.name
      ensure
        gate << true
        begin
          left.join
        rescue KeyError
        end
      end
    RUBY
    ok,output = runtime("Thread.report_on_exception = false\n" + probe)
    assert ok,output
    assert_equal "TypeError",output.strip
    model = RailsFormal::GenSchedule.new(extract(source).fetch("model"))
    state = model.initial_state
    trace = [1,0,1].map do |i|
      state,event = model.successors(state,i).fetch(0)
      event
    end
    timed = {"trace"=>trace,"reason"=>"worker_exception","state"=>state,"status"=>"refuted"}
    replay = model.replay(timed)
    assert_equal "timeout",replay.dig("join_polls",0,"outcome")
    assert_equal %w[KeyError TypeError],replay["failures"]
    Dir.mktmpdir do |dir|
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"pending.lean",model.trace_lean(timed))["status"]
    end
  end

  def test_multiple_guarded_waits_share_one_rescue_and_ensure
    body = "begin; left.join(0); count += 1; left.value; count += 32; " \
           "rescue IndexError; count += 2; else; count += 64; ensure; count += 4; end; count += 8"
    source = program("raise KeyError",body)
    [true,false].each do |early|
      probe = source.sub("  left =","  gate = Queue.new\n  left =")
                    .sub("raise KeyError","gate.pop; raise KeyError")
                    .sub("  left.join\n  right.join","  right.join")
      if early
        probe = probe.sub("  right =","  gate << true\n  sleep(0.001) while left.alive?\n  right =")
      else
        probe = probe.sub("left.value","gate << true; left.value")
      end
      ok,output = runtime("Thread.report_on_exception = false\n" + probe)
      assert ok,output
      assert_equal early ? "19" : "20",output.strip
    end
    spec = extract(source).fetch("model")
    worker = spec["threads"][1]
    destinations = worker.each_index.filter_map do |pc|
      pc + 1 + worker[pc][3].fetch("KeyError") if worker[pc].first == "guarded_join"
    end
    assert_equal 2,destinations.size
    assert_equal 1,destinations.uniq.size
    first = schedule(source)
    assert_equal 19,first.dig("replay","memory","count")
    assert_equal 1,first.dig("replay","join_polls").size
    assert_equal "proved",first.dig("trace_certificate","status")
    model = RailsFormal::GenSchedule.new(spec)
    state = model.initial_state
    trace = []
    (worker.size+1).times do |step|
      choice = model.successors(state,step == 1 ? 0 : 1).first
      break unless choice
      state,event = choice
      trace << event
    end
    late = first.merge("state"=>state,"trace"=>trace)
    replay = model.replay(late)
    assert_equal 20,replay.dig("memory","count")
    assert_equal %w[timeout raised],replay.fetch("join_polls").map { |p| p["outcome"] }
    Dir.mktmpdir do |dir|
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"late.lean",model.trace_lean(late))["status"]
      wrong = Marshal.load(Marshal.dump(late))
      wrong["trace"].reverse.find { |_,op| op.first == "guarded_join" }.last[3]["KeyError"] += 1
      assert_equal "unknown",model.replay(wrong)["status"]
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"forged.lean",model.trace_lean(wrong))["status"]
    end
  end

  def test_multiple_guarded_targets_select_first_failure_in_wait_order
    source = program("raise KeyError","begin; left.join; other.value; " \
                     "rescue TypeError; count += 1; rescue IndexError; count += 2; " \
                     "else; count += 8; ensure; count += 4; end")
      .sub("  right =", "  other = Thread.new { raise TypeError }\n  right =")
      .sub("  right.join","  other.join\n  right.join")
    [[source,11,0],[source.sub("left.join; other.value","other.value; left.join"),10,1]].each do |spec,total,target|
      probe = spec.sub("  left.join\n  other.join\n  right.join","  right.join")
      ok,output = runtime("Thread.report_on_exception = false\n" + probe)
      assert ok,output
      assert_equal total.to_s,output.strip
      result = schedule(spec)
      assert_equal "proved",result.dig("trace_certificate","status")
      assert_equal ["KeyError","TypeError",nil],result.dig("replay","failures")
      assert_equal [target],result.dig("replay","join_polls").map { |p| p["target"] }
      assert_equal total,result.dig("replay","memory","count")
    end
    normal = source.gsub(/raise (KeyError|TypeError)/,"a.synchronize { count += 1 }")
    assert_equal 19,extract(normal).dig("model","final","memory","count")
    assert_equal "checked",schedule(normal)["status"]
    assert_nil extract(source.sub("other.value","other.join(count)"))
  end

  def test_guarded_join_cycle_is_blocking_only
    source = program("a.synchronize { count += 1 }",
                     "a.synchronize { begin; left.join; ensure; count += 2; end }")
    blocked = schedule(source)
    assert_equal "deadlock",blocked["reason"]
    assert_equal "proved",blocked.dig("trace_certificate","status")
    assert_equal "reproduced",blocked.dig("replay","status")
    assert_equal "checked",schedule(source.sub("left.join;","left.join(0);"))["status"]
  end

  def test_guarded_join_ensure_overrides_and_blocking_waits
    source = program("raise KeyError","begin; left.value; rescue TypeError; count += 1; " \
                     "ensure; count += 2; raise RangeError; end; count += 8")
    model = RailsFormal::GenSchedule.new(extract(source).fetch("model"))
    assert_empty model.successors(model.initial_state,1)
    result = schedule(source)
    assert_equal "proved",result.dig("trace_certificate","status")
    assert_equal %w[KeyError RangeError],result.dig("replay","failures")
    assert_equal 7,result.dig("replay","memory","count")
    normal = program("count += 1","begin; left.join; ensure; count += 1; end")
    assert_equal 7,extract(normal).dig("model","final","memory","count")
    assert_equal "checked",schedule(normal)["status"]
  end

  def test_shared_memory_exception
    source = program('a.synchronize { count += 1; raise ArgumentError, "boom" if count == 6 }','left.value')
    probe = source.sub("  left.join\n  right.join\n  count\n",<<~'RUBY')
      errors = [left,right].map do |thread|
        begin
          thread.join
          "normal"
        rescue ArgumentError => e
          e.message
        end
      end
      [errors,count,a.locked?]
    RUBY
    ok,output = runtime("Thread.report_on_exception = false\n" + probe)
    assert ok,output
    assert_equal %w[boom boom 6 false],output.lines.map(&:strip)

    refute_nil(extract(source))
    result = schedule(source)
    assert_equal "worker_exception",result["reason"]
    assert_equal "reproduced",result.dig("replay","status")
    assert_equal %w[ArgumentError ArgumentError],result.dig("replay","failures")
    assert_equal 6,result.dig("replay","memory","count")
    assert_empty result["state"][:locks]
    assert_equal "proved",result.dig("trace_certificate","status"),result.inspect

    model = RailsFormal::GenSchedule.new(extract(source).fetch("model"))
    lean = model.trace_lean(result)
    forged = lean.gsub(".branchMemory 0 0 (6)", ".branchMemory 0 0 (5)")
    refute_equal lean, forged
    Dir.mktmpdir do |dir|
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "forged_guard.lean", forged)["status"]
    end

    safe = source.sub("count == 6","count == 5")
    ok,output = runtime("Thread.report_on_exception = false\n" + safe)
    assert ok,output
    assert_equal 6,output.to_i
    assert_equal "checked",schedule(safe)["status"]

    assert_nil extract(source.sub("ArgumentError","MyError"))
  end

  def test_exception_propagation_releases_only_the_failed_workers_locks
    source = program('a.synchronize { b.synchronize { count += 1; raise ArgumentError, "boom"; count += 8 } }',
                     'left.value; count += 32')
    probe = source.sub("  left.join\n  right.join\n  count\n",<<~'RUBY')
      errors = [left,right].map do |thread|
        begin
          thread.join
          "normal"
        rescue ArgumentError => e
          e.message
        end
      end
      before = count
      Thread.new { a.synchronize { b.synchronize { count += 1 } } }.join
      [errors,before,count,a.locked?,b.locked?]
    RUBY
    ok,output = runtime("Thread.report_on_exception = false\n" + probe)
    assert ok,output
    assert_equal %w[boom boom 6 7 false false],output.lines.map(&:strip)
    result = schedule(source)
    assert_equal "worker_exception",result["reason"]
    assert_equal "proved",result.dig("trace_certificate","status"),result.inspect
    assert_equal "reproduced",result.dig("replay","status")
    assert_equal %w[ArgumentError ArgumentError],result.dig("replay","failures")
    assert_equal 6,result.dig("replay","memory","count")
    assert_empty result["state"][:locks]
    model = RailsFormal::GenSchedule.new(extract(source).fetch("model"))
    result["state"][:failures][1] = "TypeError"
    assert_equal "unknown",model.replay(result)["status"]
    Dir.mktmpdir do |dir|
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_error.lean",model.trace_lean(result))["status"]
    end
    assert_nil extract(source.sub("ArgumentError","MyError"))
    assert_nil extract(source.sub("left.value","left.join(count)"))
    timed = schedule(source.sub("left.value","left.join(0)"))
    assert_equal "proved",timed.dig("trace_certificate","status")
    assert_equal "raised",timed.dig("replay","join_polls",0,"outcome")
    assert_equal %w[ArgumentError ArgumentError],timed.dig("replay","failures")
  end

  def test_branch_memory_counterexample_requires_a_valid_lean_proof
    model = RailsFormal::GenSchedule.new({
      "threads" => [
        [["branch_memory", "x", "<", 1, 1], ["add", "y", 1]],
        [["add", "z", 1]]
      ],
      "memory" => { "x" => 0, "y" => 0, "z" => 0 },
      "final" => { "memory" => { "y" => 0 } }
    })

    result = model.explore
    assert_equal "final_state", result["reason"]

    lean = model.trace_lean(result)
    refute_nil lean

    Dir.mktmpdir do |dir|
      assert_equal "proved", RailsFormal::GenAudit.verify(dir, "branch-memory.lean", lean)["status"]

      forged = lean.gsub(".branchMemory 0 2 (1) 1", ".branchMemory 0 5 (1) 1")
      refute_equal lean, forged
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "branch-memory-forged.lean", forged)["status"]
    end
  end

  def test_timed_exception_precedes_assignment_or_branch
    ["t = left.join(0); t&.join",
     "if left.join(0.01); count += 4; else; count += 4; end"].each do |body|
      source = program("raise KeyError",body + "; count += 8")
      result = schedule(source)
      assert_equal "worker_exception",result["reason"]
      assert_equal "proved",result.dig("trace_certificate","status")
      assert_equal "raised",result.dig("replay","join_polls",0,"outcome")
      assert_equal %w[KeyError KeyError],result.dig("replay","failures")
      assert_equal 5,result.dig("replay","memory","count")
      refute result["state"].key?(:polls)
    end
  end

  def test_timeout_before_exception_does_not_retroactively_raise
    source = program("raise KeyError","t = left.join(0); count += 8")
    model = RailsFormal::GenSchedule.new(extract(source).fetch("model"))
    state = model.initial_state
    # Poll while live, then fail the target before the read/inc/write sequence.
    trace = [1,0,1,1,1].map do |i|
      state,event = model.successors(state,i).fetch(0)
      event
    end
    result = {"trace"=>trace,"reason"=>"worker_exception","state"=>state,"status"=>"refuted"}
    replay = model.replay(result)
    assert_equal "timeout",replay.dig("join_polls",0,"outcome")
    assert_equal ["KeyError",nil],replay["failures"]
    assert_equal 13,replay.dig("memory","count")
    Dir.mktmpdir do |dir|
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"timeout.lean",model.trace_lean(result))["status"]
      state[:failures][1] = "KeyError"
      assert_equal "unknown",model.replay(result)["status"]
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"late.lean",model.trace_lean(result))["status"]
    end
  end

  def test_copied_handle_exception_survives_reassignment
    source = program('raise KeyError','t = left; ref = t; t = other; ref.join; count += 32')
      .sub("  right =", "  other = Thread.new { count += 1 }\n  right =")
      .sub("  right.join", "  other.join\n  right.join")
    probe = source.sub("  left.join\n  other.join\n  right.join\n  count\n",<<~'RUBY')
      errors = [left,other,right].map do |thread|
        begin
          thread.join
          "normal"
        rescue KeyError => e
          e.class.name
        end
      end
      [errors,count]
    RUBY
    ok,output = runtime("Thread.report_on_exception = false\n" + probe)
    assert ok,output
    assert_equal %w[KeyError normal KeyError 6],output.lines.map(&:strip)
    result = schedule(source)
    assert_equal "worker_exception",result["reason"]
    assert_equal "proved",result.dig("trace_certificate","status")
    assert_equal ["KeyError",nil,"KeyError"],result.dig("replay","failures")
    assert_equal 6,result.dig("replay","memory","count")
    model = RailsFormal::GenSchedule.new(extract(source).fetch("model"))
    result["state"][:failures][2] = nil
    assert_equal "unknown",model.replay(result)["status"]
    Dir.mktmpdir do |dir|
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"lost_error.lean",model.trace_lean(result))["status"]
    end
  end

  def test_join_exception_unwinds_waiting_mutex
    source = program('raise "boom"','b.synchronize { left.join; count += 2 }')
    result = schedule(source)
    assert_equal "worker_exception",result["reason"]
    assert_equal "proved",result.dig("trace_certificate","status")
    assert_equal %w[RuntimeError RuntimeError],result.dig("replay","failures")
    assert_equal 5,result.dig("replay","memory","count")
    assert_empty result["state"][:locks]
  end

  def test_copied_running_handle_forms_a_mutex_cycle
    left = "Thread.pass; a.synchronize { count += 4 }"
    right = "t = left; ref = t; a.synchronize { t = left.join(0); Thread.pass; ref.join; count += 1 }"
    source = program(left,right)
    ok,output = runtime(source)
    refute ok
    assert_includes output,"both workers reached pass"
    assert_match(/No live threads left.*Deadlock/i,output)
    result = schedule(source)
    assert_equal "deadlock",result["reason"]
    assert_equal %w[join mutex],result["wait_cycle"].map { |e| e["kind"] }.sort
    assert_equal "proved",result.dig("cycle_certificate","status")
    assert_equal "proved",result.dig("trace_certificate","status")
    assert_equal "reproduced",result.dig("replay","status")
    assert_equal "timeout",result.dig("replay","join_polls",0,"outcome")

    # The original slot now holds nil. Redirect only the pending join to it.
    spec = extract(source).fetch("model")
    spec["threads"][1].find { |cmd| cmd.first == "join_saved" }[1] = 0
    model = RailsFormal::GenSchedule.new(spec)
    assert_equal "unknown",model.replay(result)["status"]
    Dir.mktmpdir do |dir|
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_slot.lean",model.trace_lean(result))["status"]
    end
  end

  def test_copied_handle_can_complete_before_locking
    left = "Thread.pass; a.synchronize { count += 4 }"
    right = "t = left; ref = t; Thread.pass; ref.value; a.synchronize { count += 1 }"
    source = program(left,right)
    ok,output = runtime(source)
    assert ok,output
    assert_equal ["both workers reached pass","10"],output.lines.map(&:strip)
    result = schedule(source)
    assert_equal "checked",result["status"]
    assert_equal "proved",result.dig("certificate","status")
    assert_nil extract(source.sub("ref = t","ref = a"))
    assert_nil extract(source.sub("ref = t","count = t"))
  end

  def test_join_on_saved_handle_and_nil
    left = "Thread.pass; a.synchronize { count += 4 }"
    right = "t = left.join(0); Thread.pass; t&.join; if t; t.value; end; a.synchronize { count += 1 }"
    source = program(left,right)
    ok,output = runtime(source)
    assert ok,output
    assert_equal ["both workers reached pass","10"],output.lines.map(&:strip)
    result = schedule(source)
    assert_equal "checked",result["status"]
    assert_equal "proved",result.dig("certificate","status")

    unsafe = source.sub("t&.join","t.join")
    ok,output = runtime(unsafe)
    refute ok
    assert_includes output,"NoMethodError"
    result = schedule(unsafe)
    assert_equal "unknown",result["status"]
    assert_equal "nil join receiver",result["reason"]
    assert_nil extract(source.sub("t&.join","t.join(2)"))
    assert_nil extract(source.sub("t&.join","t.join { count += 2 }"))
  end

  def test_saved_handle_follows_reassignment
    source = program("count += 4","t = left.join; t.join; t = middle.join(nil); t.value; count += 1")
      .sub("right = Thread.new","middle = Thread.new { left.join; count += 3 }; right = Thread.new")
      .sub("right.join","middle.join; right.join")
    ok,output = runtime(source)
    assert ok,output
    assert_equal "13",output.strip
    spec = source.sub("def tally","it do").sub("  count\n","  expect(count).to eq(11)\n")
    result = schedule(spec)
    assert_equal "final_state",result["reason"]
    assert_equal "proved",result.dig("trace_certificate","status")
    assert_equal "reproduced",result.dig("replay","status")
    assert_equal [0,1],result.dig("replay","saved_joins").map { |e| e["target"] }
    assert_equal 13,result.dig("replay","memory","count")
  end

  def test_saved_poll_does_not_change_after_join
    left = "Thread.pass; count += 4"
    right = "finished = left.join(0); Thread.pass; left.join; " \
            "a.synchronize { if finished; count += 2; else; count += 1; end }"
    source = program(left,right)
    ok,output = runtime(source)
    assert ok,output
    assert_equal ["both workers reached pass","10"],output.lines.map(&:strip)
    spec = source.sub("def tally","it do").sub("  count\n","  expect(count).to eq(11)\n")
    result = schedule(spec)
    assert_equal "final_state",result["reason"]
    assert_equal "proved",result.dig("trace_certificate","status")
    assert_equal "timeout",result.dig("replay","join_polls",0,"outcome")
    assert_equal 10,result.dig("replay","memory","count")
    exited = schedule(spec.sub("eq(11)","eq(10)"))
    assert_equal "proved",exited.dig("trace_certificate","status")
    assert_equal "exited",exited.dig("replay","join_polls",0,"outcome")
    assert_equal 11,exited.dig("replay","memory","count")
    assert_nil extract(spec.sub("finished = left.join(0)","left.join(0)"))
    assert_nil extract(spec.sub("finished = left.join(0)","finished = count"))
    assert_nil extract(spec.sub("finished = left.join(0)","if left.join(0); finished = left.join(1); end"))
  end

  def test_saved_polls_are_distinct_and_bound_to_the_trace
    right = "first = left.join(0); Thread.pass; left.join; second = left.join(0); " \
            "if first; count += 20; else; count += 1; end; " \
            "unless second; count += 30; else; count += 2; end"
    source = program("Thread.pass; count += 4",right)
    ok,output = runtime(source)
    assert ok,output
    assert_equal ["both workers reached pass","12"],output.lines.map(&:strip)
    spec = source.sub("def tally","it do").sub("  count\n","  expect(count).to eq(31)\n")
    model = RailsFormal::GenSchedule.new(extract(spec).fetch("model"))
    result = model.explore
    replay = model.replay(result)
    assert_equal %w[timeout exited],replay.fetch("join_polls").map { |poll| poll["outcome"] }
    assert_equal 12,replay.dig("memory","count")
    Dir.mktmpdir do |dir|
      verify = ->(r) { RailsFormal::GenAudit.verify(dir,"polls.lean",model.trace_lean(r))["status"] }
      assert_equal "proved",verify.call(result)
      forged = Marshal.load(Marshal.dump(result))
      forged.fetch("trace").find { |_,cmd| cmd.first == "branch_saved" }.last[1] = 1
      assert_equal "unknown",model.replay(forged)["status"]
      assert_equal "unknown",verify.call(forged)
    end
  end

  def test_poll_on_either_side_of_exit
    reader = [["read","x"],["join_poll",1],["write","x"]]
    writer = [["add","x",1]]
    model = RailsFormal::GenSchedule.new({"threads"=>[reader,writer],"memory"=>{"x"=>1}})
    result = model.explore
    assert_equal "stale_write",result["reason"]
    %w[timeout exited].each do |outcome|
      middle = [[0,reader[1]],[1,writer[0]]]
      middle.reverse! if outcome == "exited"
      result["trace"] = [[0,reader[0]],*middle,[0,reader[2]]]
      replay = model.replay(result)
      assert_equal "reproduced",replay["status"]
      assert_equal outcome,replay.dig("join_polls",0,"outcome")
      Dir.mktmpdir do |dir|
        assert_equal "proved",RailsFormal::GenAudit.verify(dir,"poll.lean",model.trace_lean(result))["status"]
      end
    end
  end

  def test_join_cannot_replay_before_target_exit
    tasks = [[["add","x",1]],[["read","x"],["join",0],["join",0],["write","x"]]]
    spec = {"threads"=>tasks,"memory"=>{"x"=>1}}
    model = RailsFormal::GenSchedule.new(spec)
    result = model.explore
    assert_equal "stale_write",result["reason"]
    assert_equal "reproduced",model.replay(result)["status"]
    Dir.mktmpdir do |dir|
      verify = -> { RailsFormal::GenAudit.verify(dir,"join.lean",model.trace_lean(result))["status"] }
      assert_equal "proved",verify.call
      result["trace"][1],result["trace"][2] = result["trace"][2],result["trace"][1]
      assert_equal "unknown",model.replay(result)["status"]
      assert_equal "unknown",verify.call
    end
    [-1,1,2,"0"].each do |id|
      tasks[1][1] = ["join",id]
      assert_raises(ArgumentError) { RailsFormal::GenSchedule.new(spec) }
    end
  end

  def test_opposite_orders
    body = "a.synchronize { saved = count; Thread.pass; b.synchronize { count = saved - 1 } }"
    source = program(body,body.gsub(/\b[ab]\b/) { |s| s == "a" ? "b" : "a" })
    ok,output = runtime(source)
    refute ok
    assert_includes output,"both workers reached pass"
    assert_match(/No live threads left.*Deadlock/i,output)
    result = schedule(source)
    assert_equal "deadlock",result["reason"]
    assert_equal "proved",result.dig("cycle_certificate","status")
    assert_equal "proved",result.dig("trace_certificate","status")
  end

  def test_read_inside_lock
    source = program("a.synchronize { saved = count; count = saved + 4 }",
                     "a.synchronize { count = count + 4 }")
    ok,output = runtime(source)
    assert ok,output
    assert_equal "13",output.strip
    result = schedule(source)
    assert_equal "checked",result["status"]
    assert_equal "proved",result.dig("certificate","status")
  end

  def test_second_saved_read_stays_stale_across_other_writes
    worker = "u = side; v = count; Thread.pass; side = u - 2; count = v + 4"
    source = program(worker.gsub("side","x"),worker.gsub("side","y"))
      .sub("count = 5","count = 5; x = 10; y = 20")
    ok,output = runtime(source)
    assert ok,output
    assert_equal ["both workers reached pass","9"],output.lines.map(&:strip)
    result = schedule(source)
    assert_equal "stale_write",result["reason"]
    assert_equal ["write","count",1],result["trace"].last.last
    assert_equal({"count"=>9,"x"=>8,"y"=>18},result.dig("replay","memory"))
    assert_equal "proved",result.dig("trace_certificate","status")

    model = RailsFormal::GenSchedule.new(extract(source).fetch("model"))
    forged = Marshal.load(Marshal.dump(result))
    forged["trace"].last.last.pop
    assert_equal "unknown",model.replay(forged)["status"]
    Dir.mktmpdir do |dir|
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"changed.lean",model.trace_lean(forged))["status"]
    end
  end

  def test_multiple_saved_reads_with_common_lock
    body = "a.synchronize { u = count; v = side; side = v - 1; count = u + 4 }"
    source = program(body).sub("count = 5","count = 5; side = 30")
    ok,output = runtime(source)
    assert ok,output
    assert_equal "13",output.strip
    result = schedule(source)
    assert_equal "checked",result["status"]
    assert_equal "proved",result.dig("certificate","status")
  end

  def test_registers_must_be_declared_by_a_read_in_the_same_worker
    [0,-1,256,nil,"1",1].each do |slot|
      tasks = [[["read","x",1]],[["read","x"],["inc",2,slot]]]
      assert_raises(ArgumentError) { RailsFormal::GenSchedule.new({"memory"=>{"x"=>1},"threads"=>tasks}) }
    end
  end

  def test_first_read_survives_a_direct_update
    worker = "old = count; Thread.pass; a.synchronize { side += 1; count = old + 4 }"
    source = program(worker).sub("count = 5","count = 5; side = 10")
    ok,output = runtime(source)
    assert ok,output
    assert_equal ["both workers reached pass","9"],output.lines.map(&:strip)
    result = schedule(source)
    assert_equal "stale_write",result["reason"]
    assert_equal({"count"=>9,"side"=>12},result.dig("replay","memory"))
    assert_equal "proved",result.dig("trace_certificate","status")
  end

  def test_unsupported_register_flows
    ["t = count; other = count; count = t + 1", "t = count; count += 1",
     "t = count; count = t + 1; count = t + 2", "t = count; Thread.pass",
     "t = count; t = count; count = t + 1", "t = count; count = count + 2",
     "count = count + rand", "count = count + 1; Thread.pass(1)"].each do |body|
      assert_nil extract(program(body)),body
    end
  end
end
