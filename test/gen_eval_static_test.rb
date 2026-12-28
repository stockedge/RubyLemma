require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenEvalStaticTest < Minitest::Test
  SOURCE = <<~'RUBY'
    def choose(x,flag)
      eval(flag ? "x += 3" : "y = x * 2; x = y - 1")
    end
    def unsafe(x)
      eval("raise 'must never run'")
    end
    def foreign(env)
      eval("x += 3",env)
    end
    RSpec.describe "one path" do
      it { expect(choose(7,true)).to eq(10) }
    end
  RUBY

  def test_propagated_divisor_separates_frames_and_bounds_products
    compiler = RailsFormal::GenEvalStatic.new
    # Inner slot 3 must not supply a value for outer slot 3.
    cases = [
      [["push",7],["inner_write",3],["push",1],["outer_read",3],["floorDiv"]],
      [["push",1],["push",2**512],["dup"],["mul"],["floorMod"]],
      [["push",1],["push",3],["dup"],["outer_write",3],["floorDiv"]]
    ]
    cases.each_with_index do |ops,i|
      faults = []
      compiler.send(:reachable_ops,ops) { |op,_,_,possible| faults << op if possible }
      assert_equal [["floorDiv"],["floorMod"],[]].fetch(i),faults
    end
    proof = RailsFormal::GenEvalScope::MODEL + RailsFormal::GenEvalHandlerEvidence::MODEL + <<~LEAN
      open EvalScope
      example : accessPath [.push 7,.put 0 3,.push 1,.get 1 3,.floorDiv] =
          [.put 0 3,.get 1 3,.floorDiv] := by rfl
      example : accessPath [.push 1,.push #{2**512},.dup,.mul,.floorMod] = [.floorMod] := by rfl
      example : accessPath [.push 1,.push 3,.dup,.put 1 3,.floorDiv] = [.put 1 3] := by rfl
    LEAN
    Dir.mktmpdir do |dir|
      cert = RailsFormal::GenAudit.verify(dir,"constants.lean",proof)
      assert_equal "proved",cert["status"],cert.inspect
    end
  end

  def test_nonzero_join
    check_join_divisor("k") { |k| k }
  end

  def test_raw_eval_invalid_stack_and_depth
    evidence = RailsFormal::GenEvalHandlerEvidence
    assert_nil evidence.eval_body({13=>[[:getlocal,3,-1]]})
    assert_nil evidence.eval_body({13=>[[:setlocal,3,1,0]]})
    proof = RailsFormal::GenEvalScope::MODEL + <<~LEAN
      open EvalScope
      example : decodeBody [1,1] [.localOp "getlocal" 3 2,.op "leave"] = none := by rfl
      example : decodeBody [0,1] [.arg "getlocal_WC_0" 3,.op "leave"] = none := by rfl
      example : decodeBody [1] [.op "dup",.op "leave"] = none := by rfl
      example : decodeBody [1] [.arg "putobject" 5,.op "dup",.op "leave"] = none := by rfl
      example : decodeBody [1] [.arg "putobject" 5] = none := by rfl
      example : decodeBody [1] [.arg "putobject" 5,.op "leave",.op "leave"] = none := by rfl
      example : decodeBody [1] [.arg "dup" 1,.op "leave"] = none := by rfl
    LEAN
    Dir.mktmpdir { |dir| assert_equal "proved",RailsFormal::GenAudit.verify(dir,"invalid.lean",proof)["status"] }
  end

  def test_mixed_raw_observations
    scan = RailsFormal::GenSourceAudit.new
    scan.scan('def f(x,flag); eval(flag ? "x + 1" : "x - 1"); end',"mixed.rb")
    key = scan.eval_scopes.keys.fetch(0)
    caller = %w[path sha256 line node_id].zip(key).to_h.merge("method"=>"eval")
    Dir.mktmpdir do |dir|
      rows = RailsFormal::GenEvalStatic.analyze(scan,nil,dir)
      assert_equal %w[unobserved unobserved],rows.map { |r| r["raw_instruction_comparison"] }
      events = rows.each_with_index.flat_map do |row,i|
        scope = row.slice("instruction_sha256","raw_instruction_sha256")
        event = {"caller"=>caller,"sha256"=>row["candidate_sha256"],"eval_scope"=>scope}
        [event,event.merge("eval_scope"=>scope.merge("raw_instruction_sha256"=>i.zero? ? "0"*64 : nil))]
      end
      checked = RailsFormal::GenEvalStatic.analyze(scan,{"events"=>events},dir)
      assert_equal %w[matched matched],checked.map { |r| r["instruction_comparison"] }
      assert_equal %w[different unavailable],checked.map { |r| r["raw_instruction_comparison"] }
    end
  end

  def test_raw_eval_body
    text = "t = x + y; x = t * 2"
    x = 7
    y = -10
    assert_equal(-6,eval(text))
    assert_equal(-6,x)
    Dir.mktmpdir do |dir|
      row = RailsFormal::GenEvalStatic.new.compile_candidate([[:y],[:x]],text,false,dir,{})
      assert_equal "proved",row["status"],row.inspect
      proof = File.read(File.join(dir,row.fetch("file")),encoding:"UTF-8")
      assert_includes proof,"theorem decodedEvalAgreement"
      raw = proof.lines.find { |line| line.start_with?("def rawEvalBody") }
      ['"getlocal" 3 2','"setlocal" 3 2','"opt_plus" "+" 16 1'].zip(
        ['"getlocal" 3 1','"setlocal" 4 2','"opt_plus" "-" 16 1']
      ).each_with_index do |(from,to),i|
        assert_includes raw,from
        altered = proof.sub(raw,raw.sub(from,to))
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_body#{i}.lean",altered)["status"]
      end
    end
  end

  def test_bitwise_matrix
    proof = RailsFormal::GenEvalScope::MODEL + "\nopen EvalScope\n"
    values = [-(2**90)-3,-7,-1,0,1,6,2**85+5]
    { :& => "bitAnd", :| => "bitOr", :^ => "bitXor" }.each do |mid,op|
      seq = RubyVM::InstructionSequence.compile("a = 1; b = 2; a #{mid} b").to_a
      ins = seq.last.grep(Array)[-2]
      assert_nil RailsFormal::GenEvalScope.normalize({13=>[[ins.first,ins.last.merge(orig_argc:0)]]})
      assert_equal [[op]],RailsFormal::GenEvalScope.normalize({13=>[ins]})
      values.product(values).each do |x,y|
        v = x.public_send(mid,y)
        scope = {"inner_size"=>0,"code"=>[["push",x],["push",y],[op],["leave"]]}
        assert_equal [v,[[],[]],[]],RailsFormal::GenEvalReplay.predict(scope,[[],[]],[])
        proof << "example : runOutcome [.#{op},.leave] [] [(#{y}),(#{x})] = some (.returned (#{v}),[]) := by rfl\n"
      end
    end
    Dir.mktmpdir { |dir| assert_equal "proved",RailsFormal::GenAudit.verify(dir,"bits.lean",proof)["status"] }
  end

  def test_bitwise_body
    source = <<~'RUBY'
      def choose(x,flag)
        eval(flag ? "x &= 15; x |= 16; x ^= 3" : "x = (x ^ -7) & (x | 3)")
      end
      RSpec.describe "bits" do
        it { expect(choose(-7,true)).to eq(26) }
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","bits_spec.rb"),source)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--out",out,"--runtime"]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      rows = doc.fetch("eval_frame_candidates")
      assert_equal %w[proved proved],rows.map { |r| r["model_status"] }
      assert_equal %w[matched unobserved],rows.map { |r| r["instruction_comparison"] }.sort
      scope = doc.dig("runtime","events").filter_map { |e| e["eval_scope"] }.fetch(0)
      assert_equal "matched",scope["runtime_comparison"]
      assert_equal "unknown",doc["whole_program"]
    end
  end

  def test_source_dispatch
    x = 1
    assert_raises(ZeroDivisionError) { eval("begin; 1 / 0; rescue ZeroDivisionError; x = 8; x /= 0; ensure; x += 1; end") }
    assert_equal 9,x
    proof = RailsFormal::GenEvalScope::MODEL + RailsFormal::GenEvalHandlerEvidence::MODEL + <<~LEAN
      open EvalScope
      def pendingFault : Result := some (.zeroDivisionError,[[some 99],[some 1]])
      def retryFault : List ArmExpr := [.store 0 (.literal 8),.binary .floorDiv (.read 0) (.literal 0)]
      def increment : List ArmExpr := [.store 0 (.binary .add (.read 0) (.literal 1))]
      example : sourceHandle pendingFault (some retryFault) (some increment) =
          some (.zeroDivisionError,[[some 9]]) := by rfl
      example : sourceHandle pendingFault none (some increment) =
          some (.zeroDivisionError,[[some 2]]) := by rfl
      example : sourceHandle (some (.returned 42,[[],[some 1]])) (some retryFault) (some increment) =
          some (.returned 42,[[some 2]]) := by rfl
      example : sourceHandle (some (.returned 42,[[],[some 1]])) none (some retryFault) =
          some (.zeroDivisionError,[[some 8]]) := by rfl
      example : sourceHandle pendingFault (some [.read 1]) (some increment) = none := by rfl
    LEAN
    Dir.mktmpdir { |dir| assert_equal "proved",RailsFormal::GenAudit.verify(dir,"dispatch.lean",proof)["status"] }
  end

  def test_source_statement_order
    x = 41
    value = eval("begin; 1 / 0; rescue ZeroDivisionError; x = 7; x + 2; ensure; x *= 3; end")
    assert_equal [9,21],[value,x]
    assert_raises(ZeroDivisionError) { eval("begin; x = 4; ensure; x = 8; x /= 0; x = 99; end") }
    assert_equal 8,x
    proof = RailsFormal::GenEvalScope::MODEL + RailsFormal::GenEvalHandlerEvidence::MODEL + <<~LEAN
      open EvalScope
      def initFrame : LocalFrame 1 := ⟨[some 41],rfl⟩
      def rescueArm : List ArmExpr := [.store 0 (.literal 7),.binary .add (.read 0) (.literal 2)]
      def ensureArm : List ArmExpr := [.store 0 (.binary .mul (.read 0) (.literal 3))]
      def brokenArm : List ArmExpr := [.store 0 (.literal 8),.store 0 (.binary .floorDiv (.read 0) (.literal 0)),.store 0 (.literal 99)]
      example : evalRecovery [] rescueArm initFrame = some (.returned 9,[[some 7]]) := by rfl
      example : evalCleanup [] ensureArm (n := 1) ⟨[some 7],rfl⟩ = some (.returned 0,[[some 21]]) := by rfl
      example : evalCleanup [] brokenArm (n := 1) ⟨[some 4],rfl⟩ = some (.zeroDivisionError,[[some 8]]) := by rfl
    LEAN
    Dir.mktmpdir { |dir| assert_equal "proved",RailsFormal::GenAudit.verify(dir,"statements.lean",proof)["status"] }
  end

  def test_source_expression_order
    model = RailsFormal::GenEvalScope::MODEL + RailsFormal::GenEvalHandlerEvidence::MODEL
    proof = model + <<~LEAN
      open EvalScope
      def before : LocalFrame 1 := ⟨[some 41],rfl⟩
      def stop (v : Int) (f : LocalFrame 1) : ArmResult := some (.returned v,[f.val])
      def writeFirst := ArmExpr.store 0 (.literal 7)
      example : sourceExpr [] (.binary .sub writeFirst (.read 0)) before stop =
          some (.returned 0,[[some 7]]) := by rfl
      example : sourceExpr [] (.binary .floorDiv writeFirst (.store 0 (.literal 0))) before stop =
          some (.zeroDivisionError,[[some 0]]) := by rfl
      example : ArmExpr.valid 1 (.binary .dup (.literal 0) (.literal 1)) = false := by rfl
      example : ArmExpr.valid 1 (.unary .pop (.literal 1)) = false := by rfl
      example : ArmExpr.valid 1 (.store 1 (.literal 1)) = false := by rfl
    LEAN
    x = 41
    assert_equal 0,eval("(x = 7) - x")
    assert_equal 7,x
    assert_raises(ZeroDivisionError) { eval("(x = 7) / (x = 0)") }
    assert_equal 0,x
    Dir.mktmpdir { |dir| assert_equal "proved",RailsFormal::GenAudit.verify(dir,"order.lean",proof)["status"] }
  end

  def test_bitwise_handler
    check_join_divisor("((6 & 3) | (5 ^ 1))") { 6 }
  end

  def test_absolute_handler
    check_join_divisor("k.magnitude.abs") { |k| k < 0 ? -k : k }
  end

  def test_nonzero_product
    check_join_divisor("(-k * (2 * +k))") { |k| -2 * k * k }
  end

  def check_join_divisor(expr)
    src = 'def compute(x,d,k); eval("k = -3; x /= d; k = 2; x %= d - 1; tmp = x + 1"); rescue ZeroDivisionError; tmp = x / k; ensure; tmp *= 2; end'
    Dir.mktmpdir do |dir|
      analyze = lambda do |code|
        scan = RailsFormal::GenSourceAudit.new
        scan.scan(code,"join.rb")
        RailsFormal::GenEvalStatic.analyze(scan,nil,dir).fetch(0)
      end
      bad_cases = [src.sub("x / k","x / (k - 2)"),src.sub("k = 2","k = d - 1")]
      if expr != "k"
        bad_cases = ["k * 0","k * (d - 1)","k / 3"].map { |den| src.sub("x / k","x / (#{den})") }
      end
      bad_cases.each do |bad|
        assert_raises(NoMethodError) { Class.new { class_eval(bad) }.new.compute(7,1,9) }
        assert_equal "unknown",analyze.call(bad).dig("caller_handlers","source_status")
      end
      src = src.sub("x / k","x / #{expr}")
      row = analyze.call(src)
      assert_equal "proved",row.dig("caller_handlers","source_status")
      proof = File.read(File.join(dir,row.fetch("outcome_certificate").fetch("file")),encoding:"UTF-8")
      assert_includes proof,"theorem sourceExpressionAgreement"
      assert_includes proof,"theorem decodedArmAgreement"
      assert_includes proof,"theorem sourceCallerAgreement"
      altered = proof.sub("def sourceRecovery : Option (List EvalScope.ArmExpr) := ", "def sourceRecovery : Option (List EvalScope.ArmExpr) := some [.read 9999] -- ")
      refute_equal proof,altered
      # Isolate the source validity obligation from bytecode equality checks.
      if expr == "k"
        prefix = altered.split("theorem sourceExpressionAgreement").first
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_slot.lean",prefix)["status"]
      end
      obj = Class.new { class_eval(src) }.new
      [-7,0,2**80].product([0,1,-2,3]).each do |x,d|
        k = d.zero? ? -3 : 2
        final = [0,1].include?(d) ? x : x.div(d) % (d-1)
        v = [0,1].include?(d) ? x.div(yield(k)) : final + 1
        assert_equal v,obj.compute(x,d,9)
        proof << "\nexample : callerOutcome (#{x}) (#{d}) = some (.returned (#{v}),[[some (#{final}),some (#{d}),some (#{k}),some (#{2*v})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"join.lean",proof)["status"]
    end
  end

  def test_inherited_divisor
    src = 'def compute(x,d,k); eval("k = 2 - 5; x /= d; tmp = x + 1"); rescue ZeroDivisionError; tmp = x / k; ensure; tmp *= 2; end'
    Dir.mktmpdir do |dir|
      analyze = lambda do |code|
        scan = RailsFormal::GenSourceAudit.new
        scan.scan(code,"inherited.rb")
        RailsFormal::GenEvalStatic.analyze(scan,nil,dir).fetch(0)
      end
      changed = src.sub("tmp = x +","k = 0; x %= d - 1; tmp = x +")
      assert_raises(NoMethodError) { Class.new { class_eval(changed) }.new.compute(7,1,9) }
      assert_equal "unknown",analyze.call(changed).dig("caller_handlers","source_status")
      row = analyze.call(src)
      assert_equal "proved",row.dig("caller_handlers","source_status")
      proof = File.read(File.join(dir,row.fetch("outcome_certificate").fetch("file")),encoding:"UTF-8")
      obj = Class.new { class_eval(src) }.new
      [-7,0,2**80].product([0,-2,3]).each do |x,d|
        final = d.zero? ? x : x.div(d)
        v = d.zero? ? x.div(-3) : final + 1
        assert_equal v,obj.compute(x,d,9)
        proof << "\nexample : callerOutcome (#{x}) (#{d}) = some (.returned (#{v}),[[some (#{final}),some (#{d}),some (-3),some (#{2*v})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"inherited.lean",proof)["status"]

      cleanup = 'def compute(x,d,k); eval("k = 0; x /= d"); rescue ZeroDivisionError; k = 0; ensure; x /= k; tmp += 1; end'
      differing = cleanup.sub("k = 0; ensure","k = 1; ensure")
      assert_raises(NoMethodError) { Class.new { class_eval(differing) }.new.compute(7,0,9) }
      assert_equal "unknown",analyze.call(differing).dig("caller_handlers","source_status")
      obj = Class.new { class_eval(cleanup) }.new
      [0,2].each { |d| assert_raises(ZeroDivisionError) { obj.compute(7,d,9) } }
      assert_equal "proved",analyze.call(cleanup).dig("caller_handlers","source_status")
    end
  end

  def test_propagated_divisor_in_eval_and_handlers
    cases = [
      ["den = 2 - 5; tmp = x / den; x %= d","tmp += 7","tmp *= 2"],
      ["den = (-3).succ; x /= (den * 2 + 4)","tmp = x % (2 - 5)","tmp *= 2"],
      ["x /= d; tmp = x + 1","tmp = x / (1 + 2)","tmp *= 2"]
    ]
    cases.each_with_index do |(body,recovery,cleanup),i|
      src = "def compute(x,d); eval(#{body.dump}); rescue ZeroDivisionError; #{recovery}; ensure; #{cleanup}; end"
      obj = Class.new { class_eval(src) }.new
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(src,"propagation.rb")
      Dir.mktmpdir do |dir|
        row = RailsFormal::GenEvalStatic.analyze(scan,nil,dir).fetch(0)
        assert_equal "proved",row.dig("caller_handlers","source_status"),row.inspect
        proof = File.read(File.join(dir,row.fetch("outcome_certificate").fetch("file")),encoding:"UTF-8")
        [-7,0,2**80].product([0,-2,3]).each do |x,d|
          v = obj.compute(x,d)
          final = d.zero? ? x : [x%d,x,x.div(d)].fetch(i)
          tmp = i.zero? ? x.div(-3)+(d.zero? ? 7 : 0) : v
          arg,slot = i == 1 ? ["","none"] : ["(#{d})","some (#{d})"]
          proof << "\nexample : callerOutcome (#{x}) #{arg} = some (.returned (#{v}),[[some (#{final}),#{slot},some (#{2*tmp})]]) := by rfl\n"
        end
        assert_equal "proved",RailsFormal::GenAudit.verify(dir,"propagated.lean",proof)["status"]
        next unless i.zero?
        changed = src.sub("den = 2 - 5","den = 2 - 5; den = d")
        assert_raises(NoMethodError) { Class.new { class_eval(changed) }.new.compute(1,0) }
        other = RailsFormal::GenSourceAudit.new
        other.scan(changed,"changed.rb")
        assert_equal "unknown",RailsFormal::GenEvalStatic.analyze(other,nil,dir).first.dig("caller_handlers","source_status")
      end
    end
  end

  def test_handler_divisor_reachability
    cases = [
      ["tmp = x / -3; x %= d","tmp += 7","tmp *= 2"],
      ["x /= 0","tmp = x % -3","tmp *= 2"],
      ["x %= 3","tmp += 1","x += 2"]
    ]
    cases.each_with_index do |(body,recovery,cleanup),i|
      src = "def compute(x,d); eval(#{body.dump}); rescue ZeroDivisionError; #{recovery}; ensure; #{cleanup}; end"
      obj = Class.new { class_eval(src) }.new
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(src,"reachable.rb")
      Dir.mktmpdir do |dir|
        row = RailsFormal::GenEvalStatic.analyze(scan,nil,dir).fetch(0)
        assert_equal "proved",row.dig("caller_handlers","source_status"),row.inspect
        proof = File.read(File.join(dir,row.fetch("outcome_certificate").fetch("file")),encoding:"UTF-8")
        [-7,0,2**80].product([0,3,-2]).each do |x,d|
          v = obj.compute(x,d)
          final_x = [d.zero? ? x : x % d,x,x % 3 + 2].fetch(i)
          tmp = [2*(x.div(-3)+(d.zero? ? 7 : 0)),2*(x % -3),nil].fetch(i)
          t = tmp.nil? ? "none" : "some (#{tmp})"
          arg = i.zero? ? "(#{d})" : ""
          slot = i.zero? ? "some (#{d})" : "none"
          proof << "\nexample : callerOutcome (#{x}) #{arg} = some (.returned (#{v}),[[some (#{final_x}),#{slot},#{t}]]) := by rfl\n"
        end
        assert_equal "proved",RailsFormal::GenAudit.verify(dir,"reachable.lean",proof)["status"]
        if i.zero?
          bad = proof.sub(/EvalScope.handlerReads .*$/) { |line| line.sub(".push (-3)",".push (0)") }
          refute_equal proof,bad
          assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"earlier_fault.lean",bad)["status"]
        end
        if i == 1
          uncertain = src.sub("x /= 0","x /= d")
          assert_raises(NoMethodError) { Class.new { class_eval(uncertain) }.new.compute(7,1) }
          other = RailsFormal::GenSourceAudit.new
          other.scan(uncertain,"uncertain.rb")
          bad = RailsFormal::GenEvalStatic.analyze(other,nil,dir).fetch(0)
          assert_equal "unknown",bad.dig("caller_handlers","source_status")
        end
      end
    end
  end

  def test_handler_definite_writes_across_faults
    source = <<~'RUBY'
      def compute(x,d)
        eval("tmp = x + 3; x /= d")
      rescue ZeroDivisionError
        tmp += 7
      ensure
        tmp *= 2
      end
    RUBY
    check = lambda do |src,dir|
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(src,"writes.rb")
      RailsFormal::GenEvalStatic.analyze(scan,nil,dir).fetch(0)
    end
    Dir.mktmpdir do |dir|
      joined = source.sub("tmp = x + 3; x /= d","x /= d; tmp = x + 2; tmp += 1").sub("tmp += 7","tmp = x + 7")
      [source,joined].each_with_index do |src,i|
        row = check.call(src,dir)
        assert_equal "proved",row.dig("caller_handlers","source_status"),row.inspect
        assert_equal %w[x d],row.dig("caller_handlers","integer_inputs")
        proof = File.read(File.join(dir,row.fetch("outcome_certificate").fetch("file")),encoding:"UTF-8")
        assert_includes proof,"theorem handlerReadsInitialized"
        obj = Class.new { class_eval(src) }.new
        [-7,0,2**80].product([0,3,-2]).each do |x,d|
          v = obj.compute(x,d)
          final_x = d.zero? ? x : Rational(x,d).floor
          tmp = i.zero? ? x+3+(d.zero? ? 7 : 0) : final_x+(d.zero? ? 7 : 3)
          assert_equal (d.zero? || i == 1) ? tmp : final_x,v
          proof << "\nexample : callerOutcome (#{x}) (#{d}) = some (.returned (#{v}),[[some (#{final_x}),some (#{d}),some (#{tmp*2})]]) := by rfl\n"
        end
        assert_equal "proved",RailsFormal::GenAudit.verify(dir,"writes#{i}.lean",proof)["status"]
      end
      late = source.sub("tmp = x + 3; x /= d","x /= d; tmp = x + 3")
      [late,late.sub("tmp += 7","tmp = x / d"),source.sub("tmp = x + 3","other = x + 3")].each do |src|
        assert_raises(NoMethodError) { Class.new { class_eval(src) }.new.compute(1,0) }
        assert_equal "unknown",check.call(src,dir).dig("caller_handlers","source_status")
      end
    end
  end

  def test_handler_only_inputs_and_uninitialized_slots
    source = <<~'RUBY'
      def compute(x,d,inc,factor)
        eval("x /= d")
      rescue ZeroDivisionError
        x += inc
      ensure
        x *= factor
      end
    RUBY
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(source,"inputs.rb")
    obj = Class.new { class_eval(source) }.new
    Dir.mktmpdir do |dir|
      row = RailsFormal::GenEvalStatic.analyze(scan,nil,dir).fetch(0)
      assert_equal %w[x d],row["integer_inputs"]
      assert_equal %w[x d inc factor],row.dig("caller_handlers","integer_inputs")
      assert_equal "proved",row.dig("caller_handlers","source_status")
      lean = File.read(File.join(dir,row.fetch("outcome_certificate").fetch("file")),encoding:"UTF-8")
      [-7,0,2**80].product([-2,0,3],[-5,4],[0,3]).each do |x,d,inc,factor|
        v = obj.compute(x,d,inc,factor)
        assert_equal d.zero? ? x+inc : Rational(x,d).floor,v
        lean << "\nexample : callerOutcome (#{x}) (#{d}) (#{inc}) (#{factor}) = some (.returned (#{v}),[[some (#{v*factor}),some (#{d}),some (#{inc}),some (#{factor})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"inputs.lean",lean)["status"]
      invalid = source.sub("x += inc","temp += inc")
      assert_raises(NoMethodError) { Class.new { class_eval(invalid) }.new.compute(1,0,2,3) }
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(invalid,"uninitialized.rb")
      bad = RailsFormal::GenEvalStatic.analyze(scan,nil,dir).fetch(0)
      assert_equal "unknown",bad.dig("caller_handlers","source_status")
      assert_equal "uninitialized_handler_slot",bad.dig("caller_handlers","reason")
      scan.eval_scopes.values.first.last[11][:lead_num] += 1
      forged = RailsFormal::GenEvalStatic.analyze(scan,nil,dir).fetch(0)
      assert_equal "unknown",forged.dig("caller_handlers","source_status")
      assert_equal "handler_layout_mismatch",forged.dig("caller_handlers","reason")
    end
  end

  def test_handler_source_must_match_caller_instructions
    source = <<~'RUBY'
      def compute(x,d)
        begin
          eval("x /= d")
        rescue ZeroDivisionError
          x = x.succ
          x + 17
        ensure
          x = -x
        end
      end
    RUBY
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(source,"source.rb")
    seq = scan.eval_scopes.values.first.last
    Dir.mktmpdir do |dir|
      row = RailsFormal::GenEvalStatic.analyze(scan,nil,dir).fetch(0)
      assert_equal "proved",row.dig("caller_handlers","source_status"),row.inspect
      cert = row.fetch("outcome_certificate")
      proof = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      assert_includes proof,"theorem sourceHandlers"
      obj = Class.new { class_eval(source) }.new
      [-7,0,7].product([-2,0,3]).each do |x,d|
        value = obj.compute(x,d)
        final = d.zero? ? -(x+1) : -Rational(x,d).floor
        proof << "\nexample : callerOutcome (#{x}) (#{d}) = some (.returned (#{value}),[[some (#{final}),some (#{d})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"source_handler.lean",proof)["status"]
      # Both Ruby and Lean decoders see the same edited ISeq. The source has not changed.
      seq[12].first[1][13].grep(Array).find { |op| op == [:putobject,17] }[1] = 18
      bad = RailsFormal::GenEvalStatic.analyze(scan,nil,dir).fetch(0)
      assert_equal "extracted",bad.dig("caller_handlers","status")
      assert_equal "unknown",bad.dig("caller_handlers","source_status")
      assert_equal "unknown",bad.dig("outcome_certificate","status")
    end
  end

  def test_extracted_eval_single_handlers_and_invalid_shapes
    ["rescue ZeroDivisionError; x + 1","ensure; x -= 3",
     "rescue ZeroDivisionError; x.abs",
     "rescue ArgumentError; x + 1","rescue ZeroDivisionError; x.abs(1)",
     "ensure; x = x > 0 ? 1 : 0"].each_with_index do |arm,i|
      scan = RailsFormal::GenSourceAudit.new
      scan.scan("def f(x); eval('x / 2'); #{arm}; end","single.rb")
      key,context = scan.eval_scopes.first
      result = RailsFormal::GenEvalHandlers.extract(context.last,key.last,"x / 2")
      if i < 3
        assert_equal "extracted",result&.fetch("status"),arm
        Dir.mktmpdir do |dir|
          row = RailsFormal::GenEvalStatic.analyze(scan,nil,dir).fetch(0)
          assert_equal "proved",row.dig("outcome_certificate","status"),row.inspect
          assert_equal "proved",row.dig("caller_handlers","source_status")
        end
        assert_equal arm.start_with?("rescue"),!!result["recovery"]
        assert_equal i == 1,!!result["cleanup"]
        assert_nil RailsFormal::GenEvalHandlers.extract(context.last,key.last,"x / 3")
      else
        assert_nil result,arm
      end
    end
  end

  def test_div_modulo_handler_methods
    source = <<~'RUBY'
      def compute(x,d)
        eval("x += 2; x /= d")
      rescue ZeroDivisionError
        x = x.div(-3)
      ensure
        x = x.modulo(-5)
      end
    RUBY
    obj = Class.new { class_eval(source) }.new
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(source,"handler.rb")
    Dir.mktmpdir do |dir|
      row = RailsFormal::GenEvalStatic.analyze(scan,nil,dir).fetch(0)
      assert_equal "proved",row.dig("caller_handlers","source_status"),row["caller_handlers"].inspect
      cert = row.fetch("outcome_certificate")
      assert_equal "proved",cert["status"]
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      [-7,0,2**80].product([-3,0,2]).each do |x,d|
        value = Rational(x+2,d.zero? ? -3 : d).floor
        assert_equal value,obj.compute(x,d)
        final = value + 5*Rational(value,-5).floor
        lean << "\nexample : callerOutcome (#{x}) (#{d}) = some (.returned (#{value}),[[some (#{final}),some (#{d})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"handler_methods.lean",lean)["status"]
      bad = lean.sub('"div" 16 1','"div" 16 0')
      refute_equal lean,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_call.lean",bad)["status"]
    end
  end

  def test_extracted_eval_handlers
    source = <<~'RUBY'
      def compute(x,d)
        eval("x += 2; x /= d")
      rescue ZeroDivisionError
        x += 10
      ensure
        x *= 2
      end
    RUBY
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(source,"handler.rb")
    key,context = scan.eval_scopes.first
    seq = context.last
    Dir.mktmpdir do |dir|
      row = RailsFormal::GenEvalStatic.analyze(scan,nil,dir).fetch(0)
      assert_equal "extracted",row.dig("caller_handlers","status")
      assert_equal "proved",row.dig("caller_handlers","source_status")
      assert_equal "unknown",row["model_status"]
      assert_equal "unobserved",row["instruction_comparison"]
      cert = row.fetch("outcome_certificate")
      assert_equal "proved",cert["status"],cert.inspect
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      obj = Class.new { class_eval(source) }.new
      [-7,0,2**80].product([-3,0,2]).each do |x,d|
        v = obj.compute(x,d)
        assert_equal d.zero? ? x+12 : Rational(x+2,d).floor,v
        lean << "\nexample : callerOutcome (#{x}) (#{d}) = some (.returned (#{v}),[[some (#{2*v}),some (#{d})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"caller.lean",lean)["status"]
      assert_includes lean,"theorem decodedHandlers"
      wrong = row.fetch("caller_handlers")
      wrong.fetch("recovery").find { |op| op.first == "push" }[1] = 11
      Dir.mktmpdir do |other|
        altered = RailsFormal::GenEvalStatic.new.compile_candidate(context.first,context[1].values.first,
          false,other,{},handlers:wrong,caller_seq:seq)
        assert_equal "unknown",altered.dig("outcome_certificate","status")
      end
      [ ['.send "opt_plus" "+" 16 1','.send "opt_minus" "-" 16 1'],
        ['("retry",','("ensure",'],
        ['.arg "putobject" (2)','.arg "putobject" (3)'] ].each_with_index do |(from,to),i|
        bad = lean.sub(/^def rawCaller.*$/) { |line| line.sub(from,to) }
        refute_equal lean,bad
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_raw#{i}.lean",bad)["status"]
      end
      [->(a) { a[12][0][3] = a[12][0][4] },
       ->(a) { a[12][1][5] = 1 },
       ->(a) { a[12][2][3] = a[12][0][3] },
       ->(a) { a[12][2][1][13].grep(Array).find { |op| op.first == :putobject }[1] = 3 },
       ->(a) { a[12][0][1][13].grep(Array).find { |op| op.first == :checkmatch }[1] = 1 }].each do |edit|
        bad = Marshal.load(Marshal.dump(seq))
        edit.call(bad)
        assert_nil RailsFormal::GenEvalHandlers.extract(bad,key.last,context[1].values.first)
      end
    end
  end

  def test_caller_handlers_do_not_drop_explicit_binding_locals
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenEvalStatic.new.compile_candidate([[:x]],"t = x / 2; t",true,dir,{})
      cert = result.fetch("outcome_certificate")
      assert_equal "proved",cert["status"]
      proof = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      refute_includes proof,"theorem evalHandled"
    end
  end

  def test_caller_handlers_preserve_faults_and_drop_private_frame
    text = "tmp = x + 1; x = tmp; x /= d"
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenEvalStatic.new.compile_candidate([[:x,:d]],text,false,dir,{})
      cert = result.fetch("outcome_certificate")
      assert_equal "proved",cert["status"]
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      assert_includes lean,"theorem evalHandled"
      lean << <<~LEAN
        def recover : List EvalScope.Op :=
          [.get 0 4,.push 10,.add,.dup,.put 0 4,.push 2,.floorMod,.leave]
        def cleanup : List EvalScope.Op :=
          [.get 0 4,.push 2,.mul,.dup,.put 0 4,.leave]
        def fault : List EvalScope.Op := [.push 1,.push 0,.floorDiv,.leave]
      LEAN
      [0,-2,3].product([-7,0,2**80],[:normal,:rescue_fault,:ensure_fault,:propagate]).each do |initial_d,initial_x,mode|
        x,d = initial_x,initial_d
        value = begin
          answer = begin
            eval(text)
          rescue ZeroDivisionError
            raise if mode == :propagate
            1 / 0 if mode == :rescue_fault
            x += 10
            x % 2
          ensure
            1 / 0 if mode == :ensure_fault
            x *= 2
          end
          "(.returned (#{answer}))"
        rescue ZeroDivisionError
          ".zeroDivisionError"
        end
        recovery = {propagate:"none",rescue_fault:"(some fault)"}.fetch(mode,"(some recover)")
        cleanup = mode == :ensure_fault ? "fault" : "cleanup"
        lean << "\nexample : EvalScope.handle (evalBody (#{initial_x}) (#{initial_d})) #{recovery} (some #{cleanup}) = some (#{value},[[some (#{x}),some (#{d})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"handlers.lean",lean)["status"]
      bad = lean.sub(".push 10,.add",".push 11,.add")
      refute_equal lean,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_handler.lean",bad)["status"]
    end
  end

  def test_exception_outcome_preserves_partial_writes
    text = "x += 1; x /= (d = d - 1); x += 9; x %= (d = d + 2); x += 4"
    Dir.mktmpdir do |dir|
      result = catch(:invalid_scope) do
        RailsFormal::GenEvalStatic.new.compile_candidate([[:x,:d]],text,false,dir,{})
      end
      assert_equal "unknown",result["status"]
      cert = result["outcome_certificate"]
      assert_equal "proved",cert&.fetch("status"),cert.inspect
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      bad = lean.sub(".zeroDivisionError,[[],[some w0,some w1]]", ".zeroDivisionError,[[],[some w0,some w0]]")
      refute_equal lean,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_fault_state.lean",bad)["status"]
      [1,-1,2,-4].product([-7,0,2**80]).each do |initial_d,initial_x|
        x,d = initial_x,initial_d
        value = begin
          "(.returned (#{eval(text,binding)}))"
        rescue ZeroDivisionError
          ".zeroDivisionError"
        end
        lean << "\nexample : evalBody (#{initial_x}) (#{initial_d}) = some (#{value},[[],[some (#{x}),some (#{d})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"runtime_faults.lean",lean)["status"]
    end
  end

  def test_floor_body_requires_a_nonzero_divisor_for_all_inputs
    Dir.mktmpdir do |dir|
      cache = {}
      compile = lambda do |text|
        catch(:invalid_scope) { RailsFormal::GenEvalStatic.new.compile_candidate([[:x,:d]],text,false,dir,cache) }
      end
      assert_equal "proved",compile.call("t = 2 - 5; x / t").fetch("status")
      ["x / d","x % d","t = 2 - 2; x /= t"].each do |text|
        assert_equal "unknown",compile.call(text).fetch("status"),text
      end
    end
  end

  def test_floor_body_signed_replay
    [-2**80,-7,-1,0,1,7,2**80].product([-3,-1,0,1,3]).each do |x,d|
      {"floorDiv"=>:/,"floorMod"=>:%}.each do |op,method|
        scope = {"inner_size"=>0,"code"=>[["push",x],["push",d],[op],["leave"]]}
        actual = RailsFormal::GenEvalReplay.predict(scope,[[],[]],[])
        if d.zero?
          assert_raises(ZeroDivisionError) { x.public_send(method,d) }
          assert_nil actual
        else
          assert_equal x.public_send(method,d),actual&.first
        end
      end
    end
  end

  def test_floor_body_frame_and_candidate
    source = <<~'RUBY'
      def divide(x,flag)
        eval(flag ? "t = x % -3; x /= -3; x + t" : "x %= 3; x / 2")
      end
      RSpec.describe "signed arithmetic" do
        it { expect(divide(7,true)).to eq(-5) }
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","floor_spec.rb"),source)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--out",out,"--runtime"]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      rows = doc.fetch("eval_frame_candidates")
      assert_equal %w[proved proved],rows.map { |r| r["model_status"] }
      assert_equal %w[matched unobserved],rows.map { |r| r["instruction_comparison"] }.sort
      scope = doc.dig("runtime","events").filter_map { |e| e["eval_scope"] }.fetch(0)
      assert_equal "proved",scope["status"],scope.inspect
      proof = File.read(File.join(out,scope.fetch("file")),encoding:"UTF-8")
      bad = proof.sub(/EvalScope.run \[.*$/) { |line| line.sub(".floorDiv",".floorMod") }
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(out,"wrong_div.lean",bad)["status"]
      ["x / 0","x %= 0"].each do |text|
        result = catch(:invalid_scope) { RailsFormal::GenEvalStatic.new.compile_candidate([[:x]],text,false,out,{}) }
        refute_equal "proved",result["status"]
      end
    end
  end

  def test_unary_body_and_unobserved_writes
    source = <<~'RUBY'
      def choose(x,flag)
        eval(flag ? "t = (~x).succ; x = (-t).next" : "x = (+x).pred")
      end
      RSpec.describe "integer eval" do
        it { expect(choose(7,true)).to eq(8) }
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","choices_spec.rb"),source)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--out",out,"--runtime"]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      rows = doc.fetch("eval_frame_candidates")
      assert_equal %w[proved proved],rows.map { |r| r["model_status"] }
      assert_equal %w[matched unobserved],rows.map { |r| r["instruction_comparison"] }.sort
      assert_equal "unknown",doc["whole_program"]
      proof = rows.map { |r| File.read(File.join(out,r.fetch("file")),encoding:"UTF-8") }.find { |s| s.include?(".complement,") }
      refute_nil proof
      bad = proof.sub(".complement,", ".negate,")
      assert_equal "unknown",RailsFormal::GenAudit.verify(out,"wrong_body.lean",bad)["status"]
    end
  end

  def test_absolute_body
    source = <<~'RUBY'
      def choose(x,flag)
        eval(flag ? "x = x.magnitude.abs" : "x = (-x).abs")
      end
      RSpec.describe "distance" do
        it { expect(choose(-7,true)).to eq(7) }
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","distance_spec.rb"),source)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--out",out,"--runtime"]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 0,doc.dig("runtime","exit_code")
      rows = doc.fetch("eval_frame_candidates")
      assert_equal %w[proved proved],rows.map { |r| r["model_status"] }
      assert_equal %w[matched unobserved],rows.map { |r| r["instruction_comparison"] }.sort
      assert_equal "unknown",doc["whole_program"]
    end
  end

  def test_unary_body_replay_against_cruby
    {succ:"successor",next:"nextInt",pred:"predecessor",:+@ => "positive",
     :-@ => "negate",:~ => "complement",abs:"absolute",magnitude:"magnitude"}.each do |method,op|
      scope = {"inner_size"=>0,"code"=>[["outer_read",3],[op],["dup"],["outer_write",3],["leave"]]}
      [-(2**80),-1,0,1,2**80].each do |x|
        expected = x.public_send(method)
        result = RailsFormal::GenEvalReplay.predict(scope,[["x"],[x]],[[0]])
        assert_equal [expected,[["x"],[expected]],[]],result
      end
      assert_nil RailsFormal::GenEvalReplay.predict({"inner_size"=>0,"code"=>[[op],["leave"]]},[[],[]],[])
    end
    overflow = {"inner_size"=>0,"code"=>[["push",RailsFormal::GenEvalReplay::MAX],["successor"],["leave"]]}
    assert_nil RailsFormal::GenEvalReplay.predict(overflow,[[],[]],[])
  end

  def test_unary_body_rejects_wrong_metadata
    assert_nil RailsFormal::GenEvalScope.normalize({13=>[[:opt_send_without_block,{mid: :abs,flag:16,orig_argc:1}]]})
    meta = {mid: :succ,flag:16,orig_argc:0}
    [[:opt_succ,meta.merge(flag:0)],[:opt_succ,meta.merge(orig_argc:1)],
     [:opt_send_without_block,meta],[:opt_succ,meta,nil]].each do |op|
      assert_nil RailsFormal::GenEvalScope.normalize({13=>[op]})
    end
  end

  def test_conditional_translation_without_running_other_branch
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","branch_spec.rb"),SOURCE)
      [false,true].each do |runtime|
        out = File.join(dir,runtime ? "dynamic" : "static")
        args = ["--app",dir,"--out",out]
        args << "--runtime" if runtime
        capture_io { assert_equal 1,RailsFormal::GenAudit.run(args) }
        doc = JSON.parse(File.binread(File.join(out,"audit.json")))
        assert_equal "unknown",doc["whole_program"]
        rows = doc.fetch("eval_frame_candidates")
        assert_equal 4,rows.size
        choices = rows.select { |row| row["line"] == 2 }
        assert_equal ["proved","proved"],choices.map { |r| r["model_status"] },rows.inspect
        assert_equal ["unknown"]*4,rows.map { |r| r["status"] }
        assert_equal ["unknown","unknown"],rows.last(2).map { |r| r["model_status"] }
        assert_equal "external_binding",rows.last["reason"]
        assert_equal runtime ? %w[matched unobserved] : %w[unobserved unobserved],choices.map { |r| r["instruction_comparison"] }.sort
        choices.each do |row|
          assert_equal ["x"],row["integer_inputs"]
          assert_includes File.read(File.join(out,row.fetch("file"))),"theorem evalScope"
        end
        assert_equal 0,doc.dig("runtime","exit_code") if runtime
      end
    end
  end
  def test_nested_shadow_and_invalid_sources
    Dir.mktmpdir do |dir|
      tables = [[:x],[:x,:y]]
      cache = {}
      check = lambda do |src|
        catch(:invalid_scope) do
          RailsFormal::GenEvalStatic.new.compile_candidate(tables,src,false,dir,cache)
        end
      end
      ["", "# comment only", "x.to_s", "BEGIN { raise }", "x = 1; raise"].each do |src|
        result = check.call(src)
        refute_equal "proved",result["status"]
        assert result["reason"],src
      end
      assert_empty Dir[File.join(dir,"*.lean")]
      result = check.call("x += y; y = x * 2")
      assert_equal "proved",result["status"],result.inspect
      assert_equal({"x"=>1,"y"=>2},result["write_depths"])
      assert_equal ["x","y"],result["integer_inputs"]
    end
  end
  def nested_env(x,y)
    [4].map { |x| binding }.first
  end

  def test_real_nested_eval_against_synthetic_instructions
    Dir.mktmpdir do |dir|
      cache = {}
      %w[+ - *].each do |op|
        text = "tmp = x #{op} y; y = tmp + 1; x = y * 3"
        row = catch(:invalid_scope) do
          RailsFormal::GenEvalStatic.new.compile_candidate([[:x],[:x,:y]],text,true,dir,cache)
        end
        assert_equal "proved",row["status"],row.inspect
        env = nested_env(99,2)
        observed = nil
        trace = TracePoint.new(:script_compiled) do |tp|
          next unless tp.eval_script == text
          payload = RailsFormal::GenEvalScope.capture(tp,tp.instruction_sequence,[env,true,{}])
          observed = RailsFormal::GenEvalScope.instruction_digest(payload)
        end
        result = trace.enable { env.eval(text) }
        assert_equal ({ "+"=>21,"-"=>9,"*"=>27 }).fetch(op),result
        assert_equal row.fetch("instruction_sha256"),observed
      end
    end
  end
end
