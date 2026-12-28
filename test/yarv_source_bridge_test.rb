require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_source_bridge"
require_relative "../lib/rails_formal/cruby_insns_def_110"

class YarvSourceBridgeTest < Minitest::Test
  B = RailsFormal::YarvSourceBridge

  def test_integer_unary_exception_path_and_metadata
    body = "((~x).pred * 5 + (-y).next) / (+x).succ"
    fn = RubyVM::InstructionSequence.compile("proc { |x,y| #{body} }",peephole_optimization:false).eval
    [-2**100,-1,0,1,2**100].repeated_permutation(2) do |x,y|
      if x == -1
        assert_raises(ZeroDivisionError) { fn.call(x,y) }
      else
        assert_equal ((-x-2)*5-y+1).div(x+1),fn.call(x,y)
      end
    end
    Dir.mktmpdir do |dir|
      r = B.analyze(params:%w[x y],body:body,dir:dir,outcomes:true)
      assert_equal "proved",r["status"],r.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,r.dig("certificate","file")),encoding:"UTF-8")
      assert_includes proof,"theorem rawArithmeticOutcome"
      bad = proof.sub(/^def rawBlock .*$/) { |line| line.sub('("pred",16,0)','("next",16,0)') }
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_method.lean",bad)["status"]
    end
    RubyVM::InstructionSequence.compile("proc { |x| x.succ }").each_child do |child|
      block = child.to_a
      block[13].find { |i| Array === i && i.first == :opt_succ }[1][:flag] = 0
      assert_raises(ArgumentError,KeyError) { B.check_block(block,[:x],integer_unary:true) }
    end
  end

  def test_integer_unary_calls
    body = "(-x).succ + (+y).pred - (~x).next"
    fn = RubyVM::InstructionSequence.compile("proc { |x,y| #{body} }",peephole_optimization:false).eval
    [-2**100,-1,0,1,2**100].repeated_permutation(2) do |x,y|
      assert_equal y,fn.call(x,y)
    end
    Dir.mktmpdir do |dir|
      r = B.analyze(params:%w[x y],body:body,dir:dir)
      assert_equal "proved",r["status"],r.inspect
      proof = File.read(File.join(dir,r.dig("certificate","file")),encoding:"UTF-8")
      assert_includes proof,"theorem rawSourceReturns"
      bad = proof.sub(/^def rawBlock .*$/) { |line| line.sub('("succ",16,0)','("succ",16,1)') }
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"arity.lean",bad)["status"]
      ["true.succ","x&.succ","x.succ(1)","x.succ { 1 }","x.to_s.next"].each do |expr|
        assert_equal "unknown",B.analyze(params:["x"],body:expr,dir:dir)["status"]
      end
    end
  end

  def test_short_circuit_outcomes
    Dir.mktmpdir do |dir|
      body = "x == 0 || (y != 0 && x / y > 0) && z / x > 0 ? 7 : y / z"
      fn = RubyVM::InstructionSequence.compile("proc { |x,y,z| #{body} }",peephole_optimization:false).eval
      assert_equal 7,fn.call(0,0,0)
      assert_equal 0,fn.call(1,0,1)
      assert_raises(ZeroDivisionError) { fn.call(1,0,0) }
      result = B.analyze(params:%w[x y z],body:body,dir:dir,outcomes:true)
      assert_equal "proved",result["status"],result.inspect
      proof = File.read(File.join(dir,result.dig("certificate","file")),encoding:"UTF-8")
      assert_includes proof,"OutcomesAt.short false"
      assert_includes proof,"arithmeticResult (sourcePlan.denote env)"
      body = "(y == 0 || x / y > 0) && z != 0 ? x / z : 7"
      result = B.analyze(params:%w[x y z],body:body,dir:dir,outcomes:true)
      assert_equal "proved",result["status"],result.inspect
      ["x == 0 || y", "x < 0 && (x / false > 0)", "x == 0 || foo()"].each do |guard|
        result = B.analyze(params:%w[x y],body:"#{guard} ? 1 : 2",dir:dir,outcomes:true)
        assert_equal "unknown",result["status"],guard
      end
    end
  end

  def test_guarded_outcomes
    Dir.mktmpdir do |dir|
      ["if y == 0 then 1 end","y == 0 ? false : x / y","x ? 1 : 2",
       "if y == 0 then q = x; q else q / y end"].each do |body|
        assert_equal "unknown",B.analyze(params:%w[x y],body:body,dir:dir,outcomes:true)["status"],body
      end
      body = "q = x + 1; y == 0 ? 7 : q / y"
      result = B.analyze(params:%w[x y],body:body,dir:dir,outcomes:true)
      assert_equal "proved",result["status"],result.inspect
      body = "x / y < 0 ? x / z : z / x"
      result = B.analyze(params:%w[x y z],body:body,dir:dir,outcomes:true)
      assert_equal "proved",result["status"],result.inspect
      proof = File.read(File.join(dir,result.dig("certificate","file")),encoding:"UTF-8")
      assert_includes proof,"theorem rawBranchOutcome"
      fn = RubyVM::InstructionSequence.compile("proc { |x,y,z| #{body} }",peephole_optimization:false).eval
      checks = [[1,0,3],[-1,2,0],[0,2,1],[4,2,0],[-2,3,4],[-7,-2,5]].map do |x,y,z|
        if y.zero? || (Rational(x,y).floor < 0 ? z : x).zero?
          assert_raises(ZeroDivisionError) { fn.call(x,y,z) }
          expected = '.raised "ZeroDivisionError"'
        else
          v = (Rational(x,y).floor < 0 ? Rational(x,z) : Rational(z,x)).floor
          assert_equal v,fn.call(x,y,z)
          expected = ".returned (.int (#{v}))"
        end
        "example : evalYarv emitted.length emitted (fun i => .int (if i = 0 then #{x} else if i = 1 then #{y} else #{z})) = #{expected} := by rfl"
      end
      cert = RailsFormal::GenAudit.verify(dir,"guards.lean",proof+"\n"+checks.join("\n"))
      assert_equal "proved",cert["status"],cert.inspect
    end
  end

  def test_local_assignment_outcomes
    Dir.mktmpdir do |dir|
      body = "q = x / y; q += 5; q *= y; q -= x; q /= x"
      r = B.analyze(params:%w[x y],body:body,dir:dir,outcomes:true)
      assert_equal "proved",r["status"],r.inspect
      proof = File.read(File.join(dir,r.dig("certificate","file")),encoding:"UTF-8")
      assert_includes proof,"theorem rawLocalOutcome"
      fn = RubyVM::InstructionSequence.compile("proc { |x,y| #{body} }").eval
      checks = [-9,0,7,2**72].product([-3,0,4]).map do |x,y|
        if x.zero? || y.zero?
          assert_raises(ZeroDivisionError) { fn.call(x,y) }
          expected = '.raised "ZeroDivisionError"'
        else
          value = fn.call(x,y)
          assert_equal Rational((Rational(x,y).floor + 5)*y-x,x).floor,value
          expected = ".returned (.int (#{value}))"
        end
        "example : evalYarv emitted.length emitted (fun i => if i = 0 then .int (#{x}) else if i = 1 then .int (#{y}) else .nilVal) = #{expected} := by rfl"
      end
      cert = RailsFormal::GenAudit.verify(dir,"locals.lean",proof+"\n"+checks.join("\n"))
      assert_equal "proved",cert["status"],cert.inspect
      changed = proof.gsub(/^def rawBlock .*$/) { |s| s.sub(".setlocal_WC_0 3",".setlocal_WC_0 4") }
      refute_equal proof,changed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_store.lean",changed)["status"]
      ordinary = B.analyze(params:%w[x y],body:"q = x; q /= y; q + 1",dir:dir,outcomes:true)
      assert_equal "proved",ordinary["status"],ordinary.inspect
      ["q /= x","q = q + x; q","x /= false","x ||= y","q = x; q /= y.to_f"].each do |expr|
        assert_equal "unknown",B.analyze(params:%w[x y],body:expr,dir:dir,outcomes:true)["status"],expr
      end
    end
  end

  def test_nested_outcomes_and_exception_propagation
    Dir.mktmpdir do |dir|
      body = "x / (y / z) + (x - y) * (z / x)"
      r = B.analyze(params:%w[x y z],body:body,dir:dir,outcomes:true)
      assert_equal "proved",r["status"],r.inspect
      assert_equal "integer_arithmetic_outcomes",r["scope"]
      proof = File.read(File.join(dir,r.dig("certificate","file")),encoding:"UTF-8")
      fn = RubyVM::InstructionSequence.compile("proc { |x,y,z| #{body} }").eval
      cases = [[20,-3,-4],[0,4,2],[5,4,0],[0,0,0],[-2**89,8,-3],[7,-20,3]]
      checks = cases.map do |x,y,z|
        if z.zero? || (Rational(y,z).floor).zero? || x.zero?
          assert_raises(ZeroDivisionError) { fn.call(x,y,z) }
          expected = '.raised "ZeroDivisionError"'
        else
          value = fn.call(x,y,z)
          assert_equal Rational(x,Rational(y,z).floor).floor + (x-y)*Rational(z,x).floor,value
          expected = ".returned (.int (#{value}))"
        end
        "example : evalYarv emitted.length emitted (fun i => .int (if i = 0 then #{x} else if i = 1 then #{y} else #{z})) = #{expected} := by rfl"
      end
      cert = RailsFormal::GenAudit.verify(dir,"nested.lean",proof+"\n"+checks.join("\n"))
      assert_equal "proved",cert["status"],cert.inspect
      bad = proof.sub('| none => .raised "ZeroDivisionError"','| none => .returned (.int 0)')
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"swallowed.lean",bad)["status"]
      assert_equal "proved",B.analyze(params:["x"],body:"x / 0",dir:dir,outcomes:true)["status"]
      ["x / false","x / foo()","x / 2.0","x; x / 2","x + (x == 1)"].each do |expr|
        assert_equal "unknown",B.analyze(params:["x"],body:expr,dir:dir,outcomes:true)["status"]
      end
    end
  end

  def test_modulo_agrees_with_cruby_and_floor_identity
    Dir.mktmpdir do |dir|
      result = B.analyze(params:%w[x y],body:"x % y",dir:dir)
      assert_equal "proved",result["status"],result.dig("certificate","diagnostic")
      assert_includes result["instructions"].map { |ins| ins["op"] },"opt_mod"
      proof = File.read(File.join(dir,result.dig("certificate","file")),encoding:"UTF-8")
      mod = RubyVM::InstructionSequence.compile("proc { |x,y| x % y }").eval
      values = [-(2**90),-7,-3,-1,0,1,3,7,2**90]
      checks = values.product(values).map do |x,y|
        if y.zero?
          assert_raises(ZeroDivisionError) { mod.call(x,y) }
          expected = '.raised "ZeroDivisionError"'
        else
          rem = x - y * Rational(x,y).floor
          assert_equal rem,mod.call(x,y)
          expected = ".returned (.int (#{rem}))"
        end
        "example : evalYarv emitted.length emitted (fun i => .int (if i = 0 then #{x} else #{y})) = #{expected} := by rfl"
      end
      cert = RailsFormal::GenAudit.verify(dir,"modulo.lean",proof+"\n"+checks.join("\n"))
      assert_equal "proved",cert["status"],cert.inspect
      bad = proof.sub(/^def rawBlock .*$/) { |line| line.sub('("%",16,1)','("/",16,1)') }
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_mod.lean",bad)["status"]
      ["x %= y; x + 2","y == 0 ? 1 : x % y","x / (y % 3)"].each do |body|
        r = B.analyze(params:%w[x y],body:body,dir:dir,outcomes:true)
        assert_equal "proved",r["status"],r.dig("certificate","diagnostic") || body
      end
    end
  end

  def test_dynamic_integer_division_including_zero
    Dir.mktmpdir do |dir|
      body = "(x + 1) / (y - 1)"
      r = B.analyze(params:%w[x y],body:body,dir:dir)
      assert_equal "proved",r["status"],r.inspect
      assert_includes r["instructions"].map { |ins| ins["op"] },"opt_div"
      proof = File.read(File.join(dir,r.dig("certificate","file")),encoding:"UTF-8")
      assert_includes proof,"theorem rawDivisionOutcome"
      div = RubyVM::InstructionSequence.compile("proc { |x,y| #{body} }").eval
      checks = [-(2**90),-7,0,7,2**90].product([-(2**70),-3,0,3,2**70]).map do |x,y|
        expected = if y.zero?
          assert_raises(ZeroDivisionError) { div.call(x-1,y+1) }
          '.raised "ZeroDivisionError"'
        else
          result = div.call(x-1,y+1)
          assert_equal Rational(x,y).floor,result
          ".returned (.int (#{result}))"
        end
        "example : evalYarv emitted.length emitted (fun i => .int (if i = 0 then #{x-1} else #{y+1})) = #{expected} := by rfl"
      end
      cert = RailsFormal::GenAudit.verify(dir,"compare.lean",proof+"\n"+checks.join("\n"))
      assert_equal "proved",cert["status"],cert.inspect
      bad = proof.gsub(/^def rawBlock .*$/) { |line| line.sub('("/",16,1)','("*",16,1)') }
      refute_equal proof,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_div.lean",bad)["status"]
    end
  end

  def test_fixed_divisors_and_assignment
    Dir.mktmpdir do |dir|
      ["x / -3 + 4","x /= 3; x + 1"].each do |body|
        result = B.analyze(params:["x"],body:body,dir:dir)
        assert_equal "proved",result["status"],result.inspect
      end
      ["x /= 0; x","x / false","x / (y / z)"].each do |body|
        assert_equal "unknown",B.analyze(params:%w[x y z],body:body,dir:dir)["status"]
      end
    end
  end

  def test_binds_actual_binary
    body = "42 + 1"
    evidence = RailsFormal::CrubyInsnsDef110.compile_live(body,eval_code:false)
    assert_equal Digest::SHA256.hexdigest(body),evidence["source_sha256"]
    assert_equal Digest::SHA256.hexdigest(RubyVM::InstructionSequence.compile(body).to_binary),evidence["iseq_sha256"]
    refute_equal evidence["source_sha256"],evidence["iseq_sha256"]
  end

  def test_arithmetic_and_comparisons
    Dir.mktmpdir do |dir|
      body = "!(a * 3 + b != a - b)"
      r = B.analyze(params:%w[a b],body:body,dir:dir)
      assert_equal "proved",r["status"],r.dig("certificate","diagnostic")
      proof = File.read(File.join(dir,r.dig("certificate","file")))
      assert_includes proof,"theorem rawSourceReturns"
      assert_equal "leave",r["instructions"].last["op"]
      f = RubyVM::InstructionSequence.compile("proc { |a,b| #{body} }").eval
      [-2**80,-4,-1,0,1,4,2**80].repeated_permutation(2) do |a,b|
        assert_equal a == -b,f.call(a,b)
      end
      [[".getlocal 0",".getlocal 1"], [".opt_mult",".opt_minus"], [", .leave]","]"],
       ["getlocal_WC_0 4","getlocal_WC_0 3"],['("*",16,1)','("*",0,1)'],
       [".mul ",".sub "]].each_with_index do |(from,to),i|
        altered = proof.gsub(/^def (?:emitted|rawBlock|sourceExpr) : .*$/) { |line| line.sub(from,to) }
        refute_equal proof,altered
        cert = RailsFormal::GenAudit.verify(dir,"bad#{i}.lean",altered)
        assert_equal "unknown",cert["status"]
        assert_includes cert["diagnostic"],"rfl"
      end
    end
  end

  def test_call_metadata
    RubyVM::InstructionSequence.compile("proc { |x| x+1 }").each_child do |child|
      seq = child.to_a
      B.check_block(seq,[:x])
      seq[13].find { |op| Array === op && op.first == :opt_plus }[1][:mid] = :-
      assert_raises(ArgumentError) { B.check_block(seq,[:x]) }
    end
  end

  def test_rejects_untyped_or_dynamic_expressions_without_evaluation
    Dir.mktmpdir do |dir|
      ["x + false","x / 0","x.to_s","x; 3","x = 1","raise 'bad'","x &.foo","x ? 1 : 2"].each do |body|
        assert_equal "unknown",B.analyze(params:["x"],body:body,dir:dir)["status"],body
      end
      assert_equal "unknown",B.analyze(params:["x| raise 'bad'"],body:"1",dir:dir)["status"]
      assert_empty Dir.children(dir)
    end
  end
end
