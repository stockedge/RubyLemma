require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_eval_semantics"

class YarvEvalSemanticsTest < Minitest::Test
  def analyze(source,selection:false,bytecode:false,caller_check:false,state_check:false)
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.binwrite(File.join(root,"spec","example_spec.rb"),source)
      report = RailsFormal::YarvEvalSemantics.analyze(root:root,dir:root,selection:selection,bytecode:bytecode,caller_check:caller_check,state_check:state_check)
      yield report,report.dig("coverage","sites").first,root
    end
  end

  def test_step_guard_rejects_wrong_dispatch
    decoder = RailsFormal::YarvEvalBranch.new([],[])
    %i[succ next pred].each do |method|
      node = Prism.parse("1.#{method}").value.statements.body.first
      opcode = method == :succ ? :opt_succ : :opt_send_without_block
      other = method == :succ ? :opt_send_without_block : :opt_succ
      meta = {mid:method,flag:16,orig_argc:0}
      ids = [node.receiver.node_id,node.node_id]
      [[other,meta],[opcode,meta.merge(flag:0)],[opcode,meta.merge(orig_argc:1)],
       [opcode,meta.merge(mid: :abs)],[opcode,meta,nil]].each do |bad|
        result = catch(:unsupported_branch) do
          decoder.decode_integer([[:putobject_INT2FIX_1_],bad],ids,1,node,[])
          :accepted
        end
        assert_nil result
      end
    end
  end

  def test_successor_predecessor_eval_selection
    source = 'def f(x,y); eval((x-y).succ.next < y.pred ? "x + 7" : "y * 2"); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,bytecode:true) do |_,site,dir|
      assert_equal 2,site.fetch("candidates").size
      site.fetch("candidates").each do |candidate|
        assert_equal "unobserved",candidate["observation"]
        assert_equal "unknown",candidate["execution_proof"]
      end
      cert = site.dig("selection","bytecode")
      assert_equal "proved",cert&.fetch("status"),site.inspect[0,500]
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      forged = lean.sub(".step .succ,", ".step .pred,")
      refute_equal lean,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_succ.lean",forged)["status"]
      [-2**80,-3,0,4,2**80].each do |y|
        [-4,-3,-2].each do |offset|
          x = 2*y + offset
          assert_equal (offset < -3 ? x+7 : y*2),obj.f(x,y)
        end
      end
    end
  end

  def test_integer_equality_eval_dispatch
    %i[eql? ===].each do |mid|
      node = Prism.parse("1.#{mid}(0)").value.statements.body.first
      ids = [node.receiver.node_id,node.arguments.arguments.first.node_id,node.node_id]
      decoder = RailsFormal::YarvEvalBranch.new([],{node.node_id=>[node]})
      loads = [[:putobject_INT2FIX_1_],[:putobject_INT2FIX_0_]]
      meta = {mid:mid,flag:16,orig_argc:1}
      send_op = :opt_send_without_block
      valid = decoder.comparison_programs(loads+[[send_op,meta]],ids)
      assert_equal [".push 1",".push 0",".cmp .eq"],valid.fetch(0)[1]
      [[send_op,meta.merge(mid: :==)],[send_op,meta.merge(flag:16.0)],
       [send_op,meta.merge(orig_argc:2)],[send_op,meta,nil],[:opt_eq,meta]].each do |bad|
        rejected = catch(:unsupported_branch) { decoder.comparison_programs(loads+[bad],ids) }
        assert_nil rejected
      end
    end
  end

  def test_integer_predicate_eval_metadata
    %i[zero? positive? negative? odd? even?].each do |mid|
      node = Prism.parse("1.#{mid}").value.statements.body.first
      decoder = RailsFormal::YarvEvalBranch.new([],{node.node_id=>[node]})
      ids = [node.receiver.node_id,node.node_id]
      meta = {mid:mid,flag:16,orig_argc:0}
      [meta.merge(mid: :abs),meta.merge(flag:0),meta.merge(orig_argc:1)].each do |bad|
        ops = [[:putobject_INT2FIX_1_],[:opt_send_without_block,bad]]
        assert_nil catch(:unsupported_branch) { decoder.comparison_programs(ops,ids) }
      end
    end
  end

  def test_check_before_divisor_write_is_not_sufficient
    source = <<~RUBY
      def f(x,y)
        z = 0
        if y != 0
          y -= 1
          if x / y < 0
            z = 1
          end
        end
        eval(z == 0 ? "x + 7" : "z * 2")
      end
    RUBY
    obj = Class.new { class_eval(source) }.new
    assert_raises(ZeroDivisionError) { obj.f(-7,1) }
    analyze(source,state_check:true) do |report,site,_|
      assert_equal "unknown",report["status"]
      refute_equal "proved",site.dig("caller","status")
    end
  end

  def test_guarded_division_after_write
    source = 'def f(x,y); y -= 1; if y != 0 && x / y < 0; z = 1; else; z = 0; end; eval(z == 0 ? "x + 7" : "z * 2"); end'
    obj = Class.new { class_eval(source) }.new
    stale = source.sub("y != 0","y != -1")
    assert_raises(ZeroDivisionError) { Class.new { class_eval(stale) }.new.f(-7,1) }
    analyze(stale,state_check:true) { |report,_,_| assert_equal "unknown",report["status"] }
    analyze(source,state_check:true) do |report,site,dir|
      assert_equal "proved",report["status"],site["caller"].inspect[0,600]
      lean = File.read(File.join(dir,site["caller"].fetch("file")),encoding:"UTF-8")
      [-7,0,7].product([-2,0,1,2,4]).each do |x,y|
        d = y-1
        z = x*d < 0 ? 1 : 0
        assert_equal (z.zero? ? x+7 : 2),obj.f(x,y)
        lean << "\nexample : initialWrites (#{x}) (#{y}) = some (0,[[some (#{x}),some (#{d}),some (#{z})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"updated_divisor.lean",lean)["status"]
      forged = lean.sub(".floorDiv,", ".floorMod,")
      refute_equal lean,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_updated_divisor.lean",forged)["status"]
    end
  end

  def test_integer_predicate_eval_write
    source = 'def f(x,y); x += y; if x.odd? && x.negative?; z = 1; else; z = 0; end; eval(z.zero? ? "x + 7" : "z * 2"); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,state_check:true) do |report,site,dir|
      assert_equal "proved",report["status"],site.inspect[0,400]
      lean = File.read(File.join(dir,site["caller"].fetch("file")),encoding:"UTF-8")
      [[0,-3,1],[-3,1,0],[0,0,0],[2,1,0],[-2**80,-1,1]].each do |x,y,z|
        assert_equal (z.zero? ? x+y+7 : 2),obj.f(x,y)
        lean << "\nexample : initialWrites (#{x}) (#{y}) = some (0,[[some (#{x+y}),some (#{y}),some (#{z})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"predicate_state.lean",lean)["status"]
    end
  end

  def test_division_eval_guard_dispatch
    decoder = RailsFormal::YarvEvalBranch.new([],{})
    {:/ => :opt_div, :% => :opt_mod, div: :opt_send_without_block, modulo: :opt_send_without_block}.each do |mid,opcode|
      node = Prism.parse("1.#{mid}(-3)").value.statements.body.first
      ids = [node.receiver.node_id,node.arguments.arguments.first.node_id,node.node_id]
      meta = {mid:mid,flag:16,orig_argc:1}
      ops = [[:putobject_INT2FIX_1_],[:putobject,-3],[opcode,meta]]
      assert_equal(-1,decoder.decode_integer(ops,ids,2,node,[]))
      [[opcode,meta.merge(mid: :*)],[opcode,meta.merge(orig_argc:0)],[:opt_mult,meta]].each do |bad|
        assert_nil catch(:unsupported_branch) { decoder.decode_integer(ops.take(2)+[bad],ids,2,node,[]) }
      end
      ops[1] = [:putobject,3]
      assert_nil catch(:unsupported_branch) { decoder.decode_integer(ops,ids,2,node,[]) }
    end
  end

  def test_signed_division_eval_guard
    source = 'def f(x,y); eval(x / -3 < y.modulo(5) && x.div(3) >= y % -5 ? "x + 7" : "y * 2"); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,bytecode:true) do |_,site,dir|
      cert = site.dig("selection","bytecode")
      assert_equal "proved",cert&.fetch("status"),site.inspect[0,400]
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      forged = lean.sub(".floorDiv,", ".floorMod,")
      refute_equal lean,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_division.lean",forged)["status"]
      [-2**80,-7,-3,-1,0,1,3,7,2**80].product([-6,-5,-1,0,1,5,6]).each do |x,y|
        r = y - 5 * Rational(y,5).floor
        s = y + 5 * Rational(y,-5).floor
        take = Rational(x,-3).floor < r && Rational(x,3).floor >= s
        assert_equal (take ? x+7 : y*2),obj.f(x,y)
      end
    end
  end

  def test_divisor_is_bound_to_its_comparison
    node = Prism.parse("a = 1; b = 2; a / b < 0").value.statements.body.last
    division = node.receiver
    rhs = division.arguments.arguments.first
    ids = [division.receiver.node_id,rhs.node_id,division.node_id,node.arguments.arguments.first.node_id,node.node_id]
    ops = [[:getlocal_WC_0,4],[:getlocal_WC_0,3],[:opt_div,{mid: :/,flag:16,orig_argc:1}],
           [:putobject_INT2FIX_0_],[:opt_lt,{mid: :<,flag:16,orig_argc:1}]]
    atoms = {node.node_id=>[node]}
    decode = lambda do |atom_id,divisor_id|
      guards = {atom_id=>[0,{divisor_id=>"x0_1"},node.location.start_offset]}
      RailsFormal::YarvEvalBranch.new([[:a,:b]],atoms,{},{},guards).comparison_programs(ops,ids)
    end
    assert_equal 5,decode.call(node.node_id,rhs.node_id).fetch(0).last
    assert_nil catch(:unsupported_branch) { decode.call(division.node_id,rhs.node_id) }
    assert_nil catch(:unsupported_branch) { decode.call(node.node_id,division.receiver.node_id) }
  end

  def test_computed_guarded_divisor
    source = 'def f(x,y,z); eval(y != z && x / (y-z) < x.modulo(y-z) ? "x + 7" : "y * 2"); end'
    obj = Class.new { class_eval(source) }.new
    unsafe = source.sub("y != z","y + z != 0")
    assert_raises(ZeroDivisionError) { Class.new { class_eval(unsafe) }.new.f(7,2,2) }
    analyze(unsafe,bytecode:true) do |_,site,_|
      assert_equal "unknown",site.dig("selection","status")
    end
    analyze(source,bytecode:true) do |_,site,dir|
      cert = site.dig("selection","bytecode")
      assert_equal "proved",cert&.fetch("status"),site.inspect[0,300]
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      forged = lean.sub(".sub,", ".add,")
      refute_equal lean,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_denominator.lean",forged)["status"]
      [-7,0,7].product([-3,0,3],[-3,0,3]).each do |x,y,z|
        d = y-z
        q = Rational(x,d).floor unless d.zero?
        take = !d.zero? && q < x - d*q
        assert_equal (take ? x+7 : y*2),obj.f(x,y,z)
      end
    end
  end

  def test_multiple_guarded_divisors
    source = 'def f(x,y,z); eval(y != 0 && z != 0 && x / y < x.modulo(z) ? "x + 7" : "y * 2"); end'
    obj = Class.new { class_eval(source) }.new
    missing = source.sub("z != 0 && ", "")
    unsafe = Class.new { class_eval(missing) }.new
    assert_raises(ZeroDivisionError) { unsafe.f(7,2,0) }
    analyze(missing,bytecode:true) do |_,site,_|
      assert_equal "unknown",site.dig("selection","status")
    end
    analyze(source,bytecode:true) do |_,site,dir|
      cert = site.dig("selection","bytecode")
      assert_equal "proved",cert&.fetch("status"),site.inspect[0,300]
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      forged = lean.sub(".floorMod,", ".mul,")
      refute_equal lean,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"second_divisor.lean",forged)["status"]
      [-7,0,7].product([-3,0,3],[-5,0,5]).each do |x,y,z|
        take = y != 0 && z != 0 && Rational(x,y).floor < x - z*Rational(x,z).floor
        assert_equal (take ? x+7 : y*2),obj.f(x,y,z)
      end
    end
  end

  def test_guarded_variable_division
    ["y != 0 && x / y < 0", "y.zero? || x.modulo(y) > 0"].each_with_index do |guard,i|
      source = %Q{def f(x,y); eval(#{guard} ? "x + 7" : "y * 2"); end}
      obj = Class.new { class_eval(source) }.new
      analyze(source,bytecode:true) do |_,site,dir|
        cert = site.dig("selection","bytecode")
        assert_equal "proved",cert&.fetch("status"),site.inspect[0,300]
        lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
        forged = lean.sub(/\.floor(Div|Mod),/, ".mul,")
        refute_equal lean,forged
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_variable_op.lean",forged)["status"]
        [-7,0,7].product([-3,0,3]).each do |x,y|
          take = if y.zero? then i == 1
                 elsif i.zero? then Rational(x,y).floor < 0
                 else x - y*Rational(x,y).floor > 0 end
          assert_equal (take ? x+7 : y*2),obj.f(x,y)
        end
      end
    end
  end

  def test_unsafe_variable_division
    ["x / y < 0 && y != 0", "x != 0 && x.div(y) < 0", "y.zero? && x % y < 0"].each do |guard|
      source = %Q{def f(x,y); eval(#{guard} ? "x + 7" : "y * 2"); end}
      obj = Class.new { class_eval(source) }.new
      assert_raises(ZeroDivisionError) { obj.f(-7,0) }
      analyze(source,bytecode:true) do |_,site,_|
        assert_equal "unknown",site.dig("selection","status")
        refute_equal "proved",site.dig("selection","bytecode","status")
      end
    end
  end

  def test_zero_division_eval_guard
    ["x / 0", "x.modulo(y)"].each do |expr|
      source = %Q{def f(x,y); eval(#{expr} < 1 ? "x + 7" : "y * 2"); end}
      obj = Class.new { class_eval(source) }.new
      assert_raises(ZeroDivisionError) { obj.f(-7,0) }
      analyze(source,bytecode:true) do |_,site,_|
        assert_equal "unknown",site.dig("selection","status")
      end
    end
  end

  def test_integer_predicate_eval_selection
    guards = {
      "x.negative? || (x-y).zero? && y.positive?" => ->(x,y) { x < 0 || (x == y && y > 0) },
      "x.odd? && (y+1).even?" => ->(x,y) { (x & 1) == 1 && (y & 1) == 1 }
    }
    guards.each do |guard,oracle|
      source = %Q{def f(x,y); eval(#{guard} ? "x + 7" : "y * 2"); end}
      obj = Class.new { class_eval(source) }.new
      analyze(source,bytecode:true) do |_,site,dir|
        cert = site.dig("selection","bytecode")
        assert_equal "proved",cert&.fetch("status"),site.inspect[0,400]
        lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
        forged = lean.sub(/\.cmp \.(lt|eq)/, ".cmp .gt")
        refute_equal lean,forged
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_predicate.lean",forged)["status"]
        [-2**80-1,-3,-2,0,1,2**80].product([-3,0,1,2**80]).each do |x,y|
          assert_equal (oracle.call(x,y) ? x+7 : y*2),obj.f(x,y)
        end
      end
    end
  end

  def test_integer_equality_eval_selection
    source = 'def f(x,y); eval(x.eql?(y) || x === y.succ ? "x + 7" : "y * 2"); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,bytecode:true) do |_,site,dir|
      assert_equal 2,site.fetch("candidates").size
      site.fetch("candidates").each do |candidate|
        assert_equal "unobserved",candidate["observation"]
        assert_equal "unknown",candidate["execution_proof"]
      end
      cert = site.dig("selection","bytecode")
      assert_equal "proved",cert&.fetch("status"),site.inspect[0,500]
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      forged = lean.sub(".cmp .eq", ".cmp .lt")
      refute_equal lean,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_comparison.lean",forged)["status"]
      [-2**80,-1,0,2**80].each do |y|
        [-1,0,1,2].each do |delta|
          assert_equal ([0,1].include?(delta) ? y+delta+7 : y*2),obj.f(y+delta,y)
        end
      end
    end
  end

  def test_magnitude_arithmetic_guard_in_eval
    source = 'def f(x,y); eval((x-y).abs < (y+1).magnitude ? "x + 7" : "y * 2"); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,bytecode:true) do |report,site,dir|
      cert = site.dig("selection","bytecode")
      assert_equal "proved",cert&.fetch("status"),site.inspect
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      forged = lean.sub(".magnitude,", ".positive,")
      refute_equal lean,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_abs.lean",forged)["status"]
      [[-3,3],[2,3],[0,-1],[-2**80,0]].each do |x,y|
        assert_equal ((x-y).abs < (y+1).abs ? x+7 : y*2),obj.f(x,y)
      end
    end
  end

  def test_complement_guard_preserves_branch_offsets
    source = 'def f(x,y); eval(~(x-y) < (~y).succ ? "x + 7" : "y * 2"); end'
    obj = Class.new { class_eval(source) }.new
    [-2**80,-1,0,1,2**80].repeated_permutation(2) do |x,y|
      assert_equal (x >= 2*y ? x+7 : y*2),obj.f(x,y)
    end
    analyze(source,bytecode:true) do |report,site,dir|
      cert = site.dig("selection","bytecode")
      assert_equal "proved",cert&.fetch("status"),site.inspect
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      forged = lean.sub(".negate,.step .pred", ".step .pred,.negate")
      refute_equal lean,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_order.lean",forged)["status"]
    end
  end

  def test_unary_arithmetic_guard_in_eval
    source = 'def f(x,y); eval(-(x + 1) < +y ? "x + 7" : "y * 2"); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,bytecode:true) do |report,site,dir|
      cert = site.dig("selection","bytecode")
      assert_equal "proved",cert["status"],cert.inspect
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      forged = lean.sub(".negate,", ".positive,")
      refute_equal lean,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_sign.lean",forged)["status"]
      [[-5,3],[-4,3],[2,0],[2**80,-1]].each do |x,y|
        assert_equal (x+y >= 0 ? x+7 : y*2),obj.f(x,y)
      end
    end
  end

  def test_arithmetic_guard_requires_matching_opcodes_slots_and_node_ids
    source = 'def check(x,y); (x - 2) * y < x + 3; end'
    seq = nil
    RubyVM::InstructionSequence.compile(source).each_child { |child| seq = child.to_a }
    node = Prism.parse(source).value.statements.body.first.body.body.first
    parser = RailsFormal::YarvEvalGuards.new([seq[10]])
    parser.tree(node)
    decoder = RailsFormal::YarvEvalBranch.new([seq[10]],parser.atoms)
    ops = seq[13].grep(Array)
    ids = seq[4].fetch(:node_ids)
    program = decoder.comparison_programs(ops,ids).fetch(0).last
    assert_equal [".get 0 4",".push (2)",".sub",".get 0 3",".mul",".get 0 4",".push (3)",".add",".cmp .lt"],program
    changed_ids = ids.dup
    changed_ids[0],changed_ids[5] = ids[5],ids[0]
    assert_throws(:unsupported_branch) { decoder.comparison_programs(ops,changed_ids) }
    [[0,ops[3]],[2,ops[7]],[4,[:opt_mult,{mid: :*,flag:16,orig_argc:2}]]].each do |pos,bad|
      changed = ops.dup
      changed[pos] = bad
      assert_throws(:unsupported_branch) { decoder.comparison_programs(changed,ids) }
    end
  end

  def test_equality_guards_straddle_write
    source = <<~RUBY
      def f(x,y)
        if x.eql?(y); z = 1; else; z = 0; end
        x += y
        if x === y; z += 2; end
        eval(z == 0 ? "x + 7" : "z * 2")
      end
    RUBY
    obj = Class.new { class_eval(source) }.new
    analyze(source,state_check:true) do |report,site,dir|
      assert_equal "proved",report["status"],site.inspect[0,400]
      lean = File.read(File.join(dir,site["caller"].fetch("file")),encoding:"UTF-8")
      [[1,2,0],[2,2,1],[0,2,2],[0,0,3]].each do |x,y,z|
        assert_equal (z.zero? ? x+y+7 : z*2),obj.f(x,y)
        lean << "\nexample : initialWrites (#{x}) (#{y}) = some (0,[[some (#{x+y}),some (#{y}),some (#{z})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"both_guards.lean",lean)["status"]
    end
  end

  def test_equality_guard_write_order
    ["if x.eql?(y); z = 1; else; z = 0; end; x += y",
     "x += y; if x === y; z = 1; else; z = 0; end"].each_with_index do |body,i|
      source = %Q{def f(x,y); #{body}; eval(z == 0 ? "x + 7" : "z * 2"); end}
      obj = Class.new { class_eval(source) }.new
      analyze(source,state_check:true) do |report,site,dir|
        assert_equal "proved",report["status"],site.inspect[0,400]
        lean = File.read(File.join(dir,site["caller"].fetch("file")),encoding:"UTF-8")
        [[0,3],[3,3],[-1,-1],[0,0],[2**80,-2**80]].each do |x,y|
          z = (i.zero? ? x == y : x.zero?) ? 1 : 0
          assert_equal (z.zero? ? x+y+7 : 2),obj.f(x,y)
          lean << "\nexample : initialWrites (#{x}) (#{y}) = some (0,[[some (#{x+y}),some (#{y}),some (#{z})]]) := by rfl\n"
        end
        assert_equal "proved",RailsFormal::GenAudit.verify(dir,"ordered_state.lean",lean)["status"]
        forged = lean.sub(".cmp .eq", ".cmp .lt")
        refute_equal lean,forged
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_test.lean",forged)["status"]
      end
    end
  end

  def test_complement_guard_after_write
    source = 'def f(x,y); x += y; if ~x < y && x != 0; z = 1; else; z = 0; end; eval(z == 0 ? "x + 7" : "z * 2"); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,state_check:true) do |report,site,dir|
      assert_equal "proved",report["status"],site.inspect
      lean = File.read(File.join(dir,site["caller"].fetch("file")),encoding:"UTF-8")
      [[0,0],[-2,1],[-3,1],[4,-1],[-2**80,2**80]].each do |x,y|
        a = x+y
        z = x+2*y >= 0 && a != 0 ? 1 : 0
        assert_equal (z.zero? ? a+7 : 2),obj.f(x,y)
        lean << "\nexample : initialWrites (#{x}) (#{y}) = some (0,[[some (#{a}),some (#{y}),some (#{z})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"complement_state.lean",lean)["status"]
    end
  end

  def test_arithmetic_guard_after_writes
    source = 'def adjust(x,y); x += y; if (x - 2) * (y + 1) < y * y - x && x + y != 3; z = 0 - x; else; z = x; end; eval(z == 0 ? "x + 7" : "z * 2"); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,state_check:true) do |report,site,dir|
      assert_equal "proved",report["status"],site.inspect
      lean = File.read(File.join(dir,site["caller"].fetch("file")),encoding:"UTF-8")
      bad = lean.sub(/let code : List EvalUpdated.Op .*$/) { |line| line.sub(".mul",".add") }
      refute_equal lean,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_product.lean",bad)["status"]
      [[0,-5],[8,-5],[-4,1],[1,1],[2,0],[2**80,-1]].each do |x,y|
        a = x+y
        # Expand the inequality independently of Ruby's operator tree.
        z = x*y + 2*x < 2 && x+2*y != 3 ? -a : a
        assert_equal (z.zero? ? 7 : z*2),obj.adjust(x,y)
        lean << "\nexample : initialWrites (#{x}) (#{y}) = some (0,[[some (#{a}),some (#{y}),some (#{z})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"products.lean",lean)["status"]
    end
  end

  def test_arithmetic_guard_in_return_and_eval_argument
    source = 'def f(x,y); return 42 if x * 2 - y < y + 1; eval(x + y * 2 >= (x - 1) * y ? "x + 7" : "y * 2"); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,state_check:true) do |report,site,dir|
      assert_equal "proved",report["status"],site.inspect
      lean = File.read(File.join(dir,site["caller"].fetch("file")),encoding:"UTF-8")
      [[1,2],[3,1],[8,3],[5,5]].each do |x,y|
        skip = x <= y
        first = x+3*y >= x*y
        assert_equal (skip ? 42 : first ? x+7 : 2*y),obj.f(x,y)
        bytes = (first ? "x + 7" : "y * 2").bytes
        expected = skip ? "none" : "some #{bytes.inspect}"
        lean << "\nexample : (callerResult #{x} #{y}).map Prod.fst = #{expected} := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"arithmetic_caller.lean",lean)["status"]
    end
  end

  def test_arithmetic_guard_rejects_unmodeled_operations
    ["x / y","x + side_effect(y)","(x = y)","(x; y)"].each do |expr|
      guard = Prism.parse("#{expr} < 3").value.statements.body.first
      assert_throws(:unsupported) { RailsFormal::YarvEvalGuards.new([[:x,:y]]).tree(guard) }
    end
  end

  def test_write_short_circuit_trace_and_mutations
    source = 'def adjust(x,y); x += y; if (x < 0 && y > 0) || x == 3; z = 0 - x; else; z = x; end; eval(z == 0 ? "x + 7" : "z * 2"); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,state_check:true) do |report,site,dir|
      assert_equal "proved",report["status"],site.inspect
      lean = File.read(File.join(dir,site["caller"].fetch("file")),encoding:"UTF-8")
      [lean.sub(/\.test \d+ \[/,".test 999 ["),lean.sub(".dup,.branch",".pop,.branch")].each_with_index do |bad,i|
        refute_equal lean,bad
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_guard#{i}.lean",bad)["status"]
      end
      [[-4,1],[-3,-1],[1,2],[0,0]].each do |x,y|
        ops = []
        trace = TracePoint.new(:c_call) do |event|
          ops << event.method_id if event.defined_class == Integer && [:<,:>,:==].include?(event.method_id)
        end
        actual = trace.enable(target_thread:Thread.current) { obj.adjust(x,y) }
        assert_equal :==,ops.pop # comparison selecting the eval string
        sum = x+y
        expected = sum.negative? ? (y.positive? ? [:<,:>] : [:<,:>,:==]) : [:<,:==]
        assert_equal expected,ops
        z = (sum.negative? && y.positive?) || sum == 3 ? -sum : sum
        assert_equal (z.zero? ? 7 : z*2),actual
        offsets = ops.map { |op| source.index({:< => "x < 0", :> => "y > 0", :== => "x == 3"}.fetch(op)) }
        lean << "\nexample : visitedGuards (#{x}) (#{y}) = some #{offsets.inspect} := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"observed_guards.lean",lean)["status"]
    end
  end

  def test_write_short_circuit_negated_unless
    source = 'def f(x,y,flag); x += y; unless !flag || (x >= 0 && y != 2); x -= 3; end; eval(x < 0 ? "x" : "1"); end'
    analyze(source,state_check:true) do |report,site,_|
      assert_equal "proved",report["status"],site.inspect
    end
  end

  def test_write_short_circuit_rejects_effectful_rhs
    source = 'def f(x,flag); x += 2; x -= 3 if flag && side_effect(x); eval(x < 0 ? "x" : "1"); end'
    analyze(source,state_check:true) do |report,site,_|
      assert_equal "unknown",report["status"]
      assert_equal "unknown",site["caller"]["status"]
    end
  end

  def test_updated_guard_reads_current_parameter
    source = 'def adjust(x,y); x += y; if x < 0; z = 0 - x; else; z = x; end; eval(z == 0 ? "x + 7" : "z * 2"); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,state_check:true) do |report,site,dir|
      assert_equal "proved",report["status"],site.inspect
      lean = File.read(File.join(dir,site["caller"].fetch("file")),encoding:"UTF-8")
      stale = lean.sub("pack current","pack frame")
      refute_equal lean,stale
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"stale.lean",stale)["status"]
      [[-2,3],[2,-3],[7,-7],[2**63-1,1],[-(2**63),-1]].each do |x,y|
        z = (x+y).abs
        assert_equal (z.zero? ? 7 : z*2),obj.adjust(x,y)
        lean << "\nexample : initialWrites (#{x}) (#{y}) = some (0,[[some (#{x+y}),some (#{y}),some (#{z})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"current.lean",lean)["status"]
    end
  end

  def test_updated_guard_reads_joined_local
    source = 'def f(x,y,flag); if flag; z = x + y; else; z = x - y; end; if z < y; x += z; else; x -= z; end; eval(x == 0 ? "z + 7" : "x * 2"); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,state_check:true) do |report,site,dir|
      assert_equal "proved",report["status"],site.inspect
      lean = File.read(File.join(dir,site["caller"].fetch("file")),encoding:"UTF-8")
      [-3,0,4].product([2,-1],[true,false]).each do |x,y,flag|
        z = flag ? x+y : x-y
        out = z < y ? x+z : x-z
        assert_equal (out.zero? ? z+7 : out*2),obj.f(x,y,flag)
        lean << "\nexample : initialWrites (#{x}) (#{y}) #{flag} = some (0,[[some (#{out}),some (#{y}),none,some (#{z})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"dependent.lean",lean)["status"]
    end
  end

  def test_updated_guard_rejects_partial_initialization
    source = 'def f(x,flag); z = x if flag; x += 2 if z < 0; eval(x < 0 ? "x" : "1"); end'
    analyze(source,state_check:true) do |report,site,_|
      assert_equal "unknown",report["status"]
      assert_equal "unknown",site["caller"]["status"]
    end
  end

  def test_conditional_write_join
    source = 'def adjust(x,y); if x < y; z = y - x; else; z = x - y; end; x += z; eval(z == 0 ? "x + 7" : "z * 2"); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,state_check:true) do |report,site,dir|
      cert = site["caller"]
      assert_equal "proved",report["status"],cert.inspect
      assert_equal true,cert["conditional_writes"]
      assert_equal %w[z x],cert["writes"]
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      bad = lean.sub(/\.branch b\d+ false/) { |branch| branch.sub("false","true") }
      refute_equal lean,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"inverted_writes.lean",bad)["status"]
      [[-2,4],[1,1],[5,2]].each do |x,y|
        z = (x-y).abs
        assert_equal (z.zero? ? x+7 : z*2),obj.adjust(x,y)
        lean << "\nexample : initialWrites (#{x}) (#{y}) = some (0,[[some (#{x+z}),some (#{y}),some (#{z})]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"joined.lean",lean)["status"]
    end
  end

  def test_conditional_write_unless
    analyze('def f(x,flag); x += 2 unless flag; eval(x < 0 ? "x" : "1"); end',state_check:true) do |report,site,_|
      assert_equal "proved",report["status"],site.inspect
      assert_equal true,site["caller"]["conditional_writes"]
    end
  end

  def test_conditional_write_nested_unless
    source = 'def f(x,a,b,c); unless a; x += 11; else; unless b; x -= 4; else; x *= 2 unless c; end; end; eval(x < 0 ? "x" : "1"); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,state_check:true) do |report,site,dir|
      assert_equal "proved",report["status"],site.inspect
      lean = File.read(File.join(dir,site["caller"].fetch("file")),encoding:"UTF-8")
      [false,true].repeated_permutation(3) do |a,b,c|
        x = -3
        expected = !a ? x+11 : !b ? x-4 : c ? x : x*2
        assert_equal (expected.negative? ? expected : 1),obj.f(x,a,b,c)
        lean << "\nexample : initialWrites (#{x}) #{a} #{b} #{c} = some (0,[[some (#{expected}),none,none,none]]) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"nested.lean",lean)["status"]
    end
  end

  def test_conditional_write_rejects_malformed_jumps
    source = 'def adjust(x,y); if x < y; z = y - x; else; z = x - y; end; x += z; eval(z == 0 ? "x + 7" : "z * 2"); end'
    prefix = Prism.parse(source).value.statements.body.first.body.body.take(2)
    seq = nil
    RubyVM::InstructionSequence.compile(source).each_child { |child| seq = child.to_a }
    decode = lambda do |code|
      catch(:invalid_scope) { RailsFormal::YarvEvalWritePath.new(code,prefix,{"x0_2"=>"Int","x0_0"=>"Int"}) }
    rescue KeyError
      nil
    end
    assert_instance_of RailsFormal::YarvEvalWritePath,decode.call(seq)
    [:branchunless,:jump].each do |op|
      original = seq[13].grep(Array).find { |i| i.first == op }
      [[op],[op,:missing],[*original,0]].each do |bad|
        changed = seq.dup
        changed[13] = seq[13].map { |item| item == original ? bad : item }
        refute_kind_of RailsFormal::YarvEvalWritePath,decode.call(changed),bad.inspect
      end
    end
  end

  def test_conditional_write_missing_arm
    analyze('def f(x,flag); z = x if flag; eval(z < 0 ? "z" : "1"); end',state_check:true) do |report,site,_|
      assert_equal "unknown",report["status"]
      assert_equal "unknown",site["caller"]["status"]
    end
  end

  def test_state_updates_before_guard_and_candidate
    source = 'def adjust(x,y); z = x * 2; x += y; z -= x; return 99 if z < 0; eval(z == 0 ? "x + 7" : "z * 2"); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,state_check:true) do |report,site,dir|
      cert = site["caller"]
      assert_equal "proved",report["status"],cert.inspect
      assert_equal "stateAgreement0",cert["theorem"]
      assert_equal %w[z x z],cert["writes"]
      assert_equal %w[x0_0 x0_1],cert["inputs"].keys
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      [[2,3,99,nil],[4,4,15,"x + 7"],[6,2,8,"z * 2"]].each do |x,y,result,body|
        scripts = []
        trace = TracePoint.new(:script_compiled) { |e| scripts << e.eval_script }
        assert_equal result,trace.enable(target_thread:Thread.current) { obj.adjust(x,y) }
        assert_equal [body].compact,scripts
        expected = body ? "(some #{body.bytes.inspect})" : "none"
        lean << "\nexample : (stateResult #{x} #{y}).map (fun r => r.map Prod.fst) = some #{expected} := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"updates.lean",lean)["status"]
      bad = lean.sub(/def initialWrites .*$/) { |line| line.sub(".add",".sub") }
      refute_equal lean,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_update.lean",bad)["status"]
    end
  end

  def test_state_rejects_unknown_write
    analyze('def adjust(x); x = custom(x); eval(x > 0 ? "x + 1" : "x - 1"); end',state_check:true) do |report,site|
      assert_equal "proved",site.dig("selection","bytecode","status")
      assert_equal "unknown",site.dig("caller","status")
      assert_equal "unknown",report["status"]
    end
  end

  def test_state_repeated_writes_and_boolean_parameter
    source = 'def adjust(x,flag); x *= 3; x += 1; return 0 unless flag; eval(x < 0 ? "1" : "2"); end'
    analyze(source,state_check:true) do |report,site,dir|
      cert = site["caller"]
      assert_equal "proved",report["status"],cert.inspect
      assert_equal %w[Int Bool],cert["inputs"].values
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      lean << "\nexample : stateResult 1 false = some none := by rfl\n"
      lean << "example : (stateResult 0 true).map (fun r => r.map Prod.fst) = some (some [50]) := by rfl\n"
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"flag.lean",lean)["status"]
    end
  end

  def test_caller_early_returns_and_reversed_condition
    source = 'def adjust(x,enabled); return 99 if x < 0; return 42 unless enabled; eval(x == 0 ? "x + 7" : "x * 2"); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,caller_check:true) do |report,site,dir|
      cert = site["caller"]
      assert_equal "proved",report["status"],cert.inspect
      assert_equal "callerAgreement0",cert["theorem"]
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      [[-1,true,99,nil],[0,false,42,nil],[0,true,7,"x + 7"],[2,true,4,"x * 2"]].each do |x,flag,y,script|
        actual = []
        trace = TracePoint.new(:script_compiled) { |e| actual << e.eval_script }
        assert_equal y,trace.enable(target_thread:Thread.current) { obj.adjust(x,flag) }
        assert_equal [script].compact,actual
        expected = script ? "some #{script.bytes.inspect}" : "none"
        lean << "\nexample : (callerResult (#{x}) #{flag}).map Prod.fst = #{expected} := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"runtime.lean",lean)["status"]
      bad = lean.sub(/def prefixCode .*$/) { |l| l.sub(".branch false",".branch true") }
      refute_equal lean,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"inverted.lean",bad)["status"]
    end
  end

  def test_caller_outer_if_skips_eval
    source = 'def adjust(x); if x > 0; eval(x == 1 ? "x + 1" : "x - 1"); else 0; end; end'
    analyze(source,caller_check:true) do |report,site,dir|
      assert_equal "proved",report["status"],site.inspect
      lean = File.read(File.join(dir,site["caller"]["file"]),encoding:"UTF-8")
      lean << "\nexample : callerResult 0 = none := by rfl\nexample : (callerResult 1).isSome = true := by rfl\n"
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"outer.lean",lean)["status"]
    end
  end

  def test_caller_assignment_is_unknown
    analyze('def adjust(x); x += 1; eval(x > 0 ? "x + 1" : "x - 1"); end',caller_check:true) do |report,site|
      assert_equal "proved",site.dig("selection","bytecode","status")
      assert_equal "unknown",site.dig("caller","status")
      assert_equal "unknown",report["status"]
    end
  end

  def test_integer_branches_and_tampering
    source = 'def choose(x,flag); eval(flag ? "x += 3" : "y = x * 2; x = y - 1"); [x,flag]; end'
    obj = Class.new { class_eval(source) }.new
    assert_equal [10,true],obj.choose(7,true)
    assert_equal [13,false],obj.choose(7,false)
    analyze(source) do |report,site,dir|
      assert_equal "proved",report["status"],site.inspect
      assert_equal "unknown",report["project_proof"]
      assert_equal "preservesSite0",site.dig("translation","theorem")
      assert_equal [["x"],["x"]],site["candidates"].map { |c| c.dig("translation","outer_writes") }
      lean = File.read(File.join(dir,"eval_site_0.lean"),encoding:"UTF-8")
      [lean.sub(",.add,",",.sub,"),lean.sub(/def obligations .*?\[120/){ |s| s.sub("[120","[121") }].each_with_index do |bad,i|
        refute_equal lean,bad
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad#{i}.lean",bad)["status"]
      end
    end
  end

  def test_partial_translation
    analyze(%q{def f(x); eval(x ? "x += 1" : "raise 'never'"); end}) do |report,site|
      assert_equal "unknown",report["status"]
      assert_equal "proved",site["model_status"]
      assert_equal %w[proved unknown],site["candidates"].map { |c| c.dig("translation","status") }
      refute site["translation"].key?("theorem")
    end
  end

  def test_external_binding
    analyze('def f(env); eval("1",env); end') do |report,site|
      assert_equal "unknown",report["status"]
      assert_equal "unsupported_scope",site.dig("translation","reason")
    end
  end

  def test_duplicate_constant_in_unexecuted_block
    analyze('raise "never"; it { if false; eval(flag ? "1" : "1"); end }') do |report,site|
      assert_equal "proved",report["status"],site.inspect
      assert_equal 1,site["candidates"].size
      assert_equal "unknown",site["candidates"].first["execution_proof"]
    end
  end

  def test_shadowing_preserves_both_frames
    source = 'x = 3; [1].map { |x| eval("x") }'
    assert_equal [[[:x],[:x]],false],RailsFormal::YarvEvalSemantics.scopes(source).values.first
  end

  def test_concatenated_guards_use_the_same_input_and_reject_reversed_path
    source = 'def adjust(x); eval("x " + (x > 0 ? "+= " : "-= ") + (x == 0 ? "2" : "1")); x; end'
    obj = Class.new { class_eval(source) }.new
    assert_equal [-2,-2,2],[-1,0,1].map { |x| obj.adjust(x) }
    analyze(source,selection:true) do |report,site,dir|
      assert_equal "proved",report["status"]
      selection = site.fetch("selection")
      assert_equal "proved",selection["status"],selection.inspect
      assert_equal({"x0_0"=>"Int"},selection["inputs"])
      lean = File.read(File.join(dir,selection.fetch("file")),encoding:"UTF-8")
      assert_includes lean,"decide (x0_0 > (0 : Int))"
      assert_includes lean,"decide (x0_0 = (0 : Int))"
      bad = lean.sub(/g\d+ = true/) { |term| term.sub("true","false") }
      refute_equal lean,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_path.lean",bad)["status"]
    end
  end

  def test_unsupported_guard_does_not_inherit_translation
    analyze('def f(x); eval((x += 1) > 0 ? "x + 1" : "x - 1"); end',selection:true) do |report,site|
      assert_equal "unknown",report["status"]
      assert_equal "proved",site.dig("translation","status")
      assert_equal "unknown",site.dig("selection","status")
    end
  end

  def test_incompatible_guard_and_body_types
    analyze('def f(x); eval(x ? "x + 1" : "0"); end') do |_,site|
      assert_equal "unknown",site.dig("selection","status")
    end
  end

  def compare_case(source,examples)
    obj = Class.new { class_eval(source) }.new
    analyze(source,selection:true) do |report,site,dir|
      assert_equal "proved",report["status"],site.inspect
      lean = File.read(File.join(dir,site.fetch("selection").fetch("file")),encoding:"UTF-8")
      yield lean if block_given?
      examples.each do |x,expected|
        assert_equal expected,obj.adjust(x)
        lean << "\nexample : ((evaluatedSite0 (#{x})).2.map Prod.fst) = some (#{expected}) := by rfl\n"
      end
      cert = RailsFormal::GenAudit.verify(dir,"compare.lean",lean)
      assert_equal "proved",cert["status"],cert.inspect
    end
  end

  def test_short_circuit_selection_and_offsets
    source = 'def adjust(x); eval((!(x < 0) && x < 3 || x == 7) ? "x + 10" : "x - 1"); end'
    obj = Class.new { class_eval(source) }.new
    compare_case(source,{-1=>-2,0=>10,2=>12,3=>2,7=>17}) do |lean|
      a,b,c = ["x < 0","x < 3","x == 7"].map { |text| source.index(text) }
      {-1=>[a,c],0=>[a,b],3=>[a,b,c],7=>[a,b,c]}.each do |x,trace|
        calls = []
        observer = TracePoint.new(:c_call) do |event|
          calls << event.method_id if event.defined_class == Integer && [:<,:==].include?(event.method_id)
        end
        observer.enable(target_thread:Thread.current) { obj.adjust(x) }
        assert_equal trace.map { |offset| offset == c ? :== : :< },calls
        lean << "\nexample : (EvalGuard.run (guardTree0 (#{x}))).2 = #{trace.inspect} := by rfl\n"
      end
    end
  end

  def test_keyword_precedence
    compare_case('def adjust(x); eval((not (x < 0 or x == 2) and x < 4) ? "10" : "20"); end',
                 {-1=>20,0=>10,2=>20,3=>10,4=>20})
  end

  def test_short_circuit_does_not_approve_side_effects
    source = 'def adjust(x); eval((x > 0 || (x += 1) > 0) ? "x" : "0"); end'
    obj = Class.new { class_eval(source) }.new
    assert_equal [2,1],[2,0].map { |x| obj.adjust(x) }
    analyze(source,selection:true) do |report,site|
      assert_equal "unknown",report["status"]
      assert_equal "unknown",site.dig("selection","status")
    end
  end

  def test_case_first_match_and_exclusive_upper_bound
    compare_case('def adjust(x); eval(case x; when -2...1, 4 then "x + 10"; when 0..4 then "x + 20"; else "x - 1"; end); end',
                 {-3=>-4,-2=>8,0=>10,1=>21,3=>23,4=>14,5=>4})
  end

  def test_open_ranges_and_subjectless_case
    compare_case('def adjust(x); eval(case x; when ...0 then "1"; when 2.. then "2"; else "3"; end); end',
                 {-1=>1,0=>3,1=>3,2=>2})
    compare_case('def adjust(x); eval(case; when x < 0, x == 2 then "x + 1"; else "x - 1"; end); end',
                 {-1=>0,0=>-1,2=>3})
  end

  def test_custom_case_equality_is_unknown
    analyze('def f(x); eval(case x; when custom() then "1"; else "2"; end); end',selection:true) do |report,site|
      assert_equal "unknown",report["status"]
      assert_equal "unknown",site.dig("selection","status")
    end
  end

  def test_compiled_short_circuit_and_inverted_branch
    source = 'def adjust(x); eval((!(x < 0) && x < 3 || x == 7) ? "x + 10" : "x - 1"); end'
    analyze(source,bytecode:true) do |report,site,dir|
      cert = site.dig("selection","bytecode")
      assert_equal "proved",report["status"],cert.inspect
      assert_equal "compiledSite0",cert["theorem"]
      assert_equal "unknown",report["project_proof"]
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      bad = lean.sub(".branch false",".branch true")
      refute_equal lean,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_branch.lean",bad)["status"]
    end
  end

  def test_missing_compiled_call_cannot_claim_bytecode
    source = 'def f(x); if false; eval(x > 0 ? "x + 1" : "x - 1"); end; end'
    analyze(source,bytecode:true) do |report,site|
      assert_equal "proved",site.dig("selection","status")
      assert_equal "unknown",site.dig("selection","bytecode","status")
      assert_equal "unknown",report["status"]
    end
  end

  def test_compiled_operands_across_frames
    source = 'def adjust(x,y); [1].map { |z| eval(z >= x && x != y ? "x + y" : "x - y") }.first; end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,bytecode:true) do |report,site,dir|
      cert = site.dig("selection","bytecode")
      assert_equal "proved",report["status"],cert.inspect
      assert_equal 6,cert["operand_instructions"]
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      [[-2,3,1],[1,1,0],[2,3,-1]].each do |x,y,result|
        assert_equal result,obj.adjust(x,y)
        scripts = []
        trace = TracePoint.new(:script_compiled) { |e| scripts << e.eval_script }
        trace.enable(target_thread:Thread.current) { obj.adjust(x,y) }
        assert_equal 1,scripts.size
        lean << "\nexample : ((decodedCode 1 (#{x}) (#{y})).bind EvalBranch.execute).map Prod.fst = some #{scripts.first.bytes.inspect} := by rfl\n"
        lean << "example : (evaluatedSite0 1 (#{x}) (#{y})).2.map Prod.fst = some (#{result}) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"frames.lean",lean)["status"]
      [lean.sub(".get 1 4,.cmp .ge",".get 1 3,.cmp .ge"),lean.sub(".cmp .neq",".cmp .eq")].each_with_index do |bad,i|
        refute_equal lean,bad
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_operand#{i}.lean",bad)["status"]
      end
    end
  end

  def test_compiled_boolean_read_and_branch_share_node_id
    source = 'def f(x,flag); [1].map { |z| [2].map { |q| eval(flag && x < q ? "x + z" : "x - q") } }; end'
    obj = Class.new { class_eval(source) }.new
    assert_equal [[2]],obj.f(1,true)
    assert_equal [[-1]],obj.f(1,false)
    analyze(source,bytecode:true) do |report,site,dir|
      cert = site.dig("selection","bytecode")
      assert_equal "proved",report["status"],cert.inspect
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      assert_includes lean,"EvalOperand.run frames [.get 2 3]"
      assert_includes lean,"EvalOperand.run frames [.get 2 4,.get 0 3,.cmp .lt]"
    end
  end

  def test_compiled_elsif_skips_later_guard
    source = 'def adjust(x); eval(if x < 0; "x - 1"; elsif x == 0; "x + 7"; else; "x * 2"; end); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,bytecode:true) do |report,site,dir|
      cert = site.dig("selection","bytecode")
      assert_equal "proved",report["status"],cert.inspect
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      a,b = source.index("x <"),source.index("x ==")
      {-2=>[-3,[a]],0=>[7,[a,b]],3=>[6,[a,b]]}.each do |x,(expected,offsets)|
        calls = []
        observer = TracePoint.new(:c_call) do |event|
          calls << event.method_id if event.defined_class == Integer && [:<,:==].include?(event.method_id)
        end
        assert_equal expected,observer.enable(target_thread:Thread.current) { obj.adjust(x) }
        assert_equal offsets.map { |n| n == a ? :< : :== },calls
        lean << "\nexample : ((decodedCode (#{x})).bind EvalBranch.execute).map Prod.snd = some #{offsets.inspect} := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"paths.lean",lean)["status"]
    end
  end

  def test_compiled_concatenation_order
    source = 'def adjust(x); eval("x " + (x > 0 ? "+ " : "- ") + (x == 0 ? "2" : "1")); end'
    analyze(source,bytecode:true) do |report,site,dir|
      cert = site.dig("selection","bytecode")
      assert_equal "proved",report["status"],cert.inspect
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      bad = lean.sub(".bytes (left ++ right)",".bytes (right ++ left)")
      refute_equal lean,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"reversed.lean",bad)["status"]
    end
  end

  def test_bytecode_case_intervals_and_priority
    source = 'def adjust(x); eval(case x; when -2...1, 4 then "x + 10"; when 0..4 then "x + 20"; else "x - 1"; end); end'
    analyze(source,bytecode:true) do |report,site,dir|
      cert = site.dig("selection","bytecode")
      assert_equal "proved",report["status"],cert.inspect
      assert_equal 0,cert["checked_dispatch_tables"]
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      bad = lean.sub(".interval (some (-2)) (some (1)) true",".interval (some (-2)) (some (1)) false")
      refute_equal lean,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"closed.lean",bad)["status"]
    end
  end

  def test_bytecode_case_integer_table_and_wrong_target
    source = 'def adjust(x); eval(case x; when -2, 4 then "x + 10"; when 0, 1 then "x + 20"; else "x - 1"; end); end'
    analyze(source,bytecode:true) do |report,site|
      cert = site.dig("selection","bytecode")
      assert_equal "proved",report["status"],cert.inspect
      assert_equal 1,cert["checked_dispatch_tables"]
    end
    seq = nil
    RubyVM::InstructionSequence.compile(source).each_child { |c| seq = c.to_a }
    labels = {}
    ops = []
    seq[13].each do |op|
      labels[op] = ops.size if Symbol === op
      ops << op if Array === op
    end
    pc = ops.index { |op| op.first == :opt_case_dispatch }
    ops[pc][1][1] = ops[pc][2]
    decoder = RailsFormal::YarvEvalBranch.new([], {})
    assert_throws(:unsupported_branch) { decoder.dispatch(ops,labels,pc) }
  end

  def test_dispatch_preserves_first_duplicate_and_default
    source = 'def adjust(x); eval(case x; when -2, 4 then "x + 10"; when 4, 1 then "x + 20"; else "x - 1"; end); end'
    obj = Class.new { class_eval(source) }.new
    assert_equal [14,21,8],[4,1,9].map { |x| obj.adjust(x) }
    analyze(source,bytecode:true) do |report,site,dir|
      cert = site.dig("selection","bytecode")
      assert_equal "proved",report["status"],cert.inspect
      assert_equal ["dispatchAgreement0"],cert["dispatch_theorems"]
      assert_equal ["relocatedDispatch0"],cert["relocation_theorems"]
      assert_equal ["dispatchStack0"],cert["stack_theorems"]
      assert_equal ["dispatchRun0"],cert["path_theorems"]
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      line = lean.lines.find { |l| l.start_with?("def dispatch0 ") }
      targets = line.scan(/\(4,(\d+)\)/).flatten
      assert_equal 3,targets.size
      assert_equal targets[0],targets[1]
      refute_equal targets[0],targets[2]
      wrong_key = line.sub("(4,#{targets[0]})","(4,#{targets[2]})")
      wrong_miss = line.sub(/\],(\d+),\[/) { "],#{Regexp.last_match(1).to_i+1},[" }
      [wrong_key,wrong_miss].each_with_index do |bad,i|
        refute_equal line,bad
        result = RailsFormal::GenAudit.verify(dir,"bad_table#{i}.lean",lean.sub(line,bad))
        assert_equal "unknown",result["status"]
      end
      starts = lean.lines.find { |l| l.start_with?("def rawStarts ") }
      shifted = starts.sub(/\b#{targets.first}\b/,(targets.first.to_i+1).to_s)
      refute_equal starts,shifted
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"shifted.lean",lean.sub(starts,shifted))["status"]
      path = lean.lines.find { |l| l.start_with?("def dispatchSeen0 ") }
      reversed = path.sub(/\[(\d+), (\d+)\]/) { "[#{Regexp.last_match(2)}, #{Regexp.last_match(1)}]" }
      refute_equal path,reversed
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_order.lean",lean.sub(path,reversed))["status"]
    end

  end

  def test_two_dispatches_relocated_in_one_argument
    source = 'def adjust(x); eval((case x; when 1 then "x + "; when 2 then "x - "; else "x * "; end) + (case x; when 0 then "3"; when 2 then "5"; else "7"; end)); end'
    obj = Class.new { class_eval(source) }.new
    assert_equal [0,8,-3,21],[0,1,2,3].map { |x| obj.adjust(x) }
    analyze(source,bytecode:true) do |report,site,dir|
      cert = site.dig("selection","bytecode")
      assert_equal "proved",report["status"],cert.inspect
      assert_equal %w[relocatedDispatch0 relocatedDispatch1],cert["relocation_theorems"]
      assert_equal %w[dispatchStack0 dispatchStack1],cert["stack_theorems"]
      assert_equal %w[dispatchRun0 dispatchRun1],cert["path_theorems"]
      assert_equal [%w[reachesDispatch0 resumeDispatch0],%w[reachesDispatch1 resumeDispatch1]],cert["entry_theorems"]
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      bad = lean.sub(".branch true dest => .branch dest",".branch true dest => .branch (dest + 1)")
      refute_equal lean,bad
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_pc.lean",bad)["status"]
      missing = lean.sub("(pc,_::s) => some (pc+1,s)","(pc,v::s) => some (pc+1,v::s)")
      extra = lean.sub("some (pc+1,s)","some (pc+1,s.drop 1)")
      [missing,extra].each_with_index do |broken,index|
        refute_equal lean,broken
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"broken_stack#{index}.lean",broken)["status"]
      end
      short = lean.sub("fuel+1+2*visited.length+1","fuel+1+2*visited.length")
      refute_equal lean,short
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"one_step_short.lean",short)["status"]
    end
  end

  def test_dispatch_reachability_from_conditional_entry
    source = 'def adjust(x); eval(x < 0 ? "x - 1" : (case x; when 0 then "x + 7"; when 1 then "x + 3"; else "x * 2"; end)); end'
    obj = Class.new { class_eval(source) }.new
    analyze(source,bytecode:true) do |report,site,dir|
      cert = site.dig("selection","bytecode")
      assert_equal "proved",report["status"],cert.inspect
      assert_equal [%w[reachesDispatch0 resumeDispatch0]],cert["entry_theorems"]
      lean = File.read(File.join(dir,cert.fetch("file")),encoding:"UTF-8")
      {-2=>[-3,false],0=>[7,true],1=>[4,true],3=>[6,true]}.each do |x,(result,hit)|
        assert_equal result,obj.adjust(x)
        lean << "\nexample : (checkpoint0 (#{x})).isSome = #{hit} := by rfl\n"
        lean << "example : (evaluatedSite0 (#{x})).2.map Prod.fst = some (#{result}) := by rfl\n"
      end
      assert_equal "proved",RailsFormal::GenAudit.verify(dir,"reach.lean",lean)["status"]
      wrong = lean.sub(/(let point := EvalBranch.entry .*?\)) \d+/,'\1 0')
      refute_equal lean,wrong
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"always_hit.lean",wrong)["status"]
    end
  end
end
