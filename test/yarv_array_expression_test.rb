require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/yarv_source_bridge"

class YarvSourceBridgeDynamicArrayTest < Minitest::Test
  B = RailsFormal::YarvSourceBridge

  def test_raw_comparison_matches_cruby
    importer = RailsFormal::CrubyYarvImporter
    arrays = RailsFormal::YarvArrayExpression
    proof = RailsFormal::GenAudit.base("CrubyYarvSemantics") + "\n" + arrays.support
    proof << "\nopen Rails.CrubyYarvSemantics\n"
    rows = [-2**72,-1,0,1,2**72].product([-2,0,3],[-1,1])
    operands = [["y-(v*v-z)","(z-y)*2"],["(z-y)*2","y-(v*v-z)"],
                ["y-(v*v-z)+v","(z-y)*2+v"]]
    %w[< <= > >= == !=].product(operands).each_with_index do |(op,(lhs,rhs)),k|
      body = "[x].any? { |v| #{lhs} #{op} #{rhs} }"
      raw = nil
      imported = importer.import_expression(params:%w[x y z],body:body) do |block,_|
        raw = arrays.raw_block(block,%i[x y z])
      end
      decoded = importer.lean_instr(imported.fetch("instructions").fetch(-2))
      proof << "def raw#{k} : List ArrayInsn := [#{raw.join(',')}]\n"
      proof << "def instr#{k} : YarvInstr := #{decoded}\n"
      fn = eval("proc { |x,y,z| #{body} }")
      results = rows.map do |x,y,z|
        result = fn.call(x,y,z)
        env = "(fun i => match i with | 0 => (#{x}) | 1 => (#{y}) | _ => (#{z}))"
        proof << "example : runRawTest 0 3 raw#{k} #{env} (#{x}) = some (.bool #{result}) := by rfl\n"
        proof << "example : (match instr#{k} with | .arrayCompare _ c l r => c.test l r (fun i => .int (#{env} i)) (.int (#{x})) | _ => none) = some (.bool #{result}) := by rfl\n"
        result
      end
      assert_equal [true,false],results.uniq.sort_by { |v| v ? 0 : 1 },op
    end
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.verify(dir,"raw_compare.lean",proof)
      assert_equal "proved",result["status"],result.inspect
    end
  end

  def test_neq_metadata
    importer = RailsFormal::CrubyYarvImporter
    importer.import_expression(params:%w[x y],body:"[x,y].any? { _1 != y }") do |iseq,_|
      send = iseq[13].grep(Array).find { |ins| ins.first == :send }
      code = send.last[13].grep(Array)
      op,eq,neq = code[-2]
      assert_equal :opt_neq,op
      [[eq],[neq],[neq,eq],[eq,eq],[eq,neq,nil],[eq.merge(flag:0),neq],
       [eq,neq.merge(orig_argc:0)],[eq,neq.merge(extra:1)]].each do |args|
        block = send.last.dup
        block[13] = code[0...-2]+[[op,*args],[:leave]]
        assert_raises(importer::UnsupportedInstructionError) do
          importer.comparison_block([:send,send[1],block],0,2)
        end
      end
    end
  end

  def test_implicit_quantifier_parameters
    assert_analysis_status "proved","[x,y].one? { i < _1*2 }"
    assert_analysis_status "proved","[x,y].all? { it-i < y-it }"
    ["_2 > x","it = x; it > y","|v; a| v > x","|v| it > x"].each do |body|
      assert_analysis_status "unknown","[x,y].any? { #{body} }"
    end
  end

  def test_implicit_quantifier_headers
    importer = RailsFormal::CrubyYarvImporter
    ["it","_1","|v| v"].each do |parameter|
      importer.import_expression(params:%w[x y],body:"[x,y].any? { #{parameter} > x }") do |iseq,_|
        send = iseq[13].grep(Array).find { |ins| ins.first == :send }
        original = send.last
        [[10,[:v,:w]],[10,parameter == "it" ? [:it] : [2]],
         [11,original[11].merge(rest_start:0)],[4,original[4].merge(arg_size:0)]].each do |index,value|
          block = original.dup
          block[index] = value
          assert_raises(importer::UnsupportedInstructionError) do
            importer.comparison_block([:send,send[1],block],0,2)
          end
        end
      end
    end
  end

  def test_quantifier_both_operands
    assert_analysis_status "proved","[x,y].one? { |v| v-i < y-(v*2) }"
    ["v.abs","side_effect(v)","(log(v); v)","v / x","v-i"].each do |rhs|
      assert_analysis_status "unknown","[x,y].one? { |v| v-i < #{rhs} }"
    end
  end

  def test_quantifier_arithmetic_operands
    assert_analysis_status "proved","[x,y].one? { |v| i - (v*x) <= (x-y)*2 }"
    ["v / y","v + (log(x); 1)","v + nil","v + y.abs"].each do |lhs|
      assert_analysis_status "unknown","[x,y].any? { |v| #{lhs} > i-1 }"
    end
  end

  def test_quantifier_literal_operands
    assert_analysis_status "proved","[x,y].all? { |v| v >= -9 }"
    assert_analysis_status "proved","[x,y].none? { |v| v == #{2**72} }"
    ["1.5","nil","false","side_effect()","(log(x); 1)"].each do |bound|
      assert_analysis_status "unknown","[x,y].any? { |v| v < #{bound} }"
    end
  end

  def test_quantifier_comparison_source
    assert_analysis_status "proved","[x,y].any? { |value| value >= i }"
    assert_analysis_status "proved","[1,2].none? { |n| n == x }"
    ["[x,nil].any? { |v| v < i }","[x].all? { |v| v < v }",
     "[x].any? { |v| log(v); v < y }","[x].one? { |v,w| v < i }"].each do |body|
      assert_analysis_status "unknown",body
    end
  end

  def test_quantifier_binding
    Dir.mktmpdir do |dir|
      result = B.analyze(params:%w[x y],body:"[x<y,x==y].any?",dir:dir)
      assert_equal "proved",result["status"],result.inspect
      proof = File.read(File.join(dir,result.dig("certificate","file")),encoding:"UTF-8")
      forged = proof.sub(/^def rawBlock : List ArrayInsn := .*$/) { |line| line.sub('"any?"','"all?"') }
      refute_equal proof,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad.lean",forged)["status"]
    end
    %w[all? none? one?].each { |kind| assert_analysis_status "proved","[x,y].#{kind}" }
    assert_analysis_status "proved","[].all?"
    ["[x].any?(y)","[x].one? { false }","[x]&.none?","x.all?"].each { |body| assert_analysis_status "unknown",body }
  end

  def test_array_membership_binds_fused_operands_and_method
    {"[x,y].include?(i)"=>['.newSend 3 6','.newSend 2 6'],
     "[1,2].include?(i)"=>['"include?" 1','"include?" 0'],
     "[[x],y].include?([i])"=>['"include?" 16 1','"include?" 16 0']}.each do |body,(from,to)|
      Dir.mktmpdir do |dir|
        result = B.analyze(params:%w[x y i],body:body,dir:dir)
        assert_equal "proved",result["status"],result.inspect
        proof = File.read(File.join(dir,result.dig("certificate","file")),encoding:"UTF-8")
        forged = proof.sub(/^def rawBlock : List ArrayInsn := .*$/) { |line| line.sub(from,to) }
        refute_equal proof,forged,body
        assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"bad_send.lean",forged)["status"],body
      end
    end
    assert_analysis_status "proved","[].include?(i)"
    assert_analysis_status "proved","[x,y].include?(1)"
    ["[x].include?(i,y)","[x].include?(*i)","[x].include?(i) { y }","[x].include?(side_effect(i))"].each do |body|
      assert_analysis_status "unknown",body
    end
  end

  def test_membership_rejects_changed_selectors
    {"[x,y].include?(i)"=>[:opt_newarray_send,2,1],
     "[1,2].include?(i)"=>[:opt_duparray_send,2,:other]}.each do |body,(op,slot,bad)|
      importer = RailsFormal::CrubyYarvImporter
      importer.import_expression(params:%w[x y i],body:body) do |block,_|
        forged = Marshal.load(Marshal.dump(block))
        forged[13].grep(Array).find { |cmd| cmd.first == op }[slot] = bad
        assert_raises(ArgumentError) { RailsFormal::YarvArrayExpression.raw_block(forged,%i[x y i]) }
        assert_raises(importer::UnsupportedInstructionError) { importer.import_block(forged,%w[x y i],body) }
      end
    end
  end

  def test_empty_predicate_decodes_real_call_and_rejects_metadata_substitution
    assert_analysis_status "proved","[].empty?"
    Dir.mktmpdir do |dir|
      result = B.analyze(params:%w[x y i],body:"[x,[y,i]].empty?",dir:dir)
      assert_equal "proved",result["status"],result.inspect
      proof = File.read(File.join(dir,result.dig("certificate","file")),encoding:"UTF-8")
      forged = proof.sub('.call "opt_empty_p" "empty?" 16 0','.call "opt_empty_p" "size" 16 0')
      refute_equal proof,forged
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_mid.lean",forged)["status"]
    end
    assert_analysis_status "unknown","[x].empty?(y)"
  end

  def test_nested_scalar_leaf_arrays_are_proved
    assert_analysis_status "proved", "[x, [y, [i + 1, true]]].size"
  end

  def test_nested_operand_order_and_counts_are_bound
    Dir.mktmpdir do |dir|
      result = B.analyze(params:%w[x y i],body:"[[1, -2], [x, nil], []][i]",dir:dir)
      assert_equal "proved",result["status"],result.inspect
      assert_equal "nested_array_expression",result["scope"]
      proof = File.read(File.join(dir,result.dig("certificate","file")),encoding:"UTF-8")
      [[".build 2,", ".build 1,"],
       [".duplicate [(.int (1)),(.int (-2))]", ".duplicate [(.int (-2)),(.int (1))]"]].each_with_index do |(from,to),i|
        altered = proof.sub(from,to)
        refute_equal proof,altered
        cert = RailsFormal::GenAudit.verify(dir,"bad_nested#{i}.lean",altered)
        assert_equal "unknown",cert["status"]
        assert_includes cert["diagnostic"],"rfl"
      end
    end
  end

  def test_nested_compiler_returns_cruby_values
    code = RailsFormal::GenAudit.base("CrubyYarvSemantics") + "\n" + RailsFormal::YarvArrayExpression.support
    code << "\nopen Rails.CrubyYarvSemantics\n"
    code << <<~LEAN
      def tree : List ArrayItem := [.nested [], .nested [.expr (.litInt 3), .nilItem],
        .nested [.expr (.var 0), .expr (.litBool false)]]
    LEAN
    fn = compile_proc("[[],[3,nil],[x,false]]")
    [-2**80,-1,0,1,2**80].each do |x|
      actual = fn.call(x,0,0)
      assert_equal [[],[3,nil],[x,false]],actual
      code << <<~LEAN
        example : let ops := compileArrayItems tree ++ [.leave]
          evalYarv ops.length ops (fun _ => .int (#{x})) =
            .returned (.arr [.arr [], .arr [.int 3, .nilVal], .arr [.int (#{actual.last.first}), .bool false]]) := by
          exact compileArrayItems_returns tree _ rfl
      LEAN
    end
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.verify(dir,"tree.lean",code)
      assert_equal "proved",result["status"],result["diagnostic"]
    end
  end

  def test_nested_array_index_negative_and_nil_match_cruby
    fn = compile_proc("[[1, -2], [x, nil], []][i]")
    x = 7
    {
      -4 => nil,
      -3 => [1, -2],
      -2 => [x, nil],
      -1 => [],
      0 => [1, -2],
      1 => [x, nil],
      2 => [],
      3 => nil
    }.each do |index, expected|
      actual = fn.call(x, 9, index)
      expected.nil? ? assert_nil(actual) : assert_equal(expected, actual)
    end
  end

  def test_nested_array_size_matches_cruby
    fn = compile_proc("[x, [y, [i + 1, true]]].size")
    [[1, 2, 3], [-4, 0, -5]].each do |args|
      assert_equal 2, fn.call(*args)
    end
  end

  def test_rejects_nested_splats_and_side_effects
    [
      "[[*x], nil][i]",
      "[x, [*y, 1]].size",
      "[x, [y, *i]].size",
      "[x, [y, (i += 1)]].size",
      "[x, [y, i.to_s]].size"
    ].each { |body| assert_analysis_status "unknown",body }
  end

  def test_mixed_literal_empty_and_boolean_arrays_are_proved
    [
      "[1, -2, true, false][i]",
      "[].size",
      "[nil, false, 1][i]",
      "[x, nil, i][i]",
      "[x, x > 0, false].length"
    ].each do |body|
      assert_analysis_status "proved", body
    end
  end

  def test_literal_mixed_array_index_negative_and_out_of_bounds
    fn = compile_proc("[1, -2, true, false][i]")
    {
      -5 => nil,
      -4 => 1,
      -3 => -2,
      -2 => true,
      -1 => false,
      0 => 1,
      1 => -2,
      2 => true,
      3 => false,
      4 => nil
    }.each do |index, expected|
      actual = fn.call(0, 0, index)
      expected.nil? ? assert_nil(actual) : assert_equal(expected, actual)
    end

    bound = 1 << ([0].pack("l!").bytesize * 8 - 1)
    assert_nil fn.call(0, 0, bound - 1)
    assert_nil fn.call(0, 0, -bound)
    assert_raises(RangeError) { fn.call(0, 0, bound) }
    assert_raises(RangeError) { fn.call(0, 0, -bound - 1) }
  end

  def test_rejects_malformed_duparray_operand_in_raw_block
    importer = RailsFormal::CrubyYarvImporter
    calls = RailsFormal::YarvArrayExpression
    importer.import_expression(params:%w[x y i],body:"[1, -2, true, false][i]") do |block,_|
      bad = Marshal.load(Marshal.dump(block))
      duparray = bad[13].find { |ins| Array === ins && ins.first == :duparray }
      refute_nil duparray
      [:invalid,[],[Object.new],[1.0],["x"],[[1]]].each do |operand|
        duparray[1] = operand
        assert_raises(ArgumentError) { calls.raw_block(bad,%i[x y i]) }
      end
    end
  end

  def test_rejects_altered_array_call_metadata
    importer = RailsFormal::CrubyYarvImporter
    {"[x,y].length"=>:opt_length,"[x,y].size"=>:opt_size,"[x,y][i]"=>:opt_aref}.each do |body,op|
      importer.import_expression(params:%w[x y i],body:body) do |block,_|
        calls = RailsFormal::YarvArrayExpression
        calls.raw_block(block,%i[x y i])
        [:mid,:flag,:orig_argc].each do |key|
          copy = Marshal.load(Marshal.dump(block))
          copy[13].find { |ins| Array === ins && ins.first == op }[1][key] = :invalid
          assert_raises(ArgumentError) { calls.raw_block(copy,%i[x y i]) }
        end
      end
    end
  end

  def compile_proc(body)
    RubyVM::InstructionSequence.compile(
      "proc { |x, y, i| #{body} }",
      peephole_optimization: false
    ).eval
  end

  def assert_analysis_status(expected, body)
    Dir.mktmpdir do |dir|
      result = B.analyze(params: %w[x y i], body: body, dir: dir)
      assert_equal expected, result["status"], "#{body.inspect}: #{result.inspect}"
    end
  end

  def test_dynamic_integer_array_length_and_size_are_proved
    [
      "[x].length",
      "[x, y + 1].length",
      "[x, y + 1, x * y].length",
      "[x, y + 1, x * y, i].length",
      "[x].size",
      "[x, y + 1].size",
      "[x, y + 1, x * y].size",
      "[x, y + 1, x * y, i].size"
    ].each do |body|
      assert_analysis_status "proved", body
    end

    assert_equal 3, compile_proc("[x, y + 1, x * y].length").call(1, 2, 3)
    assert_equal 3, compile_proc("[x, y + 1, x * y].size").call(1, 2, 3)
  end

  def test_computed_index_native_boundaries
    body = "[x, y][i + 1]"
    fn = compile_proc(body)
    limit = 1 << ([0].pack("l!").bytesize * 8 - 1)
    Dir.mktmpdir do |dir|
      result = B.analyze(params:%w[x y i],body:body,dir:dir)
      assert_equal "proved",result["status"],result.inspect[0,400]
      proof = File.read(File.join(dir,result.dig("certificate","file")),encoding:"UTF-8")
      proof << "\nopen Rails.CrubyYarvSemantics\n"
      [-limit-1,-limit,-3,-2,-1,0,1,2,limit-1,limit,2**90].each do |index|
        expected = begin
          value = fn.call(7,11,index-1)
          value.nil? ? ".returned .nilVal" : ".returned (.int (#{value}))"
        rescue RangeError
          '.raised "RangeError"'
        end
        proof << "example : nativeArrayRun (fun n => .int (match n with | 0 => 7 | 1 => 11 | _ => (#{index-1}))) = #{expected} := by rfl\n"
      end
      check = RailsFormal::GenAudit.verify(dir,"computed.lean",proof)
      assert_equal "proved",check["status"],check["diagnostic"]
      altered = proof.sub("runNativeIndex #{limit} emitted","runNativeIndex #{limit+1} emitted")
      refute_equal proof,altered
      assert_equal "unknown",RailsFormal::GenAudit.verify(dir,"wrong_limit.lean",altered)["status"]
    end
  end

  def test_dynamic_index_is_proved_and_matches_cruby
    body = "[x, y + 1, x * y][i]"
    fn = compile_proc(body)

    {
      -100 => nil,
      -4 => nil,
      -3 => 6,
      -1 => 42,
      0 => 6,
      1 => 8,
      2 => 42,
      3 => nil,
      100 => nil
    }.each do |index, expected|
      actual = fn.call(6,7,index)
      expected.nil? ? assert_nil(actual) : assert_equal(expected,actual)
    end

    bound = 1 << ([0].pack("l!").bytesize * 8 - 1)
    assert_nil fn.call(6,7,bound-1)
    assert_nil fn.call(6,7,-bound)
    assert_raises(RangeError) { fn.call(6,7,bound) }
    assert_raises(RangeError) { fn.call(6,7,-bound-1) }
    assert_analysis_status "proved", body
  end

  def test_dynamic_index_on_other_nonempty_integer_arrays_is_proved
    [
      "[x][i]",
      "[x, y + 1][i]",
      "[x, y + 1, x * y][i]",
      "[x, y + 1, x * y, i][i]"
    ].each do |body|
      assert_analysis_status "proved", body
    end
  end

  def test_splats_are_unknown
    [
      "[x, *[y, i]].length",
      "[*[x, y, i]].size",
      "[x, y, *[i]].length"
    ].each do |body|
      assert_analysis_status "unknown", body
    end
  end

  def test_noninteger_arrays_are_unknown
    [
      "[x, 1.5, y].length",
      "[x, y + 0.5, i].size",
      "[x, 1.5].size"
    ].each do |body|
      assert_analysis_status "unknown", body
    end
  end

  def test_unsupported_methods_are_unknown
    [
      "[x, y + 1, x * y].reverse.length",
      "[x, y + 1, x * y].compact.size",
      "[x, y + 1, x * y].fetch(i, 0)"
    ].each do |body|
      assert_analysis_status "unknown", body
    end
  end

  def test_blocks_are_unknown
    [
      "[x, y + 1, x * y].each { |v| v }.length",
      "[x, y + 1, x * y].map { |v| v + 1 }.size",
      "[x, y + 1, x * y].select { |v| v > 0 }.length"
    ].each do |body|
      assert_analysis_status "unknown", body
    end
  end
end
