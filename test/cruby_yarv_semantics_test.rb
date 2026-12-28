# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/cruby_yarv_importer"

class CrubyYarvSemanticsTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  Y = RailsFormal::CrubyYarvImporter

  def test_short_circuit_results_and_call_counts
    lines = ["import Rails.CrubyYarvSemantics", "open Rails.CrubyYarvSemantics"]
    cases = (0..4).flat_map { |n| [0,1].repeated_permutation(n).to_a }
    # A reached nil raises, a skipped nil must have no observable effect.
    cases += cases.map { |xs| xs + [nil] }
    {any?: "anyTrue", all?: "allTrue", none?: "noneTrue", one?: "oneTrue"}.each do |mid,kind|
      cases.each do |xs|
        calls = 0
        expected = begin
          result = xs.public_send(mid) { |x| calls += 1; x < 1 }
          "some #{result}"
        rescue NoMethodError => e
          raise unless e.name == :< && e.receiver.nil?
          "none"
        end
        values = xs.map { |x| x.nil? ? ".nilVal" : ".int #{x}" }.join(",")
        lines << "example : ArrayTest.scan .#{kind} (ArrayCmp.apply .lt (.int 1)) [#{values}] = (#{expected}, #{calls}) := by decide"
      end
      result = Y.differential_verify(params:%w[x y z i],body:"[x,y,z,nil].#{mid} { |v| v < i }",
        inputs:[{"x"=>1,"y"=>2,"z"=>3,"i"=>3}],repo_root:ROOT)
      assert result["all_matched"],result.inspect
    end
    Dir.mktmpdir do |dir|
      path = File.join(dir,"Scan.lean")
      File.write(path,lines.join("\n"))
      out,status = Open3.capture2e("lake","env","lean",path,chdir:ROOT)
      assert status.success?,out
    end
  end

  def test_quantifier_arithmetic_rejects_malformed_stack
    send_insn = nil
    Y.import_expression(params:%w[x y],body:"[x,y].all? { |v| v-1 > y }") do |iseq,_|
      send_insn = iseq[13].grep(Array).find { |ins| ins.first == :send }
    end
    code = send_insn[2][13].grep(Array)
    assert_equal :opt_minus,code[2].first
    invalid = [code.drop(1), [code.first]+code,
               code.take(2)+[[:opt_minus,{mid: :+,flag:16,orig_argc:1}]]+code.drop(3)]
    invalid.each do |body|
      block = send_insn[2].dup
      block[13] = body
      assert_raises(Y::UnsupportedInstructionError) { Y.comparison_block([:send,send_insn[1],block],0,2) }
    end
  end

  def test_quantifier_arithmetic
    inputs = [-2**72,-2,0,1,3,2**72].product([-3,4]).map { |x,y| {"x"=>x,"y"=>y} }
    ["[x,y].all? { |v| (v+1)*2 > y-3 }","[x,1].one? { |n| y-(n*x) <= (x-y)*2 }"].each do |body|
      result = Y.differential_verify(params:%w[x y],body:body,inputs:inputs,repo_root:ROOT)
      assert result["all_matched"],result.inspect
    end
    ["v / y", "v % y", "v ** 2", "v + side_effect()"].each do |expr|
      assert_raises(Y::UnsupportedInstructionError) do
        Y.import_expression(params:%w[x y],body:"[x,y].all? { |v| #{expr} > 0 }")
      end
    end
    assert_raises(ArgumentError) { Y.lean_operand({"op"=>"minus","lhs"=>{"val"=>1},"rhs"=>{"idx"=>-1}}) }
  end

  def test_quantifier_literal_bounds
    [-7,0,1,2**72].each do |n|
      inputs = [n-1,n,n+1].map { |x| {"x"=>x,"y"=>n} }
      body = "[x,y].one? { |v| v >= #{n} }"
      result = Y.differential_verify(params:%w[x y],body:body,inputs:inputs,repo_root:ROOT)
      assert result["all_matched"],result.inspect
    end
    op = {"op"=>"arrayCompare","kind"=>"anyTrue","cmp"=>"gt"}
    [{"val"=>nil},{"val"=>false},{"val"=>1,"idx"=>0},{"val"=>0.0},{}].each do |bad|
      assert_raises(ArgumentError) { Y.lean_instr(op.merge(bad)) }
      assert_raises(ArgumentError) { Y.lean_instr(op.merge("lhs"=>{"element"=>true},"rhs"=>bad)) }
    end
  end

  def test_quantifier_comparison_blocks
    inputs = [[-1,1,0],[0,0,0],[4,2,1],[2**72,-3,2**72]].map { |x,y,i| {"x"=>x,"y"=>y,"i"=>i} }
    %w[< <= > >= ==].zip(%w[any? all? one? none? any?]).each do |op,kind|
      body = "[x,y].#{kind} { |v| v #{op} i }"
      result = Y.differential_verify(params:%w[x y i],body:body,inputs:inputs,repo_root:ROOT)
      assert result["all_matched"],result.inspect
    end
    %w[x.all? [x,y].map].each do |receiver|
      assert_raises(Y::UnsupportedInstructionError) do
        Y.import_expression(params:%w[x y i],body:"#{receiver} { |v| v < i }")
      end
    end
  end

  def test_array_quantifiers
    inputs = [[nil,false],[true,false],[0,nil],[[],0],[true,true],[false,[]]].map { |x,y| {"x"=>x,"y"=>y} }
    %w[all? any? none? one?].each do |kind|
      result = Y.differential_verify(params:%w[x y],body:"[x,y].#{kind}",inputs:inputs,repo_root:ROOT)
      assert result["all_matched"],result.inspect
    end
  end

  def test_membership_agrees_with_cruby_before_and_after_specialization
    assert_raises(Y::UnsupportedInstructionError) { Y.import_expression(params:%w[x i],body:"x.include?(i)") }
    assert_raises(Y::UnsupportedInstructionError) { Y.import_expression(params:%w[x],body:"[x,2].max") }
    inputs = [-7,0,2,2**70].map { |i| {"x"=>2,"y"=>-7,"i"=>i} }
    ["[x,y].include?(i)","[2,-7].include?(i)","[x,i].include?(-7)"].each do |body|
      result = Y.differential_verify(params:%w[x y i],body:body,inputs:inputs,
                                     static_binding:{"x"=>2},repo_root:ROOT)
      assert result["all_matched"],result.inspect
    end
  end

  def test_empty_predicate_matches_arrays_strings_and_specialization
    inputs = [[],[0],[[]],"","abc"].map { |v| {"x"=>v} }
    result = Y.differential_verify(params:%w[x],body:"x.empty?",inputs:inputs,repo_root:ROOT)
    assert result["all_matched"],result.inspect
    assert_equal [true,false,false,true,false],result["comparisons"].map { |row| row.dig("cruby","val","value") }
  end

  def test_imports_real_cruby_yarv_arithmetic_and_branches_with_partial_evaluation
    skip "lake not installed" unless system("lake --version", out: File::NULL, err: File::NULL)

    res = Y.differential_verify(
      params: %w[limit amount],
      body: "if amount <= limit then amount + 100 else limit * 2 end",
      inputs: [
        { "limit" => 500, "amount" => 200 },
        { "limit" => 500, "amount" => 500 },
        { "limit" => 500, "amount" => 800 }
      ],
      static_binding: { "limit" => 500 },
      repo_root: ROOT
    )

    assert_equal true, res["all_matched"], res.inspect
    assert_equal 300, res["comparisons"][0].dig("cruby", "val", "value")
    assert_equal 600, res["comparisons"][1].dig("cruby", "val", "value")
    assert_equal 1000, res["comparisons"][2].dig("cruby", "val", "value")
    refute_empty res.dig("runtime", "ruby_revision")
  end

  def test_imports_real_cruby_yarv_division_zero_division_error_strings_and_arrays
    skip "lake not installed" unless system("lake --version", out: File::NULL, err: File::NULL)

    # 1. Integer floor division + ZeroDivisionError exception parity
    div_res = Y.differential_verify(
      params: %w[a b],
      body: "a / b",
      inputs: [
        { "a" => 7, "b" => 2 },
        { "a" => -7, "b" => 2 }
      ],
      static_binding: { "b" => 2 },
      repo_root: ROOT
    )
    assert_equal true, div_res["all_matched"], div_res.inspect
    assert_equal 3, div_res["comparisons"][0].dig("cruby", "val", "value")
    assert_equal(-4, div_res["comparisons"][1].dig("cruby", "val", "value"))

    zdiv_res = Y.differential_verify(
      params: %w[a b],
      body: "a / b",
      inputs: [{ "a" => 7, "b" => 0 }],
      static_binding: { "a" => 7 },
      repo_root: ROOT
    )
    assert_equal true, zdiv_res["all_matched"], zdiv_res.inspect
    assert_equal "ZeroDivisionError", zdiv_res["comparisons"][0].dig("cruby", "exc")

    # 2. String concat & length + Array construction & indexing (including out-of-bounds nil)
    str_res = Y.differential_verify(
      params: %w[prefix name],
      body: "(prefix + name).length",
      inputs: [{ "prefix" => "role:", "name" => "admin" }],
      static_binding: { "prefix" => "role:" },
      repo_root: ROOT
    )
    assert_equal true, str_res["all_matched"], str_res.inspect
    assert_equal 10, str_res["comparisons"][0].dig("cruby", "val", "value")

    arr_res = Y.differential_verify(
      params: %w[x y idx],
      body: "[x, y][idx]",
      inputs: [
        { "x" => 10, "y" => 20, "idx" => 1 },
        { "x" => 10, "y" => 20, "idx" => -1 },
        { "x" => 10, "y" => 20, "idx" => 5 }
      ],
      static_binding: { "x" => 10 },
      repo_root: ROOT
    )
    assert_equal true, arr_res["all_matched"], arr_res.inspect
    assert_equal 20, arr_res["comparisons"][0].dig("cruby", "val", "value")
    assert_equal 20, arr_res["comparisons"][1].dig("cruby", "val", "value")
    assert_nil arr_res["comparisons"][2].dig("cruby", "val", "value")
  end

  def test_fails_closed_on_unsupported_dynamic_cruby_yarv_instructions
    err = assert_raises(Y::UnsupportedInstructionError) do
      Y.import_expression(params: %w[x], body: "x.send(:to_s)")
    end
    refute_empty err.instruction
  end

  def test_pure_bool_not_and_cond_printed_forms_match_cruby_eval_and_iseq
    {
      "(!true)" => false,
      "(!(1 < 2))" => false,
      "(!(2 < 1))" => true
    }.each do |expression, expected|
      evaluated = eval(expression)
      iseq = RubyVM::InstructionSequence.compile(expression)
      refute_empty iseq.to_a, expression
      refute_empty iseq.disasm, expression
      compiled = iseq.eval
      assert_equal expected, evaluated, expression
      assert_equal evaluated, compiled, expression
    end

    cond = "(if (x < 5) then (x + 1) else (x * 2) end)"
    [-2, 3, 4, 5, 7].each do |x|
      source = "x = #{x}; #{cond}"
      expected = x < 5 ? x + 1 : x * 2
      evaluated = eval(source)
      iseq = RubyVM::InstructionSequence.compile(source)
      refute_empty iseq.to_a, source
      refute_empty iseq.disasm, source
      compiled = iseq.eval
      assert_equal expected, evaluated, source
      assert_equal evaluated, compiled, source
    end
  end
end
