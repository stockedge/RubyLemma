# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/cruby_yarv_importer"

class CrubyYarvSemanticsTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  Y = RailsFormal::CrubyYarvImporter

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
