# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/gen01"
require_relative "../lib/rails_formal/gen_tuple"

class GenTupleTest < Minitest::Test
  GenTuple = RailsFormal::GenTuple
  KEYS = %w[status lean_source axioms witness reason].sort.freeze

  def var(name)
    { "op" => "var", "name" => name }
  end

  def const(value)
    { "op" => "const", "value" => value }
  end

  def binary(op, left, right)
    { "op" => op, "args" => [left, right] }
  end

  def row(id, input, expected, positive: true, target: "X.calc")
    {
      "id" => id, "target" => target, "input" => input,
      "expected" => expected, "positive" => positive
    }
  end

  def assert_closed(result)
    assert_kind_of Hash, result
    assert_equal KEYS, result.keys.sort
    assert result.keys.all? { |key| key.is_a?(String) }
    assert_includes %w[proved refuted unknown], result["status"]
    assert_kind_of String, result["lean_source"]
    assert_kind_of Array, result["axioms"]
  end

  def test_proves_multi_argument_gen01_rows_and_audits_axioms
    source = <<~RUBY
      RSpec.describe X do
        it { expect(X.calc(1, true)).to eq(3) }
        it { expect(X.calc(2, false)).to eq(5) }
        it { expect(X.calc(-1, true)).not_to eq(0) }
      end
    RUBY
    rows = RailsFormal::Gen01.extract(source: source, path: "calc_spec.rb").fetch("expectations")
    assert_equal [[1, true], [2, false], [-1, true]], rows.map { |r| r["input"] }
    candidate = {
      "pre" => const(true),
      "body" => binary("add", binary("mul", var("x0"), const(2)), const(1))
    }

    result = GenTuple.prove(rows, candidate)
    assert_closed(result)
    assert_equal "proved", result["status"], result["reason"]
    assert_nil result["reason"]
    assert_empty result["axioms"] - %w[propext Quot.sound Classical.choice]
    text = result["lean_source"]
    assert_includes text, "Int × Bool"
    assert_includes text, "def Candidate"
    assert_includes text, "def OriginalRSpec"
    assert_includes text, "theorem applicable"
    assert_includes text, "theorem applicability"
    assert_includes text, "theorem generalization_sound"
    assert_includes text, "theorem existence"
    assert_includes text, "theorem strict_separation"
    witness = result.fetch("witness")
    refute_includes rows.map { |r| r["input"] }, witness.fetch("input")
    assert_equal witness["input"].length, 2
    assert_equal witness["candidate_output"], witness["input"][0] * 2 + 1
    refute_equal witness["candidate_output"], witness["alternative_output"]
  end

  def test_three_argument_product_projection_and_audit
    rows = [
      row("e1", [1, true, 5], true),
      row("e2", [5, true, 1], false),
      row("e3", [2, false, 3], false)
    ]
    body = binary("and", binary("lt", var("x0"), var("x2")), var("x1"))
    result = GenTuple.prove(rows, { "pre" => const(true), "body" => body })
    assert_closed(result)
    assert_equal "proved", result["status"], result["reason"]
    assert_includes result["lean_source"], "Int × (Bool × Int)"
    assert_equal 3, result.fetch("witness").fetch("input").length
  end

  def test_bool_tuple_single_row_and_strict_fresh_witness
    rows = [row("e1", [true, true], true)]
    body = binary("eq", var("x0"), var("x1"))
    result = GenTuple.prove(rows, { "pre" => const(true), "body" => body })
    assert_closed(result)
    assert_equal "proved", result["status"], result["reason"]
    assert_includes result["lean_source"], "Bool × Bool"
    witness = result.fetch("witness")
    assert_equal [true, false], witness.fetch("input")
    assert_equal false, witness.fetch("candidate_output")
    assert_equal true, witness.fetch("alternative_output")
  end

  def test_rejects_invalid_rows_and_candidates_without_lean
    good_rows = [row("e1", [1, true], 3), row("e2", [2, false], 5)]
    good = { "pre" => const(true),
             "body" => binary("add", binary("mul", var("x0"), const(2)), const(1)) }

    bad_rows = [
      [], "rows", [good_rows.first.merge("input" => [1])],
      [row("e1", [1, true], 3), row("e2", [2, false], "5")],
      [row("e1", [1, true], 3), row("e2", [2, 0], 5)],
      [good_rows.first, row("e2", [2, false], 5, target: "Y.calc")],
      [good_rows.first, good_rows.first],
      [good_rows.first.merge("positive" => "yes")]
    ]
    bad_rows.each do |rows|
      result = GenTuple.prove(rows, good)
      assert_closed(result)
      assert_equal "refuted", result["status"]
      refute_empty result["reason"].to_s
    end

    bad_candidates = [
      nil, {}, good.merge("body" => var("x")), good.merge("body" => var("x2")),
      good.merge("body" => { "op" => "exec_ruby", "args" => [] }),
      good.merge("body" => const("__import__('os')")),
      good.merge("pre" => const(1)),
      good.merge("body" => const(true)),
      good.merge("body" => binary("div", var("x0"), const(0))),
      good.merge("body" => binary("add", var("x0"), const(1)).merge("extra" => 1)),
      good.merge(1 => "non-string key")
    ]
    bad_candidates.each do |candidate|
      result = GenTuple.prove(good_rows, candidate)
      assert_closed(result)
      assert_equal "refuted", result["status"]
      refute_empty result["reason"].to_s
    end
  end

  def test_concrete_mismatch_is_refuted_and_no_fresh_tuple_is_unknown
    rows = [row("e1", [1, true], 3)]
    hidden_pre = binary("and", binary("eq", var("x0"), const(1)),
                        binary("eq", var("x1"), const(true)))
    body = binary("add", binary("mul", var("x0"), const(2)), const(1))

    wrong = GenTuple.prove(rows, { "pre" => const(true), "body" => binary("mul", var("x0"), const(2)) })
    assert_closed(wrong)
    assert_equal "refuted", wrong["status"]
    assert_nil wrong["witness"]

    outside = GenTuple.prove(rows, { "pre" => const(false), "body" => body })
    assert_closed(outside)
    assert_equal "refuted", outside["status"]

    no_fresh = GenTuple.prove(rows, { "pre" => hidden_pre, "body" => body })
    assert_closed(no_fresh)
    assert_equal "unknown", no_fresh["status"]
    assert_nil no_fresh["witness"]
    refute_empty no_fresh["reason"].to_s
  end
end
