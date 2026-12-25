# frozen_string_literal: true

require "open3"
require "minitest/autorun"
require_relative "../lib/rails_formal/gen04"

class Gen04W1Test < Minitest::Test
  LEAN_TIMEOUT_SECONDS = 120
  Gen04 = RailsFormal::Gen04
  Gen03 = RailsFormal::Gen03

  def run_lean(source)
    Open3.popen3("lean", "--stdin") do |stdin, stdout, stderr, waiter|
      stdin.set_encoding(Encoding::UTF_8)
      stdin.write(source)
      stdin.close
      out_reader = Thread.new { stdout.read.force_encoding(Encoding::UTF_8) }
      err_reader = Thread.new { stderr.read.force_encoding(Encoding::UTF_8) }
      unless waiter.join(LEAN_TIMEOUT_SECONDS)
        Process.kill("KILL", waiter.pid)
        waiter.join
        return ["timeout after #{LEAN_TIMEOUT_SECONDS}s", false]
      end

      output = out_reader.value + err_reader.value
      [output, waiter.value.success?]
    end
  end

  def var(name = "x")
    { "op" => "var", "name" => name }
  end

  def const(value)
    { "op" => "const", "value" => value }
  end

  def unary(op, arg)
    { "op" => op, "args" => [arg] }
  end

  def binary(op, left, right)
    { "op" => op, "args" => [left, right] }
  end

  def expectation(id, target, input, expected, positive: true)
    { "id" => id, "target" => target, "input" => [input],
      "expected" => expected, "positive" => positive }
  end

  def group(target, input_type, output_type, expectations)
    { "id" => "g_#{target}", "target" => target,
      "input_type" => input_type, "output_type" => output_type,
      "expectations" => expectations }
  end

  def candidate(target, input_type, output_type, pre, body, evidence_ids)
    { "id" => target, "target" => target,
      "input_type" => input_type, "output_type" => output_type,
      "pre" => pre, "body" => body, "evidence_ids" => evidence_ids }
  end

  def lean_literal(value)
    case value
    when true then "true"
    when false then "false"
    when Integer then value.negative? ? "(#{value})" : value.to_s
    else raise ArgumentError, "unsupported #{value.inspect}"
    end
  end

  def test_compile_int_to_int_binds_gen03_digest_and_proves_in_lean
    target = "c_linear"
    g = group(target, "Int", "Int",
              [expectation("e1", target, 5, 11),
               expectation("e2", target, -11, -21),
               expectation("e3", target, -11, -20, positive: false)])
    pre = const(true)
    body = binary("add", binary("mul", const(2), var), const(1))
    raw = candidate(target, "Int", "Int", pre, body, %w[e1 e2 e3])
    validated = Gen03.validate(g, raw)

    result = Gen04.compile(g, validated)

    assert_equal %w[lean_source payload_sha256], result.keys.sort
    assert result.keys.all? { |key| key.is_a?(String) }
    assert_equal validated.fetch("payload_sha256"), result.fetch("payload_sha256")
    assert_match(/\A[0-9a-f]{64}\z/, result.fetch("payload_sha256"))
    source = result.fetch("lean_source")
    assert_includes source, "theorem candidate_semantics"
    assert_includes source, "def Pre (x : Int) : Prop :="
    assert_includes source, "def rule (x : Int) : Int := (((2 : Int) * x) + (1 : Int))"
    assert_includes source,
                    "def Candidate (f : Int → Int) : Prop := ∀ x, Pre x → f x = rule x"

    assert_equal 11, Gen04.evaluate(body, 5)
    assert_equal(-21, Gen04.evaluate(body, -11))

    check = source + <<~LEAN
      theorem check5 : rule 5 = 11 := by decide
      theorem checkPre5 : Pre 5 := by decide
      #print axioms check5
      #print axioms checkPre5
    LEAN
    output, ok = run_lean(check)
    assert ok, output
    refute_includes output, "sorryAx"
    assert_includes output, "does not depend on any axioms"
  end

  def test_compile_bool_input_and_precondition_retention
    target = "c_bool"
    g = group(target, "Bool", "Bool", [expectation("e1", target, true, true)])
    pre = unary("not", binary("eq", var, const(false)))
    body = binary("or", var, const(false))
    validated = Gen03.validate(g, candidate(target, "Bool", "Bool", pre, body, ["e1"]))
    result = Gen04.compile(g, validated)
    source = result.fetch("lean_source")
    assert_includes source, "def Pre (x : Bool) : Prop :="
    assert_includes source, "def rule (x : Bool) : Bool :="
    assert_includes source,
                    "def Candidate (f : Bool → Bool) : Prop := ∀ x, Pre x → f x = rule x"
    assert_equal true, Gen04.evaluate(pre, true)
    assert_equal false, Gen04.evaluate(pre, false)
    assert_equal true, Gen04.evaluate(body, true)
    assert_equal false, Gen04.evaluate(body, false)

    check = source + <<~LEAN
      theorem checkTrue : rule true = true := by decide
      theorem checkFalse : rule false = false := by decide
      theorem checkPreTrue : Pre true := by decide
      theorem checkPreFalse : ¬ Pre false := by decide
    LEAN
    output, ok = run_lean(check)
    assert ok, output

    target2 = "c_pre"
    g2 = group(target2, "Int", "Bool", [expectation("e1", target2, 0, true)])
    pre2 = unary("not", binary("lt", var, const(0)))
    v2 = Gen03.validate(g2, candidate(target2, "Int", "Bool", pre2, const(true), ["e1"]))
    r2 = Gen04.compile(g2, v2)
    source2 = r2.fetch("lean_source")
    assert_includes source2,
                    "def Candidate (f : Int → Bool) : Prop := ∀ x, Pre x → f x = rule x"
    vt = Gen03.validate(g2, candidate(target2, "Int", "Bool", const(true), const(true), ["e1"]))
    refute_equal source2, Gen04.compile(g2, vt).fetch("lean_source")
    assert_equal true, Gen04.evaluate(pre2, 0)
    assert_equal false, Gen04.evaluate(pre2, -1)

    check2 = source2 + <<~LEAN
      theorem preZero : Pre 0 := by decide
      theorem preNeg : ¬ Pre (-1) := by decide
      theorem bodyNeg : rule (-1) = true := by decide
    LEAN
    output2, ok2 = run_lean(check2)
    assert ok2, output2
  end

  def test_operator_semantics_match_independent_ruby_values_and_lean
    cases = [
      ["add", binary("add", var, const(-7)), 5, -2],
      ["sub", binary("sub", var, const(7)), 5, -2],
      ["mul", binary("mul", var, const(-10)), 11, -110],
      ["div_floor", binary("div", var, const(10)), -11, -2],
      ["div_negative_divisor", binary("div", var, const(-10)), 11, -2],
      ["eq", binary("eq", var, const(5)), 5, true],
      ["lt", binary("lt", var, const(0)), -1, true],
      ["le", binary("le", var, const(0)), 0, true],
      ["and", binary("and", binary("lt", var, const(0)), binary("le", var, const(0))), -1, true],
      ["or", binary("or", binary("eq", var, const(1)), binary("lt", var, const(0))), 0, false],
      ["not", unary("not", binary("lt", var, const(0))), -1, false]
    ]
    parts = []
    cases.each_with_index do |(name, body, input, expected), index|
      target = "c_#{name}"
      output_type = expected == true || expected == false ? "Bool" : "Int"
      g = group(target, "Int", output_type, [expectation("e1", target, input, expected)])
      raw = candidate(target, "Int", output_type, const(true), body, ["e1"])
      validated = Gen03.validate(g, raw)
      result = Gen04.compile(g, validated)
      source = result.fetch("lean_source")
      assert_equal expected, Gen04.evaluate(body, input), name
      if name.start_with?("div")
        assert_includes source, "Int.fdiv", name
        refute_includes source, " / ", name
      end
      parts << "namespace Op#{index}"
      parts << source
      parts << "theorem check : rule (#{input}) = #{lean_literal(expected)} := by decide"
      parts << "end Op#{index}"
    end

    output, ok = run_lean(parts.join("\n") + "\n")
    assert ok, output
  end

  def test_general_lean_operator_laws_and_runtime_differences
    laws = File.read(File.expand_path("../Rails/Gen04.lean", __dir__), encoding: "UTF-8")
    assert_includes laws, "theorem fdiv_fmod_roundtrip"
    assert_includes laws, "theorem tdiv_negative_divisor_differs"
    assert_includes laws, "theorem toNat_negative_clamps"
    check = laws + "\n#print axioms Rails.Gen04.fdiv_fmod_roundtrip\n"
    output, ok = run_lean(check)
    assert ok, output
    refute_includes output, "sorryAx"
  end

  def test_negative_boundaries_and_revalidation_failures
    target = "c_div"
    g = group(target, "Int", "Int", [expectation("e1", target, 11, -2)])
    zero_div = candidate(target, "Int", "Int", const(true),
                        binary("div", var, const(0)), ["e1"])
    error = assert_raises(ArgumentError) { Gen04.compile(g, zero_div) }
    assert_includes error.message, "invalid_division_denominator"

    bad_type = candidate(target, "Int", "Bool", const(true), const(1), ["e1"])
    assert_raises(ArgumentError) { Gen04.compile(g, bad_type) }

    unknown = candidate(target, "Int", "Int", const(true),
                        binary("pow", var, const(2)), ["e1"])
    assert_raises(ArgumentError) { Gen04.compile(g, unknown) }

    valid_candidate = candidate(target, "Int", "Int", const(true),
                                binary("div", var, const(10)), ["e1"])
    validated = Gen03.validate(g, valid_candidate)
    mismatch = assert_raises(ArgumentError) do
      Gen04.compile(g, validated.merge("payload_sha256" => "0" * 64))
    end
    assert_match(/payload_sha256 mismatch/, mismatch.message)
    assert_raises(ArgumentError) do
      Gen04.compile(g, validated.merge("body" => binary("div", var, const(-10))))
    end

    assert_equal(-2, Gen04.evaluate(binary("div", var, const(-10)), 11))
    assert_equal(-9, Gen04.evaluate(binary("mod", var, const(-10)), 11))
    assert_raises(ZeroDivisionError) { Gen04.evaluate(binary("div", var, const(0)), 11) }
    assert_raises(ZeroDivisionError) { Gen04.evaluate(binary("mod", var, const(0)), 11) }
    assert_raises(ArgumentError) do
      Gen04.evaluate(unary("toNat", var), -1)
    end
    assert_raises(ArgumentError) do
      Gen04.evaluate(binary("and", const(true), const(1)), 0)
    end
    assert_raises(ArgumentError) { Gen04.evaluate(var("y"), 0) }
  end
end
