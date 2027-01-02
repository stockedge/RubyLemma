# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/ml50/adapter_sdk"

# #95.C3. Check the concrete error class before abstracting to ML50 ErrKind.
class ML50MixedOperandsTest < Minitest::Test
  VALUES = [nil, false, true, -1, 0, 1].freeze
  OPS = %w[add sub mul div mod eq lt le and or].freeze
  CASES = OPS.product(VALUES, VALUES).freeze

  RUBY_PROBE = <<~'RB'
    require "json"
    abort unless RUBY_VERSION.start_with?("4.")
    ops = { "add" => :+, "sub" => :-, "mul" => :*, "div" => :/, "mod" => :%,
            "eq" => :==, "lt" => :<, "le" => :<= }
    rows = JSON.parse(STDIN.read).map do |op, a, b|
      value = case op
              when "and" then a && b
              when "or" then a || b
              else a.public_send(ops.fetch(op), b)
              end
      ["ok", value]
    rescue NoMethodError, TypeError, ArgumentError, ZeroDivisionError => e
      ["err", e.class.name]
    end
    puts JSON.generate(rows)
  RB

  PYTHON_PROBE = <<~'PY'
    import json, operator, sys
    if sys.version_info[:2] != (3, 12): raise RuntimeError("expected Python 3.12")
    ops = dict(add=operator.add, sub=operator.sub, mul=operator.mul,
               div=operator.floordiv, mod=operator.mod, eq=operator.eq,
               lt=operator.lt, le=operator.le, **{"and": lambda a,b: a and b,
                                                "or": lambda a,b: a or b})
    rows = []
    for op, a, b in json.load(sys.stdin):
        try: rows.append(["ok", ops[op](a,b)])
        except (TypeError, ZeroDivisionError) as e: rows.append(["err", type(e).__name__])
    print(json.dumps(rows))
  PY

  def expected_exception(language, op, a, b)
    return if %w[eq and or].include?(op)
    if language == "ruby"
      return "NoMethodError" unless a.is_a?(Integer)
      return %w[lt le].include?(op) ? "ArgumentError" : "TypeError" unless b.is_a?(Integer)
    elsif a.nil? || b.nil?
      return "TypeError"
    end
    return "ZeroDivisionError" if %w[div mod].include?(op) && (b == 0 || b == false)
  end

  def literal(value)
    case value
    when nil then ".none"
    when true, false then "(.bool #{value})"
    when Integer then "(.int (#{value}))"
    else flunk "unexpected value #{value.inspect}"
    end
  end

  def compare(language, profile, command)
    out, err, status = Open3.capture3(*command, stdin_data: JSON.generate(CASES))
    assert status.success?, err
    rows = JSON.parse(out)
    assert_equal 360, rows.length
    Dir.mktmpdir do |dir|
      path = File.join(dir, "Mixed.lean")
      File.open(path, "w") do |io|
        io.puts "import ML50.Proofs", "open ML50"
        CASES.zip(rows).each do |(op, a, b), row|
          label = "#{language}: #{a.inspect} #{op} #{b.inspect}"
          exception = expected_exception(language, op, a, b)
          if exception
            assert_equal ["err", exception], row, label
            zero = exception == "ZeroDivisionError"
            expected = { "status" => "err", "kind" => zero ? "div_by_zero" : "type_error" }
            outcome = zero ? ".err .divByZero" : ".err .typeError"
          else
            assert_equal ["ok", row.fetch(1)], row, label
            expected = { "status" => "ok", "value" => row.last }
            outcome = ".ok #{literal(row.last)}"
          end
          node = { "kind" => "bin", "op" => op, "lhs" => { "kind" => "lit", "value" => a },
                   "rhs" => { "kind" => "lit", "value" => b } }
          actual = ML50::AdapterSDK.eval_ir(node, {}, profile_id: profile)
          assert expected.eql?(actual), "#{label}: expected #{expected.inspect}, got #{actual.inspect}"
          expr = ".bin .#{op} (.lit #{literal(a)}) (.lit #{literal(b)})"
          io.puts "example : eval #{language}Profile 2 [] (#{expr}) = #{outcome} := by rfl -- #{label}"
        end
      end
      stdout, stderr, checked = Open3.capture3("lake", "env", "lean", path)
      assert checked.success?, (stdout + stderr).lines.first(12).join
    end
  end

  def test_ruby
    compare("ruby", "ruby_4", [RbConfig.ruby, "-e", RUBY_PROBE])
  end

  def test_python
    compare("python", "python_3_12", [ENV.fetch("ML50_DOGFOOD_PYTHON", "python3"), "-I", "-c", PYTHON_PROBE])
  end
end
