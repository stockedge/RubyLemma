# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/ml50/adapter_sdk"

# Issue #95: Exception-semantics differential tests across real Ruby, Python,
# Go, and TypeScript/Node toolchains compared against the ML50 Lean error/none
# semantic profile model (formal/ML50/Semantics.lean & Profiles.lean).
class ML50PolicyExceptionsTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)

  RUBY_BIN = RbConfig.ruby
  PYTHON_BIN = ENV["ML50_PYTHON"] || File.join(
    ENV.fetch("LOCALAPPDATA", "C:\\Users\\issei\\AppData\\Local"),
    "Programs/Python/Python312/python.exe"
  )
  GO_BIN = ENV["ML50_GO"] || File.join(ROOT, ".lake/go140/go/bin/go.exe")
  NODE_BIN = ENV["ML50_NODE"] || "node"
  TSC_JS = ENV["ML50_TSC_JS"] || File.join(ROOT, ".lake/ml50-win93/ts/package/lib/tsc.js")

  def setup
    assert File.file?(RUBY_BIN), "ruby binary missing: #{RUBY_BIN}"
    assert File.file?(PYTHON_BIN), "python binary missing: #{PYTHON_BIN}"
    assert File.file?(GO_BIN), "go binary missing: #{GO_BIN}"
    assert File.file?(TSC_JS), "tsc.js missing: #{TSC_JS}"
  end

  def test_division_by_zero_differential_across_four_languages
    # Lean model (formal/ML50/Semantics.lean evalDiv):
    # - ruby_4 / python_3_12 (.floorDiv) -> .err .divByZero
    # - go_1_22 (.truncDiv)              -> .err .divByZero
    # - typescript_5 (.binary64)         -> .ok (.infinity false) for 10/0, .ok .nan for 0/0
    assert_equal({ "status" => "err", "kind" => "div_by_zero" }, eval_bin("ruby_4", "div", 10, 0))
    assert_equal({ "status" => "err", "kind" => "div_by_zero" }, eval_bin("python_3_12", "div", 10, 0))
    assert_equal({ "status" => "err", "kind" => "div_by_zero" }, eval_bin("go_1_22", "div", 10, 0))

    ts_pos = eval_bin("typescript_5", "div", 10, 0)
    assert_equal "ok", ts_pos["status"]
    assert_equal Float::INFINITY, ts_pos["value"]

    ts_nan = eval_bin("typescript_5", "div", 0, 0)
    assert_equal "ok", ts_nan["status"]
    assert ts_nan["value"].nan?

    # 1. Ruby: 10 / 0 raises ZeroDivisionError
    rb_out, rb_err, rb_status = run_ruby("puts(10 / 0)\n")
    refute rb_status.success?, "Ruby 10 / 0 must fail, got stdout=#{rb_out.inspect}"
    assert_match(/ZeroDivisionError/, rb_err)

    # 2. Python: 10 // 0 and 10 / 0 raise ZeroDivisionError
    py_out, py_err, py_status = run_python("print(10 // 0)\n")
    refute py_status.success?, "Python 10 // 0 must fail, got stdout=#{py_out.inspect}"
    assert_match(/ZeroDivisionError/, py_err)

    py_f_out, py_f_err, py_f_status = run_python("print(10 / 0)\n")
    refute py_f_status.success?, "Python 10 / 0 must fail, got stdout=#{py_f_out.inspect}"
    assert_match(/ZeroDivisionError/, py_f_err)

    # 3. Go: compile-time constant 10 / 0 fails compilation; runtime var div0 panics
    go_const_src = <<~GO
      package main
      import "fmt"
      func main() { fmt.Println(10 / 0) }
    GO
    _go_c_out, go_c_err, go_c_status = run_go(go_const_src)
    refute go_c_status.success?, "Go constant 10 / 0 must fail at compile time"
    assert_match(/division by zero/i, go_c_err)

    go_rt_src = <<~GO
      package main
      import "fmt"
      func main() {
        var a int64 = 10
        var b int64 = 0
        fmt.Println(a / b)
      }
    GO
    _go_r_out, go_r_err, go_r_status = run_go(go_rt_src)
    refute go_r_status.success?, "Go runtime 10 / 0 must panic"
    assert_match(/runtime error: integer divide by zero/, go_r_err)

    # 4. TypeScript/Node: unguarded 10 / 0 yields Infinity and 0 / 0 yields NaN;
    #    explicit guard raises RangeError matching the error model.
    ts_unguarded = <<~TS
      const a: number = 10;
      const b: number = 0;
      console.log(JSON.stringify([String(a / b), String(0 / b)]));
    TS
    ts_out, ts_err, ts_status = compile_and_run_ts(ts_unguarded)
    assert ts_status.success?, "TS unguarded div0 should succeed with Infinity/NaN: #{ts_err}"
    assert_equal %w[Infinity NaN], JSON.parse(ts_out.strip)

    ts_guarded = <<~TS
      function safeDiv(a: number, b: number): number {
        if (b === 0) {
          throw new RangeError("div_by_zero");
        }
        return a / b;
      }
      console.log(safeDiv(10, 0));
    TS
    _ts_g_out, ts_g_err, ts_g_status = compile_and_run_ts(ts_guarded)
    refute ts_g_status.success?, "TS guarded div0 must throw"
    assert_match(/RangeError: div_by_zero/, ts_g_err)
  end

  def test_invalid_type_and_null_dereference_differential_across_four_languages
    # Lean model (formal/ML50/Semantics.lean toIntWithProfile):
    # - .none + 1 is .err .typeError in all four profiles
    # - true + 1 is .ok (.int 2) in python_3_12 (boolAsInt := true), .err .typeError in ruby_4, go_1_22, typescript_5
    %w[ruby_4 python_3_12 go_1_22 typescript_5].each do |profile|
      assert_equal({ "status" => "err", "kind" => "type_error" }, eval_bin(profile, "add", nil, 1), profile)
    end
    assert_equal({ "status" => "ok", "value" => 2 }, eval_bin("python_3_12", "add", true, 1))
    %w[ruby_4 go_1_22 typescript_5].each do |profile|
      assert_equal({ "status" => "err", "kind" => "type_error" }, eval_bin(profile, "add", true, 1), profile)
    end

    # 1. Ruby: nil + 1 -> NoMethodError; 1 + nil -> TypeError; nil.missing -> NoMethodError; true + 1 -> NoMethodError
    _out, err, status = run_ruby("puts(nil + 1)\n")
    refute status.success?
    assert_match(/NoMethodError/, err)

    _out, err, status = run_ruby("puts(1 + nil)\n")
    refute status.success?
    assert_match(/TypeError/, err)

    _out, err, status = run_ruby("x = nil\nputs(x.missing_field)\n")
    refute status.success?
    assert_match(/NoMethodError/, err)

    _out, err, status = run_ruby("puts(true + 1)\n")
    refute status.success?
    assert_match(/NoMethodError/, err)

    # 2. Python: None + 1 -> TypeError; None.missing_field -> AttributeError; True + 1 -> 2
    _out, err, status = run_python("print(None + 1)\n")
    refute status.success?
    assert_match(/TypeError/, err)

    _out, err, status = run_python("x = None\nprint(x.missing_field)\n")
    refute status.success?
    assert_match(/AttributeError/, err)

    py_bool_out, py_bool_err, py_bool_status = run_python("print(True + 1)\n")
    assert py_bool_status.success?, py_bool_err
    assert_equal "2", py_bool_out.strip

    # 3. Go: nil + 1 fails compile-time type check; nil pointer field dereference panics at runtime
    go_nil_arith = <<~GO
      package main
      func main() { _ = nil + 1 }
    GO
    _out, err, status = run_go(go_nil_arith)
    refute status.success?
    assert_match(/invalid operation|mismatched types|untyped nil/i, err)

    go_nil_deref = <<~GO
      package main
      import "fmt"
      type Box struct { val int64 }
      func main() {
        var p *Box = nil
        fmt.Println(p.val + 1)
      }
    GO
    _out, err, status = run_go(go_nil_deref)
    refute status.success?
    assert_match(/runtime error: invalid memory address or nil pointer dereference/, err)

    # 4. TypeScript/Node: tsc --strict rejects null arithmetic and null property dereference;
    #    Node runtime throws TypeError on null dereference
    ts_null_arith = <<~TS
      const x: number | null = null;
      const y: number = x + 1;
      console.log(y);
    TS
    tsc_out, tsc_err, tsc_status = compile_ts(ts_null_arith)
    refute tsc_status.success?, "tsc --strict must reject null + 1"
    assert_match(/TS18047|TS2365|possibly 'null'/, "#{tsc_out}\n#{tsc_err}")

    ts_null_field = <<~TS
      const obj: { missing: number } | null = null;
      console.log(obj.missing);
    TS
    tsc_f_out, tsc_f_err, tsc_f_status = compile_ts(ts_null_field)
    refute tsc_f_status.success?, "tsc --strict must reject null field dereference"
    assert_match(/TS18047|possibly 'null'/, "#{tsc_f_out}\n#{tsc_f_err}")

    js_out, js_err, js_status = run_node("const obj = null; console.log(obj.missing);\n")
    refute js_status.success?, "Node null dereference must throw, got stdout=#{js_out.inspect}"
    assert_match(/TypeError/, js_err)
  end

  def test_integer_overflow_and_boundary_differential_across_four_languages
    max_i64 = (2**63) - 1
    expected_unbounded = 2**63
    expected_i64_wrap = -(2**63)
    max_safe_js = (2**53) - 1
    exact_2_53 = 2**53

    # Lean model (formal/ML50/Semantics.lean normalizeInt):
    # - ruby_4 / python_3_12 (.unbounded, .arbitrary) -> 9223372036854775808
    # - go_1_22 (.signed64, .wrap)                    -> -9223372036854775808
    # - typescript_5 (.ieee754Safe, .exactBinary64)   -> 9007199254740992 at 2^53
    assert_equal({ "status" => "ok", "value" => expected_unbounded }, eval_bin("ruby_4", "add", max_i64, 1))
    assert_equal({ "status" => "ok", "value" => expected_unbounded }, eval_bin("python_3_12", "add", max_i64, 1))
    assert_equal({ "status" => "ok", "value" => expected_i64_wrap }, eval_bin("go_1_22", "add", max_i64, 1))
    assert_equal({ "status" => "ok", "value" => exact_2_53 }, eval_bin("typescript_5", "add", max_safe_js, 1))

    # 1. Ruby: arbitrary precision Integer promotion
    rb_out, rb_err, rb_status = run_ruby("puts((2**63 - 1) + 1)\n")
    assert rb_status.success?, rb_err
    assert_equal expected_unbounded.to_s, rb_out.strip

    # 2. Python: arbitrary precision int promotion
    py_out, py_err, py_status = run_python("print((2**63 - 1) + 1)\n")
    assert py_status.success?, py_err
    assert_equal expected_unbounded.to_s, py_out.strip

    # 3. Go: signed 64-bit two's-complement wraparound
    go_wrap_src = <<~GO
      package main
      import "fmt"
      func main() {
        var max int64 = 9223372036854775807
        var one int64 = 1
        fmt.Println(max + one)
      }
    GO
    go_out, go_err, go_status = run_go(go_wrap_src)
    assert go_status.success?, go_err
    assert_equal expected_i64_wrap.to_s, go_out.strip

    # 4. TypeScript/Node: IEEE-754 binary64 exact up to 2^53, then precision loss (2^53 + 1 === 2^53)
    ts_boundary = <<~TS
      const maxSafe: number = Number.MAX_SAFE_INTEGER;
      const atPow53: number = maxSafe + 1;
      const beyondPow53: number = atPow53 + 1;
      console.log(JSON.stringify([atPow53, beyondPow53, beyondPow53 === atPow53]));
    TS
    ts_out, ts_err, ts_status = compile_and_run_ts(ts_boundary)
    assert ts_status.success?, ts_err
    at_pow53, beyond_pow53, lost_precision = JSON.parse(ts_out.strip)
    assert_equal exact_2_53, at_pow53
    assert_equal exact_2_53, beyond_pow53
    assert_equal true, lost_precision
  end

  private

  def eval_bin(profile_id, op, lhs, rhs)
    node = {
      "kind" => "bin",
      "op" => op,
      "lhs" => { "kind" => "lit", "value" => lhs },
      "rhs" => { "kind" => "lit", "value" => rhs }
    }
    ML50::AdapterSDK.eval_ir(node, {}, profile_id: profile_id)
  end

  def run_ruby(source)
    Dir.mktmpdir("ml50-exc-rb-") do |dir|
      path = File.join(dir, "prog.rb")
      File.write(path, source)
      Open3.capture3(RUBY_BIN, path)
    end
  end

  def run_python(source)
    Dir.mktmpdir("ml50-exc-py-") do |dir|
      path = File.join(dir, "prog.py")
      File.write(path, source)
      Open3.capture3(PYTHON_BIN, "-I", path)
    end
  end

  def run_go(source)
    Dir.mktmpdir("ml50-exc-go-") do |dir|
      path = File.join(dir, "main.go")
      File.write(path, source)
      Open3.capture3(GO_BIN, "run", path, chdir: dir)
    end
  end

  def compile_ts(source)
    Dir.mktmpdir("ml50-exc-tsc-") do |dir|
      ts_path = File.join(dir, "prog.ts")
      File.write(ts_path, source)
      Open3.capture3(NODE_BIN, TSC_JS, "--strict", "--target", "ES2022", "--noEmitOnError", "--outDir", dir, ts_path)
    end
  end

  def compile_and_run_ts(source)
    Dir.mktmpdir("ml50-exc-ts-") do |dir|
      ts_path = File.join(dir, "prog.ts")
      File.write(ts_path, source)
      c_out, c_err, c_status = Open3.capture3(
        NODE_BIN, TSC_JS, "--strict", "--target", "ES2022", "--noEmitOnError", "--outDir", dir, ts_path
      )
      assert c_status.success?, "tsc compilation failed: #{c_out}\n#{c_err}"
      Open3.capture3(NODE_BIN, File.join(dir, "prog.js"))
    end
  end

  def run_node(source)
    Dir.mktmpdir("ml50-exc-node-") do |dir|
      js_path = File.join(dir, "prog.js")
      File.write(js_path, source)
      Open3.capture3(NODE_BIN, js_path)
    end
  end
end
