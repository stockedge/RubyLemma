# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/ml50/adapter_sdk"
require_relative "../lib/ml50/kotlin_runtime"

# #95.C3. These inputs exercise integer semantics, outside the payment API.
class ML50SignedDivisionTest < Minitest::Test
  PAIRS = [[-7, 2], [7, -2], [-7, -2], [7, 0], [-(2**31), -1], [-(2**63), -1]].freeze
  FLOOR = %w[-4 1 -4 -1 3 -1 zero zero 2147483648 0 9223372036854775808 0].freeze
  TRUNC = %w[-3 -1 -3 1 3 -1 zero zero].freeze

  def run_command(*argv, input: "")
    out, err, status = Open3.capture3(*argv, stdin_data: input)
    assert status.success?, "#{argv.first}: #{err} #{out}"
    out.split
  end

  def check(profile, expected, *argv)
    pairs = PAIRS.take(expected.length / 2)
    assert_equal expected, run_command(*argv, input: pairs.map { |a, b| "#{a} #{b}\n" }.join)
    pairs.product(%w[div mod]).zip(expected).each do |((a, b), op), value|
      node = { "kind" => "bin", "op" => op, "lhs" => { "kind" => "lit", "value" => a },
               "rhs" => { "kind" => "lit", "value" => b } }
      error = { "zero" => "div_by_zero", "panic" => "overflow_panic" }[value]
      result = error ? { "status" => "err", "kind" => error } : { "status" => "ok", "value" => Integer(value) }
      assert_equal result, ML50::AdapterSDK.eval_ir(node, {}, profile_id: profile), "#{profile} #{a} #{op} #{b}"
    end
  end

  def test_lean_profiles
    vectors = { "ruby" => FLOOR, "python" => FLOOR,
                "rust" => TRUNC + %w[2147483648 0 panic panic],
                "kotlin" => TRUNC + %w[-2147483648 0] }
    errors = { "zero" => ".err .divByZero", "panic" => ".err .overflowPanic" }
    Dir.mktmpdir do |dir|
      path = File.join(dir, "Division.lean")
      File.open(path, "w") do |io|
        io.puts "import ML50.Proofs", "open ML50"
        vectors.each do |profile, expected|
          PAIRS.take(expected.length / 2).product(%w[evalDiv evalMod]).zip(expected).each do |((a, b), op), v|
            result = errors.fetch(v) { ".ok (.int (#{Integer(v)}))" }
            io.puts "example : #{op} #{profile}Profile (#{a}) (#{b}) = #{result} := by rfl"
          end
        end
      end
      assert_empty run_command("lake", "env", "lean", path)
    end
  end

  def test_undefined_remainder_is_not_a_c_runtime_expectation
    node = { "kind" => "bin", "op" => "mod", "lhs" => { "kind" => "lit", "value" => -(2**31) },
             "rhs" => { "kind" => "lit", "value" => -1 } }
    %w[c_17 cpp_20].each do |profile|
      assert_equal({ "status" => "err", "kind" => "overflow_ub" },
                   ML50::AdapterSDK.eval_ir(node, {}, profile_id: profile))
    end
  end

  def test_floor
    check("ruby_4", FLOOR, RbConfig.ruby, "-e", <<~'RB')
      STDIN.each_line do |line|
        a,b = line.split.map(&:to_i)
        [:/, :%].each do |op|
          puts a.public_send(op, b)
        rescue ZeroDivisionError
          puts "zero"
        end
      end
    RB
    check("python_3_12", FLOOR, ENV.fetch("ML50_DOGFOOD_PYTHON", "python3"), "-I", "-c", <<~'PY')
      import sys, operator
      for line in sys.stdin:
          a,b = map(int, line.split())
          for op in (operator.floordiv, operator.mod):
              try: print(op(a,b))
              except ZeroDivisionError: print("zero")
    PY
  end

  def test_rust
    Dir.mktmpdir do |dir|
      source = File.join(dir, "division.rs")
      exe = File.join(dir, Gem.win_platform? ? "division.exe" : "division")
      File.write(source, <<~'RS')
        fn main() {
            for line in std::io::stdin().lines() {
                let v: Vec<i64> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
                let (a,b) = (v[0],v[1]);
                for rem in [false,true] {
                    match std::panic::catch_unwind(|| if rem { a%b } else { a/b }) {
                        Ok(x) => println!("{}",x),
                        Err(e) => {
                            let msg = e.downcast_ref::<&str>().unwrap();
                            if msg.contains("overflow") { println!("panic") }
                            else if msg.contains("zero") { println!("zero") }
                            else { std::panic::resume_unwind(e) }
                        }
                    }
                }
            }
        }
      RS
      run_command(ENV.fetch("RUSTC", "rustc"), "-C", "overflow-checks=off", source, "-o", exe)
      check("rust_1", TRUNC + %w[2147483648 0 panic panic], exe)
    end
  end

  def test_kotlin
    Dir.mktmpdir do |dir|
      source = File.join(dir, "Division.kt")
      File.write(source, <<~'KT')
        fun main() {
            generateSequence(::readLine).forEach { line ->
                val (a,b) = line.split(" ").map { it.toInt() }
                for (rem in listOf(false,true)) {
                    try { println(if (rem) a%b else a/b) }
                    catch (e: ArithmeticException) { println("zero") }
                }
            }
        }
      KT
      compile, run = ML50::KotlinRuntime.commands("java", source, File.join(dir, "classes"))
      run_command(*compile)
      check("kotlin_2_2_21", TRUNC + %w[-2147483648 0], *run)
    end
  end
end
