# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/ml50_external"

class ML50ExternalTest < Minitest::Test
  E = ML50::ExternalChecker
  IR = <<~LLVM
    define i32 @score(i32 %x, i32 %y) {
      %a = mul i32 %x, 13
      %b = add i32 %a, %y
      %c = xor i32 %b, 37
      ret i32 %c
    }
  LLVM

  def test_rejects_non_total_and_malformed_ir
    ["mul nuw", "mul nsw", "sdiv", "load", "shl", "call", "phi"].each do |op|
      assert_raises(E::Unsupported) { E.translate(IR.sub("mul", op)) }
    end
    [IR + IR, IR.sub("i32", "i64"), IR.sub("%a =", "%x ="), IR.sub("%a,", "%z,"),
     IR.sub("13", "poison"), IR.sub("37", "4294967296"), IR.sub("13", "13, !range !0"),
     IR.sub("ret", "br"), IR.sub("}", "unreachable\n}")].each do |ir|
      assert_raises(E::Unsupported) { E.translate(ir) }
    end
  end

  def test_binding
    query = E.translate(IR)
    assert_equal 3, E.binding("source", IR, query).size
    assert_raises(E::Unsupported) { E.binding("source", IR.sub("37", "38"), query) }
    assert_raises(E::Unsupported) { E.binding("source", IR, query.sub("distinct", "=")) }
  end

  def test_result_protocol
    r = ML50::SDK::ProcessRunner::Result.new(exit_code: 0, stdout: "unsat\n", stderr: "")
    assert_equal "equivalent", E.verdict(r)
    { "sat" => "counterexample", "unknown" => "unknown", "" => "failure",
      "unsat\nsat" => "failure", "unsat\n(error)" => "failure" }.each do |text, expected|
      r.stdout = text
      assert_equal expected, E.verdict(r)
    end
    r.stdout = "unsat"
    { exit_code: 1, signal: 9, stderr: "error", stdout_truncated: true, stderr_truncated: true,
      timed_out: true, spawn_error: "absent" }.each do |key, value|
      copy = r.dup
      copy[key] = value
      expected = { timed_out: "timeout", spawn_error: "unavailable" }.fetch(key, "failure")
      assert_equal expected, E.verdict(copy)
    end
  end

  def test_real_unknown_and_parse_error
    root = ML50::ExternalReplay::ROOT
    solver = ENV["ML50_WSL_LLVM"] ? ["wsl.exe", "-e", "z3"] : [ENV.fetch("Z3", "z3")]
    Dir.mktmpdir("solver105", root) do |dir|
      runner = ML50::SDK::ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
      path = "#{File.basename(dir)}/test.smt2"
      { "unknown" => "(set-option :rlimit 1)\n#{E.translate(IR)}",
        "failure" => "(bad syntax\n" }.each do |expected, query|
        File.binwrite(File.join(root, path), query)
        r = runner.run([*solver, "-smt2", path], cwd: root, timeout_ms: 30_000)
        assert_equal expected, E.verdict(r), r.stderr
      end
    end
  end

  def test_fresh_artifacts_and_substitution
    report = ML50::ExternalReplay.new.run
    assert ML50::ExternalReplay.bound?(report)
    %w[source llvm smt2 stdout checker outcome].each do |field|
      changed = JSON.parse(JSON.generate(report))
      changed["cases"][0][field] += "changed"
      refute ML50::ExternalReplay.bound?(changed), field
    end
    report["cases"][0]["commands"].last["timeout"] = true
    refute ML50::ExternalReplay.bound?(report)
  end
end
