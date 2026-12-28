require "minitest/autorun"
require "tmpdir"
require "open3"
require_relative "../lib/rails_formal/gen_eval_nested_exception"

class GenEvalNestedExceptionTest < Minitest::Test
  TARGET = <<~'RUBY'
    def safe_eval(x, y)
      begin
        eval(x > 0 ? "x / y" : "x % (y - 1)")
      rescue ZeroDivisionError
        -1
      ensure
        x + y
      end
    end
  RUBY

  ELSE_ZERO = <<~'RUBY'
    def else_zero(x, y)
      begin
        eval(x > 0 ? "x / y" : "x % (y - 1)")
      rescue ZeroDivisionError
        -1
      else
        x / (y - 1)
      ensure
        x + y
      end
    end
  RUBY

  ELSE_NORMAL = <<~'RUBY'
    def else_normal(x, y)
      begin
        eval(x > 0 ? "x / y" : "x % (y - 1)")
      rescue ZeroDivisionError
        -1
      else
        x + 7
      ensure
        x + y
      end
    end
  RUBY

  ENSURE_ZERO = <<~'RUBY'
    def ensure_zero(x, y)
      begin
        eval(x > 0 ? "x / y" : "x % (y - 1)")
      rescue ZeroDivisionError
        -1
      ensure
        x / (y - 1)
      end
    end
  RUBY

  UNCAUGHT = <<~'RUBY'
    def uncaught(x, y)
      begin
        eval(x > 0 ? "x / y" : "x % (y - 1)")
      rescue ArgumentError
        -2
      end
    end
  RUBY

  MULTI_ORDER = <<~'RUBY'
    def multi_order(x, y)
      begin
        eval(x > 0 ? "x / y" : "x % (y - 1)")
      rescue ArgumentError
        -2
      rescue ZeroDivisionError
        -1
      ensure
        x + y
      end
    end
  RUBY

  SINGLE = <<~'RUBY'
    def single(x, y)
      begin
        eval("x / y")
      rescue ZeroDivisionError
        -1
      ensure
        x + y
      end
    end
  RUBY

  def audit(source, compiled_source = source, **options)
    Dir.mktmpdir do |dir|
      code = RubyVM::InstructionSequence.compile(compiled_source, **options)
      RailsFormal::GenEvalNestedException.audit(source, "sample.rb", dir, compiled: code).fetch(0)
    end
  end

  def audit_into(dir, source)
    code = RubyVM::InstructionSequence.compile(source)
    RailsFormal::GenEvalNestedException.audit(source, "sample.rb", dir, compiled: code).fetch(0)
  end

  def test_target_static_proof_and_runtime_paths
    Dir.mktmpdir do |dir|
      row = audit_into(dir, TARGET)
      assert_equal "proved", row["status"], row["diagnostic"]
      assert_equal "safe_eval", row["method"]
      assert_equal false, row["has_else"]
      assert_equal true, row["has_ensure"]
      assert_equal 1, row["rescue_count"]
      assert_equal "nested_eval_with_ensure", row["scope"]
      assert_equal "unknown", row["whole_program"]
      assert_equal "unknown", row["unexecuted_branch_reachability"]
      assert_equal "unknown", row["arbitrary_eval_soundness"]
      proof_path = File.join(dir, row["certificate"])
      assert_equal "eval_nested_0.lean", row["certificate"]
      assert File.file?(proof_path)
      proof = File.read(proof_path)
      %w[candidateTrueTranslation candidateFalseTranslation conditionCodeTranslation
         relationTranslation rescueTranslation elseTranslation ensureTranslation
         fullCorrespondence].each do |name|
        assert_includes proof, "theorem #{name}"
      end
      refute_includes proof, "sorry"
      refute_includes proof, "admit"
      refute_includes proof, "axiom"
      refute_includes proof, "native_decide"
    end

    instance = Class.new { class_eval(TARGET) }.new
    assert_equal 3, instance.safe_eval(6, 2)
    assert_equal(-1, instance.safe_eval(6, 0))
    assert_equal 1, instance.safe_eval(-5, 3)
    assert_equal(-1, instance.safe_eval(-5, 1))
  end

  def test_outer_else_and_ensure_proofs_and_runtime
    normal_row = audit(ELSE_NORMAL)
    assert_equal "proved", normal_row["status"], normal_row["diagnostic"]
    assert_equal true, normal_row["has_else"]
    assert_equal true, normal_row["has_ensure"]
    normal = Class.new { class_eval(ELSE_NORMAL) }.new
    assert_equal 9, normal.else_normal(2, 3)
    assert_equal 13, normal.else_normal(6, 2)
    assert_equal(-1, normal.else_normal(6, 0))

    zero_row = audit(ELSE_ZERO)
    assert_equal "proved", zero_row["status"], zero_row["diagnostic"]
    zero = Class.new { class_eval(ELSE_ZERO) }.new
    assert_equal 6, zero.else_zero(6, 2)
    assert_raises(ZeroDivisionError) { zero.else_zero(6, 1) }

    ensure_row = audit(ENSURE_ZERO)
    assert_equal "proved", ensure_row["status"], ensure_row["diagnostic"]
    ens = Class.new { class_eval(ENSURE_ZERO) }.new
    assert_equal 3, ens.ensure_zero(6, 2)
    assert_equal(-1, ens.ensure_zero(6, 0))
    assert_raises(ZeroDivisionError) { ens.ensure_zero(6, 1) }
    assert_raises(ZeroDivisionError) { ens.ensure_zero(-5, 1) }
  end

  def test_uncaught_rescue_multiple_order_and_single_literal
    row = audit(UNCAUGHT)
    assert_equal "proved", row["status"], row["diagnostic"]
    assert_equal 1, row["rescue_count"]
    instance = Class.new { class_eval(UNCAUGHT) }.new
    assert_equal 3, instance.uncaught(6, 2)
    assert_equal 1, instance.uncaught(-5, 3)
    assert_raises(ZeroDivisionError) { instance.uncaught(6, 0) }
    assert_raises(ZeroDivisionError) { instance.uncaught(-5, 1) }

    multi = audit(MULTI_ORDER)
    assert_equal "proved", multi["status"], multi["diagnostic"]
    assert_equal 2, multi["rescue_count"]
    ordered = Class.new { class_eval(MULTI_ORDER) }.new
    assert_equal(-1, ordered.multi_order(6, 0))
    assert_equal 3, ordered.multi_order(6, 2)

    single = audit(SINGLE)
    assert_equal "proved", single["status"], single["diagnostic"]
    assert_equal 1, single["rescue_count"]
    one = Class.new { class_eval(SINGLE) }.new
    assert_equal 3, one.single(6, 2)
    assert_equal(-1, one.single(6, 0))
  end

  def test_negative_sources_are_unknown
    [
      'def f(x, y); begin; eval(x.to_s); rescue ZeroDivisionError; -1; end; end',
      'def f(x, y); begin; eval("1 +"); rescue ZeroDivisionError; -1; end; end',
      'def f(x, y); begin; eval(x > 0 ? "x / y" : "x % (y - 1)"); rescue CustomError; -1; end; end',
      'def f(x, y); begin; eval(x > 0 ? "x / y" : "x % (y - 1)"); rescue ZeroDivisionError; cleanup(x); end; end',
      'def f(x, y); begin; eval(x > 0 ? "x / y" : "x % (y - 1)"); rescue ZeroDivisionError; -1; ensure; cleanup(x); end; end'
    ].each do |source|
      row = audit(source)
      assert_equal "unknown", row["status"], source
    end
  end

  def test_tampered_lean_certificate_is_unknown
    Dir.mktmpdir do |dir|
      row = audit_into(dir, TARGET)
      assert_equal "proved", row["status"], row["diagnostic"]
      proof = File.read(File.join(dir, row["certificate"]))

      rescue_target = "def rescueHandlers : Handlers := [(true, (-1 : Int))]"
      assert_includes proof, rescue_target
      rescue_tampered = proof.sub(rescue_target, "def rescueHandlers : Handlers := [(true, (-2 : Int))]")
      refute_equal proof, rescue_tampered
      result = RailsFormal::GenAudit.verify(dir, "tampered_rescue.lean", rescue_tampered)
      assert_equal "unknown", result["status"]

      candidate_target = "(.bin .quot (.var 0) (.var 1))"
      assert_includes proof, candidate_target
      candidate_tampered = proof.sub(candidate_target, "(.bin .rem (.var 0) (.var 1))")
      refute_equal proof, candidate_tampered
      result = RailsFormal::GenAudit.verify(dir, "tampered_candidate.lean", candidate_tampered)
      assert_equal "unknown", result["status"]
    end
  end

  def test_cli_report_and_unknown_boundaries
    cli = File.expand_path("../tools/gen_eval_nested_exception.rb", __dir__)
    Dir.mktmpdir do |root|
      file = File.join(root, "sample.rb")
      File.write(file, TARGET)
      out = File.join(root, "out")
      _, err, status = Open3.capture3(RbConfig.ruby, cli, file, out)
      assert status.success?, err
      report = JSON.parse(File.binread(File.join(out, "report.json")))
      assert_equal "unknown", report["whole_program"]
      assert_equal "unknown", report["unexecuted_branch_reachability"]
      assert_equal "unknown", report["arbitrary_eval_soundness"]
      site = report["sites"].first
      assert_equal "proved", site["status"], site["diagnostic"]
      assert_equal true, site["has_ensure"]
      assert_equal false, site["has_else"]
      assert_equal 1, site["rescue_count"]
      assert_equal "safe_eval", site["method"]
      assert File.file?(File.join(out, site["certificate"]))
      proof = File.read(File.join(out, site["certificate"]))
      assert_includes proof, "theorem fullCorrespondence"

      bad = File.join(root, "bad.rb")
      File.write(bad, 'def f(x, y); begin; eval(x.to_s); rescue ZeroDivisionError; -1; end; end')
      out2 = File.join(root, "out2")
      _, _, status = Open3.capture3(RbConfig.ruby, cli, bad, out2)
      assert_equal 1, status.exitstatus
      report2 = JSON.parse(File.binread(File.join(out2, "report.json")))
      assert_equal "unknown", report2["whole_program"]
      assert_equal "unknown", report2["unexecuted_branch_reachability"]
      assert_equal "unknown", report2["arbitrary_eval_soundness"]
      assert_equal "unknown", report2["sites"].first["status"]

      _, _, status = Open3.capture3(RbConfig.ruby, cli)
      assert_equal 2, status.exitstatus
    end
  end
end
