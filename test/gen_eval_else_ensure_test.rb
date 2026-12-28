require "minitest/autorun"
require "tmpdir"
require "open3"
require_relative "../lib/rails_formal/gen_eval_else_ensure"

class GenEvalElseEnsureTest < Minitest::Test
  FULL = <<~'RUBY'
    def f(x, y)
      eval(begin
        x / y < 2 ? "11" : "22"
      rescue ZeroDivisionError
        "33"
      else
        x / (y - 1) < 0 ? "44" : "55"
      ensure
        x / (y - 2)
      end)
    end
  RUBY

  NO_ENSURE = <<~'RUBY'
    def f(x, y)
      eval(begin
        x / y < 2 ? "11" : "22"
      rescue ZeroDivisionError
        "33"
      else
        x / (y - 1) < 0 ? "44" : "55"
      end)
    end
  RUBY

  NO_ELSE = <<~'RUBY'
    def f(x, y)
      eval(begin
        x / y < 2 ? "11" : "22"
      rescue ZeroDivisionError
        "33"
      ensure
        x / (y - 2)
      end)
    end
  RUBY

  ENSURE_ONLY = <<~'RUBY'
    def f(x, y)
      eval(begin
        x / y < 2 ? "11" : "22"
      ensure
        x / (y - 2)
      end)
    end
  RUBY

  MULTI_ORDER = <<~'RUBY'
    def f(x, y)
      eval(begin
        x / y < 2 ? "11" : "22"
      rescue ArgumentError
        "99"
      rescue StandardError
        "77"
      else
        x / (y - 1) < 0 ? "44" : "55"
      ensure
        x / (y - 2)
      end)
    end
  RUBY

  MULTI_NOMATCH = <<~'RUBY'
    def f(x, y)
      eval(begin
        x / y < 2 ? "11" : "22"
      rescue ArgumentError
        "99"
      else
        x / (y - 1) < 0 ? "44" : "55"
      ensure
        x / (y - 2)
      end)
    end
  RUBY

  def audit_into(dir, source, compiled: nil)
    code = compiled || RubyVM::InstructionSequence.compile(source)
    RailsFormal::GenEvalElseEnsure.audit(source, "sample.rb", dir, compiled: code)
  end

  def audit(source, compiled_source = source, **options)
    Dir.mktmpdir do |dir|
      code = RubyVM::InstructionSequence.compile(compiled_source, **options)
      audit_into(dir, source, compiled: code).fetch(0)
    end
  end

  def test_full_static_proof_and_certificate
    Dir.mktmpdir do |dir|
      row = audit_into(dir, FULL).fetch(0)
      assert_equal "proved", row["status"], row["diagnostic"]
      assert_equal "f", row["method"]
      assert_equal true, row["has_else"]
      assert_equal true, row["has_ensure"]
      assert_equal 1, row["rescue_count"]
      assert_equal "integer_eval_argument_with_else_and_ensure", row["scope"]
      proof_path = File.join(dir, row["certificate"])
      assert File.file?(proof_path)
      proof = File.read(proof_path)
      %w[translation elseTranslation rescueTranslation ensureTranslation fullCorrespondence].each do |name|
        assert_includes proof, "theorem #{name}"
      end
      refute_includes proof, "sorry"
      refute_includes proof, "admit"
      refute_includes proof, "axiom"
    end
    assert_equal "proved", audit(FULL, FULL, specialized_instruction: false)["status"]
  end

  def test_runtime_four_paths
    instance = Class.new { class_eval(FULL) }.new
    # begin normal, else normal ("55"), ensure normal => else result wins.
    assert_equal 55, instance.f(4, 3)
    # begin raises, rescue catches ("33"), else skipped, ensure normal.
    assert_equal 33, instance.f(4, 0)
    # begin normal, else raises 4 / 0, rescue must not catch it.
    assert_raises(ZeroDivisionError) { instance.f(4, 1) }
    # begin normal, else normal, ensure raises 4 / 0 and overrides.
    assert_raises(ZeroDivisionError) { instance.f(4, 2) }
  end

  def test_multiple_rescue_order
    row = audit(MULTI_ORDER)
    assert_equal "proved", row["status"], row["diagnostic"]
    assert_equal 2, row["rescue_count"]
    instance = Class.new { class_eval(MULTI_ORDER) }.new
    assert_equal 77, instance.f(4, 0)
    assert_equal 55, instance.f(4, 3)

    row = audit(MULTI_NOMATCH)
    assert_equal "proved", row["status"], row["diagnostic"]
    assert_equal 1, row["rescue_count"]
    other = Class.new { class_eval(MULTI_NOMATCH) }.new
    assert_raises(ZeroDivisionError) { other.f(4, 0) }
    assert_equal 55, other.f(4, 3)
  end

  def test_optional_else_and_ensure_shapes
    no_ensure = audit(NO_ENSURE)
    assert_equal "proved", no_ensure["status"], no_ensure["diagnostic"]
    assert_equal true, no_ensure["has_else"]
    assert_equal false, no_ensure["has_ensure"]

    no_else = audit(NO_ELSE)
    assert_equal "proved", no_else["status"], no_else["diagnostic"]
    assert_equal false, no_else["has_else"]
    assert_equal true, no_else["has_ensure"]

    ensure_only = audit(ENSURE_ONLY)
    assert_equal "proved", ensure_only["status"], ensure_only["diagnostic"]
    assert_equal false, ensure_only["has_else"]
    assert_equal true, ensure_only["has_ensure"]
    assert_equal 0, ensure_only["rescue_count"]

    instance = Class.new { class_eval(ENSURE_ONLY) }.new
    assert_raises(ZeroDivisionError) { instance.f(1, 0) }
    assert_equal 11, instance.f(1, 1)
    assert_raises(ZeroDivisionError) { instance.f(1, 2) }
  end

  def test_negative_sources_are_unknown
    [
      'def f(x); eval(x.to_s); end',
      'def f(x,y); eval(begin; x / y < 2 ? "11" : "22"; rescue CustomError; "33"; end); end',
      'def f(x,y); eval(begin; x / y < 2 ? "11" : "22"; ensure; cleanup(x); end); end',
      'def f(x,y); eval(begin; x / y < 2 ? "11" : "22"; rescue ZeroDivisionError; "33"; ensure; cleanup(x); end); end'
    ].each do |source|
      row = audit(source)
      assert_equal "unknown", row["status"], source
    end
  end

  def test_corrupt_catch_table_ranges_are_rejected
    mutations = [
      ->(t) { t[0][3] = t[0][4] }, # rescue protection extends through else
      ->(t) { t[0][4] = t[0][2] }, # rescue resume points back to body start
      ->(t) { t[1][2] = t[1][3] }, # retry range disagrees with rescue
      ->(t) { t.last[3] = t.last[4] }, # ensure protection stops at eval
      ->(t) { t.last[5] = 1 }
    ]
    mutations.each do |change|
      Dir.mktmpdir do |dir|
        scan = RailsFormal::GenEvalElseEnsure.new
        scan.scan(FULL, "corrupt.rb")
        seq = scan.instance_variable_get(:@sites).first.last
        change.call(seq[12])
        assert_equal "unknown", scan.results(dir).first["status"]
      end
    end
  end

  def test_tampered_lean_constants_and_else_are_rejected
    Dir.mktmpdir do |dir|
      row = audit_into(dir, FULL).fetch(0)
      assert_equal "proved", row["status"], row["diagnostic"]
      proof = File.read(File.join(dir, row["certificate"]))

      body_target = "(.val (2 : Int))) .lt [49, 49]"
      assert_includes proof, body_target
      body_tampered = proof.sub(body_target, "(.val (3 : Int))) .lt [49, 49]")
      refute_equal proof, body_tampered
      result = RailsFormal::GenAudit.verify(dir, "tampered_body.lean", body_tampered)
      assert_equal "unknown", result["status"]

      else_target = "(.cond (.bin .sub (.bin .quot (.val _v0) (.bin .sub (.val _v1) (.val (1 : Int)))) " \
                    "(.val (0 : Int))) .lt [52, 52] [53, 53]) : Option BranchExpr"
      assert_includes proof, else_target
      else_tampered = proof.sub(else_target, else_target.sub("[52, 52]", "[52, 54]"))
      refute_equal proof, else_tampered
      result = RailsFormal::GenAudit.verify(dir, "tampered_else.lean", else_tampered)
      assert_equal "unknown", result["status"]
    end
  end

  def test_cli_report_and_unknown_boundaries
    cli = File.expand_path("../tools/gen_eval_else_ensure.rb", __dir__)
    Dir.mktmpdir do |root|
      file = File.join(root, "sample.rb")
      File.write(file, FULL)
      out = File.join(root, "out")
      _, err, status = Open3.capture3(RbConfig.ruby, cli, file, out)
      assert status.success?, err
      report = JSON.parse(File.binread(File.join(out, "report.json")))
      assert_equal "unknown", report["whole_program"]
      assert_equal "unknown", report["unexecuted_branch_reachability"]
      assert_equal "unknown", report["eval_body_semantics"]
      site = report["sites"].first
      assert_equal "proved", site["status"]
      assert_equal true, site["has_else"]
      assert_equal true, site["has_ensure"]
      assert_equal 1, site["rescue_count"]
      assert site["method"]
      assert site["line"]
      assert site["scope"]
      assert File.file?(File.join(out, site["certificate"]))
      proof = File.read(File.join(out, site["certificate"]))
      assert_includes proof, "theorem fullCorrespondence"

      bad = File.join(root, "bad.rb")
      File.write(bad, 'def f(x); eval(x.to_s); end')
      out2 = File.join(root, "out2")
      _, _, status = Open3.capture3(RbConfig.ruby, cli, bad, out2)
      assert_equal 1, status.exitstatus
      report2 = JSON.parse(File.binread(File.join(out2, "report.json")))
      assert_equal "unknown", report2["whole_program"]
      assert_equal "unknown", report2["unexecuted_branch_reachability"]
      assert_equal "unknown", report2["eval_body_semantics"]
      assert_equal "unknown", report2["sites"].first["status"]

      _, _, status = Open3.capture3(RbConfig.ruby, cli)
      assert_equal 2, status.exitstatus
    end
  end
end
