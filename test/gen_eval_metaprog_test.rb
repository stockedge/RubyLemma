require "minitest/autorun"
require "tmpdir"
require "open3"
require_relative "../lib/rails_formal/gen_eval_metaprog"

class GenEvalMetaprogTest < Minitest::Test
  SCOPE_SOURCE = <<~'RUBY'
    module Outer
      K = 10
      class Target
        K = 100
      end
      class Caller
        def self.define_string
          Target.class_eval("def add_str(x); x + K; end")
        end
        def self.define_block
          Target.class_eval { define_method(:add_blk) { |x| x + K } }
        end
      end
    end
  RUBY

  INHERIT_SOURCE = <<~'RUBY'
    module OuterInherit
      class Parent
        K = 50
      end
      class Child < Parent
        def self.install
          Child.class_eval("def add_inherited(x); x + K; end")
        end
      end
    end
  RUBY

  RESCUE_SOURCE = <<~'RUBY'
    class RescueSample
      def divide_checked(x, y)
        begin
          x / y
        rescue ZeroDivisionError => e
          e.is_a?(ZeroDivisionError) ? -1 : -2
        end
      end
    end
  RUBY

  RESCUE_CONST_SOURCE = <<~'RUBY'
    class RescueConstSample
      def divide_const(x, y)
        begin
          x / y
        rescue ZeroDivisionError => e
          -1
        end
      end
    end
  RUBY

  MESSAGE_SOURCE = <<~'RUBY'
    class BadMessageSample
      def divide_bad(x, y)
        begin
          x / y
        rescue ZeroDivisionError => e
          e.message.length
        end
      end
    end
  RUBY

  DYNAMIC_SOURCE = <<~'RUBY'
    class DynamicEvalSample
      K = 1
      def self.make(src)
        DynamicEvalSample.class_eval(src)
      end
    end
  RUBY

  def audit(source)
    Dir.mktmpdir do |dir|
      rows = RailsFormal::GenEvalMetaprog.audit(source, "sample.rb", dir)
      rows.each do |row|
        if row["certificate"]
          row["_proof"] = File.read(File.join(dir, row["certificate"]))
        end
      end
      rows
    end
  end

  def check_unknown_boundaries(row)
    assert_equal "unknown", row["whole_program"]
    assert_equal "unknown", row["unexecuted_branch_reachability"]
    assert_equal "unknown", row["arbitrary_eval_soundness"]
  end

  def test_real_cruby_constant_scope_separation_and_lean_proof
    rows = audit(SCOPE_SOURCE)
    assert_equal 2, rows.size
    rows.each { |row| assert_equal "proved", row["status"], row["diagnostic"] }
    str = rows.find { |row| row["scope"] == "string_target_scope" }
    blk = rows.find { |row| row["scope"] == "block_lexical_scope" }
    assert str, "missing string eval site"
    assert blk, "missing block eval site"
    assert_equal 100, str["resolved_value"]
    assert_equal "target", str["constant_origin"]
    assert_equal "add_str", str["method"]
    assert_equal 10, blk["resolved_value"]
    assert_equal 100, blk["target_value"]
    assert_equal "add_blk", blk["method"]
    [str, blk].each do |row|
      check_unknown_boundaries(row)
      proof = row["_proof"]
      assert_includes proof, "theorem siteScope"
      assert_includes proof, "theorem observedYarvTranslation"
      assert_includes proof, "rescue_var_message_noninterference"
      %w[sorry admit axiom native_decide].each { |word| refute_includes proof, word }
    end
    assert_includes blk["_proof"], "theorem siteScopeDivergence"
    assert_includes str["_proof"], "string_class_eval_uses_target_const"

    sandbox = Module.new
    sandbox.module_eval(SCOPE_SOURCE)
    sandbox::Outer::Caller.define_string
    sandbox::Outer::Caller.define_block
    target = sandbox::Outer::Target.new
    assert_equal 105, target.add_str(5)
    assert_equal 15, target.add_blk(5)
    assert_equal 100, sandbox::Outer::Target::K
    assert_equal 10, sandbox::Outer::K
  end

  def test_parent_constant_fallback_runtime_and_proof
    rows = audit(INHERIT_SOURCE)
    assert_equal 1, rows.size
    row = rows.first
    assert_equal "proved", row["status"], row["diagnostic"]
    assert_equal "string_target_scope", row["scope"]
    assert_equal 50, row["resolved_value"]
    assert_equal "parent", row["constant_origin"]
    assert_includes row["_proof"], "string_class_eval_falls_back_to_parent"
    assert_includes row["_proof"], "theorem siteScope"
    check_unknown_boundaries(row)

    sandbox = Module.new
    sandbox.module_eval(INHERIT_SOURCE)
    sandbox::OuterInherit::Child.install
    assert_equal 55, sandbox::OuterInherit::Child.new.add_inherited(5)
  end

  def test_exception_variable_rescue_runtime_and_proof
    rows = audit(RESCUE_SOURCE)
    assert_equal 1, rows.size
    row = rows.first
    assert_equal "proved", row["status"], row["diagnostic"]
    assert_equal "rescue_variable_class_tag", row["scope"]
    assert_equal -1, row["resolved_value"]
    assert_equal 0, row["class_tag"]
    assert_equal "e", row["exception_variable"]
    proof = row["_proof"]
    %w[theorem\ siteRescueHit theorem\ siteRescueMiss theorem\ siteMessageNoninterference
       theorem\ yarvRescueBodyMatches].each do |name|
      assert_includes proof, name
    end
    %w[sorry admit axiom native_decide].each { |word| refute_includes proof, word }
    check_unknown_boundaries(row)

    sandbox = Module.new
    sandbox.module_eval(RESCUE_SOURCE)
    instance = sandbox::RescueSample.new
    assert_equal(-1, instance.divide_checked(6, 0))
    assert_equal 3, instance.divide_checked(6, 2)

    const_rows = audit(RESCUE_CONST_SOURCE)
    assert_equal 1, const_rows.size
    const_row = const_rows.first
    assert_equal "proved", const_row["status"], const_row["diagnostic"]
    assert_equal(-1, const_row["resolved_value"])
    assert_includes const_row["_proof"], "theorem siteRescueValue"

    sandbox2 = Module.new
    sandbox2.module_eval(RESCUE_CONST_SOURCE)
    instance2 = sandbox2::RescueConstSample.new
    assert_equal(-1, instance2.divide_const(6, 0))
    assert_equal 3, instance2.divide_const(6, 2)
  end

  def test_negative_sources_and_tampered_certificate_are_unknown
    message_rows = audit(MESSAGE_SOURCE)
    assert_equal 1, message_rows.size
    assert_equal "unknown", message_rows.first["status"]
    assert_equal "opaque_exception_message", message_rows.first["reason"]
    check_unknown_boundaries(message_rows.first)

    dynamic_rows = audit(DYNAMIC_SOURCE)
    assert_equal 1, dynamic_rows.size
    assert_equal "unknown", dynamic_rows.first["status"]
    assert_equal "dynamic_string_argument", dynamic_rows.first["reason"]
    check_unknown_boundaries(dynamic_rows.first)

    Dir.mktmpdir do |dir|
      rows = RailsFormal::GenEvalMetaprog.audit(SCOPE_SOURCE, "sample.rb", dir)
      row = rows.find { |r| r["scope"] == "string_target_scope" }
      assert_equal "proved", row["status"], row["diagnostic"]
      proof = File.read(File.join(dir, row["certificate"]))
      target = "def observedYarvIns : List YarvIns := [.loadArg, .pushConst (100 : Int), .optAdd, .leave]"
      assert_includes proof, target
      tampered = proof.sub(target, target.sub("100", "101"))
      refute_equal proof, tampered
      result = RailsFormal::GenAudit.verify(dir, "tampered_metaprog.lean", tampered)
      assert_equal "unknown", result["status"]

      rescue_rows = RailsFormal::GenEvalMetaprog.audit(RESCUE_SOURCE, "rescue.rb", dir)
      rescue_row = rescue_rows.first
      assert_equal "proved", rescue_row["status"], rescue_row["diagnostic"]
      rescue_proof = File.read(File.join(dir, rescue_row["certificate"]))
      rescue_target = "evalRescueBody observedYarvRescueBody (ExInfo.mk 0 \"m1\") =\n      (-1 : Int)"
      assert_includes rescue_proof, rescue_target
      rescue_tampered = rescue_proof.sub(rescue_target, rescue_target.sub("-1", "-2"))
      refute_equal rescue_proof, rescue_tampered
      result2 = RailsFormal::GenAudit.verify(dir, "tampered_rescue_metaprog.lean", rescue_tampered)
      assert_equal "unknown", result2["status"]
    end
  end

  def test_cli_exit_codes_and_unknown_boundaries
    cli = File.expand_path("../tools/gen_eval_metaprog.rb", __dir__)
    Dir.mktmpdir do |root|
      good = File.join(root, "good.rb")
      File.write(good, SCOPE_SOURCE)
      out = File.join(root, "out")
      _, err, status = Open3.capture3(RbConfig.ruby, cli, good, out)
      assert status.success?, err
      report = JSON.parse(File.binread(File.join(out, "report.json")))
      assert_equal "unknown", report["whole_program"]
      assert_equal "unknown", report["unexecuted_branch_reachability"]
      assert_equal "unknown", report["arbitrary_eval_soundness"]
      assert_equal 2, report["sites"].size
      report["sites"].each do |site|
        assert_equal "proved", site["status"], site["diagnostic"]
        check_unknown_boundaries(site)
        assert File.file?(File.join(out, site["certificate"]))
      end

      bad = File.join(root, "bad.rb")
      File.write(bad, MESSAGE_SOURCE)
      out2 = File.join(root, "out2")
      _, _, status = Open3.capture3(RbConfig.ruby, cli, bad, out2)
      assert_equal 1, status.exitstatus
      report2 = JSON.parse(File.binread(File.join(out2, "report.json")))
      assert_equal "unknown", report2["whole_program"]
      assert_equal "unknown", report2["unexecuted_branch_reachability"]
      assert_equal "unknown", report2["arbitrary_eval_soundness"]
      assert_equal "unknown", report2["sites"].first["status"]
      assert_equal "opaque_exception_message", report2["sites"].first["reason"]

      _, _, status = Open3.capture3(RbConfig.ruby, cli)
      assert_equal 2, status.exitstatus
      _, _, status = Open3.capture3(RbConfig.ruby, cli, good)
      assert_equal 2, status.exitstatus
    end
  end
end
