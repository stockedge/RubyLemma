require "minitest/autorun"
require "tmpdir"
require "open3"
require "json"
require "rbconfig"
require_relative "../lib/rails_formal/gen_eval_instance_hier"

class GenEvalInstanceHierTest < Minitest::Test
  INSTANCE_SOURCE = <<~'RUBY'
    class InstanceHierSample
      K = 100
      def initialize
        @n = 7
      end
      def string_eval
        instance_eval("@n + K")
      end
      def string_self_eval
        self.instance_eval("@n - K")
      end
      def block_eval
        local = 5
        instance_eval { @n + local }
      end
      def block_param_eval(local)
        instance_eval { @n + local }
      end
      def binding_eval
        local = 9
        b = binding
        b.eval("local")
      end
      def binding_expr_eval
        local = 4
        binding.eval("local + 2")
      end
      def binding_param_eval(x)
        binding.eval("x * 3")
      end
    end
  RUBY

  RESCUE_SOURCE = <<~'RUBY'
    class RescueHierSample
      def classify(err)
        begin
          raise err
        rescue NoMethodError
          11
        rescue NameError
          22
        rescue StandardError
          33
        end
      end
      def key_order
        begin
          raise KeyError.new("missing")
        rescue IndexError
          44
        rescue StandardError
          55
        end
      end
      def specific_before_super(err)
        begin
          raise err
        rescue KeyError
          66
        rescue IndexError
          77
        rescue StandardError
          88
        end
      end
    end
  RUBY

  SHADOWED_SOURCE = <<~'RUBY'
    class ShadowedHierSample
      def self.install
        if false
          eval("begin; raise ZeroDivisionError; rescue StandardError; 71; rescue ZeroDivisionError; 72; end")
        end
      end
      def direct_shadowed
        begin
          raise ZeroDivisionError
        rescue StandardError
          81
        rescue ZeroDivisionError
          82
        end
      end
      def key_shadowed
        begin
          raise KeyError.new("missing")
        rescue StandardError
          91
        rescue KeyError
          92
        rescue IndexError
          93
        end
      end
    end
  RUBY

  NEGATIVE_SOURCE = <<~'RUBY'
    class NegativeEvalSample
      class CustomError < StandardError; end
      def dynamic_instance(src)
        instance_eval(src)
      end
      def interpolated_instance(src)
        instance_eval("@n + #{src}")
      end
      def dynamic_binding(src)
        binding.eval(src)
      end
      def dynamic_eval(src)
        eval(src)
      end
      def custom_rescue
        begin
          raise "x"
        rescue CustomError
          1
        end
      end
      def message_rescue
        begin
          1 / 0
        rescue ZeroDivisionError => e
          e.message.length
        end
      end
    end
  RUBY

  GOOD_CLI_SOURCE = <<~'RUBY'
    class CliGoodSample
      K = 3
      def initialize
        @n = 4
      end
      def string_eval
        instance_eval("@n + K")
      end
      def rescue_eval
        begin
          raise NameError
        rescue NoMethodError
          1
        rescue NameError
          2
        rescue StandardError
          3
        end
      end
    end
  RUBY

  TAMPER_SOURCE = <<~'RUBY'
    class TamperSample
      K = 2
      def initialize
        @n = 3
      end
      def run
        instance_eval("@n + K")
      end
      def rescue_run
        begin
          raise NameError
        rescue NoMethodError
          1
        rescue NameError
          2
        rescue StandardError
          3
        end
      end
    end
  RUBY

  def audit(source)
    Dir.mktmpdir do |dir|
      rows = RailsFormal::GenEvalInstanceHier.audit(source, "sample.rb", dir)
      rows.each do |row|
        next unless row["certificate"]
        row["_proof"] = File.read(File.join(dir, row["certificate"]))
      end
      rows
    end
  end

  def check_unknown_boundaries(row)
    assert_equal "unknown", row["whole_program"]
    assert_equal "unknown", row["unexecuted_branch_reachability"]
    assert_equal "unknown", row["arbitrary_eval_soundness"]
  end

  def check_proof_tokens(proof)
    %w[sorry admit axiom native_decide].each { |word| refute_includes proof, word }
  end

  def test_instance_eval_string_block_and_binding_differential
    rows = audit(INSTANCE_SOURCE)
    assert_equal 7, rows.size
    rows.each { |row| assert_equal "proved", row["status"], row["reason"] || row["diagnostic"] }
    rows.each { |row| check_unknown_boundaries(row) }

    str = rows.find { |row| row["expression"] == "@n + K" }
    assert str, "missing string instance_eval row"
    assert_equal "instance_eval_string", str["scope"]
    assert_equal "@n", str["receiver_ivar"]
    assert_equal "K", str["constant"]
    assert_equal 100, str["constant_value"]
    assert_equal "target", str["constant_origin"]
    assert_equal 107, str["resolved_value"]

    self_str = rows.find { |row| row["expression"] == "@n - K" }
    assert self_str, "missing self.instance_eval row"
    assert_equal(-93, self_str["resolved_value"])

    blk = rows.find { |row| row["expression"] == "@n + local" && row["resolved_value"] == 12 }
    assert blk, "missing block instance_eval row"
    assert_equal "instance_eval_block", blk["scope"]
    assert_equal "@n", blk["receiver_ivar"]
    assert_equal ["local"], blk["outer_locals"]

    param_blk = rows.find { |row| row["expression"] == "@n + local" && row["scope"] == "instance_eval_block" && row["resolved_value"].nil? }
    assert param_blk, "missing parameterized block instance_eval row"

    bind = rows.find { |row| row["scope"] == "binding_eval" && row["expression"] == "local" }
    assert bind, "missing binding.eval row"
    assert_equal ["local"], bind["captured_locals"]
    assert_equal 9, bind["resolved_value"]

    bind_expr = rows.find { |row| row["scope"] == "binding_eval" && row["expression"] == "local + 2" }
    assert bind_expr, "missing arithmetic binding.eval row"
    assert_equal 6, bind_expr["resolved_value"]

    bind_param = rows.find { |row| row["scope"] == "binding_eval" && row["expression"] == "x * 3" }
    assert bind_param, "missing parameterized binding.eval row"
    assert_equal ["x"], bind_param["captured_locals"]

    rows.each do |row|
      proof = row["_proof"]
      assert_includes proof, "instance_eval_string_reads_receiver_ivar"
      assert_includes proof, "instance_eval_block_captures_outer_local"
      assert_includes proof, "binding_eval_reads_captured_local"
      assert_includes proof, "theorem siteSemantics"
      check_proof_tokens(proof)
    end

    sandbox = Module.new
    sandbox.module_eval(INSTANCE_SOURCE)
    instance = sandbox::InstanceHierSample.new
    assert_equal 107, instance.string_eval
    assert_equal(-93, instance.string_self_eval)
    assert_equal 12, instance.block_eval
    assert_equal 17, instance.block_param_eval(10)
    assert_equal 9, instance.binding_eval
    assert_equal 6, instance.binding_expr_eval
    assert_equal 24, instance.binding_param_eval(8)
  end

  def test_multi_level_exception_hierarchy_dispatch_and_runtime
    rows = audit(RESCUE_SOURCE)
    assert_equal 3, rows.size
    rows.each { |row| assert_equal "proved", row["status"], row["reason"] || row["diagnostic"] }
    rows.each { |row| check_unknown_boundaries(row) }

    order = rows.find { |row| row["exception_classes"] == %w[NoMethodError NameError StandardError] }
    assert order, "missing ordered rescue row"
    assert_equal "rescue_hierarchy", order["scope"]
    assert_equal [], order["shadowed_clauses"]
    assert_equal false, order["shadowed"]
    assert_includes order["_proof"], "subclass_caught_by_superclass"
    assert_includes order["_proof"], "specific_rescue_precedes_superclass"
    assert_includes order["_proof"], "dispatch observedHandlers .noMethodError = some (11 : Int)"
    assert_includes order["_proof"], "dispatch observedHandlers .nameError = some (22 : Int)"
    assert_includes order["_proof"], "dispatch observedHandlers .standardError = some (33 : Int)"
    check_proof_tokens(order["_proof"])

    key_order = rows.find { |row| row["exception_classes"] == %w[IndexError StandardError] }
    assert key_order, "missing KeyError/IndexError order row"
    assert_equal [], key_order["shadowed_clauses"]
    assert_includes key_order["_proof"], "dispatch observedHandlers .keyError = some (44 : Int)"

    specific = rows.find { |row| row["exception_classes"] == %w[KeyError IndexError StandardError] }
    assert specific, "missing specific-before-superclass row"
    assert_equal [], specific["shadowed_clauses"]
    assert_includes specific["_proof"], "dispatch observedHandlers .keyError = some (66 : Int)"

    sandbox = Module.new
    sandbox.module_eval(RESCUE_SOURCE)
    instance = sandbox::RescueHierSample.new
    assert_equal 11, instance.classify(NoMethodError.new("missing method"))
    assert_equal 22, instance.classify(NameError.new("name"))
    assert_equal 33, instance.classify(RuntimeError.new("runtime"))
    assert_equal 33, instance.classify(ArgumentError.new("argument"))
    assert_equal 33, instance.classify(ZeroDivisionError.new("zero"))
    assert_equal 44, instance.key_order
    assert_equal 66, instance.specific_before_super(KeyError.new("missing"))
    assert_equal 77, instance.specific_before_super(IndexError.new("index"))
    assert_equal 88, instance.specific_before_super(RuntimeError.new("runtime"))
  end

  def test_shadowed_rescue_clauses_in_unexecuted_eval_branch
    rows = audit(SHADOWED_SOURCE)
    assert_equal 3, rows.size
    rows.each { |row| assert_equal "proved", row["status"], row["reason"] || row["diagnostic"] }
    rows.each { |row| check_unknown_boundaries(row) }

    dead = rows.find { |row| row["from_eval_string"] }
    assert dead, "missing rescue row inside unexecuted eval branch"
    assert_equal "unexecuted_eval_rescue_hierarchy", dead["scope"]
    assert_equal true, dead["unexecuted_branch"]
    assert_equal true, dead["shadowed"]
    assert_equal [1], dead["shadowed_clauses"]
    assert_equal %w[StandardError ZeroDivisionError], dead["exception_classes"]
    assert_equal 71, dead["resolved_value"]
    assert_includes dead["_proof"], "shadowed_rescue_clause_unreachable"
    assert_includes dead["_proof"], "theorem siteShadowedClause0"
    check_proof_tokens(dead["_proof"])

    direct = rows.find { |row| !row["from_eval_string"] && row["exception_classes"] == %w[StandardError ZeroDivisionError] }
    assert direct, "missing direct shadowed rescue row"
    assert_equal false, direct["unexecuted_branch"]
    assert_equal [1], direct["shadowed_clauses"]
    assert_equal 81, direct["resolved_value"]

    key = rows.find { |row| row["exception_classes"] == %w[StandardError KeyError IndexError] }
    assert key, "missing multi-level shadowed rescue row"
    assert_equal [1, 2], key["shadowed_clauses"]
    assert_equal 91, key["resolved_value"]
    assert_includes key["_proof"], "theorem siteShadowedClause1"

    sandbox = Module.new
    sandbox.module_eval(SHADOWED_SOURCE)
    assert_nil sandbox::ShadowedHierSample.install
    instance = sandbox::ShadowedHierSample.new
    assert_equal 81, instance.direct_shadowed
    assert_equal 91, instance.key_shadowed
    inline_result = sandbox.module_eval(
      "begin; raise ZeroDivisionError; rescue StandardError; 71; rescue ZeroDivisionError; 72; end"
    )
    assert_equal 71, inline_result
  end

  def test_fail_closed_unknown_negatives
    rows = audit(NEGATIVE_SOURCE)
    assert_equal 6, rows.size
    rows.each do |row|
      assert_equal "unknown", row["status"], row.inspect
      refute row["certificate"], "negative site must not have a certificate"
      check_unknown_boundaries(row)
    end

    dynamic = rows.select { |row| row["reason"] == "dynamic_string_argument" }
    assert_equal 4, dynamic.size
    custom = rows.find { |row| row["reason"] == "unsupported_exception_class" }
    assert custom, "custom exception class must be unknown"
    opaque = rows.find { |row| row["reason"] == "opaque_exception_message" }
    assert opaque, "e.message inspection must be unknown"
  end

  def test_cli_exit_codes_and_report_boundaries
    cli = File.expand_path("../tools/gen_eval_instance_hier.rb", __dir__)
    Dir.mktmpdir do |root|
      good = File.join(root, "good.rb")
      File.write(good, GOOD_CLI_SOURCE)
      out = File.join(root, "out")
      _, err, status = Open3.capture3(RbConfig.ruby, cli, good, out)
      assert status.success?, err
      report = JSON.parse(File.binread(File.join(out, "report.json")))
      assert_equal "unknown", report["whole_program"]
      assert_equal "unknown", report["unexecuted_branch_reachability"]
      assert_equal "unknown", report["arbitrary_eval_soundness"]
      assert_equal 2, report["sites"].size
      report["sites"].each do |site|
        assert_equal "proved", site["status"], site["reason"] || site["diagnostic"]
        check_unknown_boundaries(site)
        assert File.file?(File.join(out, site["certificate"]))
      end

      bad = File.join(root, "bad.rb")
      File.write(bad, "class Bad\n  def run(src)\n    instance_eval(src)\n  end\nend\n")
      out2 = File.join(root, "out2")
      _, _, status = Open3.capture3(RbConfig.ruby, cli, bad, out2)
      assert_equal 1, status.exitstatus
      report2 = JSON.parse(File.binread(File.join(out2, "report.json")))
      assert_equal "unknown", report2["whole_program"]
      assert_equal "unknown", report2["unexecuted_branch_reachability"]
      assert_equal "unknown", report2["arbitrary_eval_soundness"]
      assert_equal "unknown", report2["sites"].first["status"]
      assert_equal "dynamic_string_argument", report2["sites"].first["reason"]

      _, _, status = Open3.capture3(RbConfig.ruby, cli)
      assert_equal 2, status.exitstatus
      _, _, status = Open3.capture3(RbConfig.ruby, cli, good)
      assert_equal 2, status.exitstatus
      _, _, status = Open3.capture3(RbConfig.ruby, cli, File.join(root, "missing.rb"), File.join(root, "out3"))
      assert_equal 2, status.exitstatus
    end
  end

  def test_tampered_certificates_are_unknown
    Dir.mktmpdir do |dir|
      rows = RailsFormal::GenEvalInstanceHier.audit(TAMPER_SOURCE, "sample.rb", dir)
      assert_equal 2, rows.size
      rows.each { |row| assert_equal "proved", row["status"], row["reason"] || row["diagnostic"] }

      str_row = rows.find { |row| row["kind"] == "instance_eval" }
      proof = File.read(File.join(dir, str_row["certificate"]))
      target = "some ((iv0 + (2 : Int)))"
      assert_includes proof, target
      tampered = proof.sub(target, "some ((iv0 + (3 : Int)))")
      refute_equal proof, tampered
      result = RailsFormal::GenAudit.verify(dir, "tampered_instance_hier_expr.lean", tampered)
      assert_equal "unknown", result["status"]

      rescue_row = rows.find { |row| row["kind"] == "rescue" }
      rescue_proof = File.read(File.join(dir, rescue_row["certificate"]))
      rescue_target = "dispatch observedHandlers .noMethodError = some (1 : Int)"
      assert_includes rescue_proof, rescue_target
      rescue_tampered = rescue_proof.sub(rescue_target, "dispatch observedHandlers .noMethodError = some (99 : Int)")
      refute_equal rescue_proof, rescue_tampered
      result2 = RailsFormal::GenAudit.verify(dir, "tampered_instance_hier_rescue.lean", rescue_tampered)
      assert_equal "unknown", result2["status"]
    end
  end
end
