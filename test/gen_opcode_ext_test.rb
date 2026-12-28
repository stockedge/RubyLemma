# frozen_string_literal: true
require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gen_opcode_ext"

class GenOpcodeExtTest < Minitest::Test
  ALL_PATTERNS_SOURCE = <<~RUBY
    def safe_abs(x)
      x&.abs
    end

    def safe_succ(x)
      x&.succ
    end

    def frozen_ary(i)
      [10, 20, 30].freeze[i]
    end

    def frozen_hash(x)
      {a: 1, b: 2}.freeze[:a] == x
    end

    def lit_hash(x)
      {a: 7, b: 9}[:b] == x
    end

    def dyn_hash(x, y)
      {a: x, b: 2}[:a] == y
    end

    def rotate_three(a, b, c)
      a, b, c = c, a, b
      [a, b, c]
    end

    def expand_pair(xs)
      a, b = xs
      [a, b]
    end

    def nop_add(x)
      begin
        x + 5
      rescue
        0
      end
    end
  RUBY

  def collect_opcodes(source)
    seq = RubyVM::InstructionSequence.compile(source).to_a
    seen = []
    walk = lambda do |node|
      return unless Array === node
      if node.first == "YARVInstructionSequence/SimpleDataFormat"
        node[13].grep(Array).each { |ins| seen << ins.first.to_s }
        walk.call(node[12])
        walk.call(node[13])
      else
        node.each { |child| walk.call(child) }
      end
    end
    walk.call(seq)
    seen.uniq
  end

  def test_full_220_opcode_taxonomy_partition_and_trace_bijection
    tax = RailsFormal::GenOpcodeExt.opcode_taxonomy
    assert_equal "checked", tax["status"], tax.inspect
    assert_equal 220, tax["total_count"]
    assert_equal 110, tax["base_count"]
    assert_equal 110, tax["trace_count"]
    assert_equal 62, tax["verified_count"]
    assert_empty tax["unclassified"]
    assert_empty tax["duplicates"]
    assert_empty tax["catalog_unknown"]
    assert_empty tax["trace_base_mismatches"]
    assert_empty tax["trace_base_missing"]
    %w[nop branchnil opt_ary_freeze opt_hash_freeze duphash newhash opt_reverse expandarray].each do |op|
      assert_includes tax["conditionally_verified"], op
    end
  end

  def test_all_eight_extended_opcodes_compile_prove_and_match_cruby_runtime
    opcodes = collect_opcodes(ALL_PATTERNS_SOURCE)
    %w[branchnil opt_ary_freeze opt_hash_freeze duphash newhash opt_reverse expandarray nop].each do |op|
      assert_includes opcodes, op, "Expected CRuby 3.4.13 to emit #{op}, got: #{opcodes.sort.join(', ')}"
    end

    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeExt.verify_source(ALL_PATTERNS_SOURCE, dir, path: "patterns.rb")
      assert_equal "unknown", res["whole_cruby_compiler_correctness"]
      assert_equal "unknown", res["dynamic_redefinition_absence"]
      assert_equal %w[Prism.parse RubyVM::InstructionSequence#to_a] + ["unmodified core Ruby methods"],
                   res["tcb_assumptions"]
      assert_equal 9, res["methods"].size
      res["methods"].each do |row|
        assert_equal "proved", row["status"], "Expected #{row['name']} proved: #{row.inspect}"
        assert File.file?(File.join(dir, row["certificate"]))
      end

      # Differential runtime execution against CRuby 3.4.13
      host = Class.new { class_eval(ALL_PATTERNS_SOURCE) }.new
      assert_nil host.safe_abs(nil)
      assert_equal 7, host.safe_abs(-7)
      assert_equal 0, host.safe_abs(0)
      assert_nil host.safe_succ(nil)
      assert_equal 10, host.safe_succ(9)

      assert_equal 10, host.frozen_ary(0)
      assert_equal 30, host.frozen_ary(-1)
      assert_equal 10, host.frozen_ary(-3)
      assert_nil host.frozen_ary(5)
      assert_nil host.frozen_ary(-4)

      assert_equal true, host.frozen_hash(1)
      assert_equal false, host.frozen_hash(2)
      assert_equal true, host.lit_hash(9)
      assert_equal false, host.lit_hash(7)
      assert_equal true, host.dyn_hash(42, 42)
      assert_equal false, host.dyn_hash(42, 41)

      assert_equal [30, 10, 20], host.rotate_three(10, 20, 30)
      assert_equal [1, 2], host.expand_pair([1, 2, 3])
      assert_equal [9, nil], host.expand_pair([9])
      assert_equal [nil, nil], host.expand_pair([])
      assert_equal 12, host.nop_add(7)
    end
  end

  def test_unsupported_opcodes_flag_tampering_and_lean_tampering_rejected
    unsupported_src = <<~RUBY
      def read_global(x)
        $global_val + x
      end
    RUBY
    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeExt.verify_source(unsupported_src, dir, path: "bad.rb")
      assert_equal 1, res["methods"].size
      assert_equal "unknown", res["methods"].first["status"]
      assert_equal "unknown", res["whole_cruby_compiler_correctness"]
      assert_equal "unknown", res["dynamic_redefinition_absence"]
    end

    # Bad call flag (flag: 16 -> 0) must be rejected fail-closed
    good_src = "def frozen_ary(i)\n  [1, 2, 3].freeze[i]\nend\n"
    seq = RubyVM::InstructionSequence.compile(good_src).to_a
    method_seq = seq[13].find { |x| Array === x && x.first == :definemethod }[2]
    tampered_seq = Marshal.load(Marshal.dump(method_seq))
    freeze_ins = tampered_seq[13].find { |x| Array === x && x.first == :opt_ary_freeze }
    freeze_ins[2][:flag] = 0
    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeExt.verify_source(
        good_src, dir, path: "tampered_flag.rb",
        yarv_overrides: {"frozen_ary" => tampered_seq}
      )
      assert_equal "unknown", res["methods"].first["status"], res.inspect
    end

    # Tampering generated Lean certificate must be rejected by Lean kernel
    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeExt.verify_source(good_src, dir, path: "good.rb")
      assert_equal "proved", res["methods"].first["status"]
      cert_path = File.join(dir, res["methods"].first["certificate"])
      text = File.read(cert_path, encoding: "UTF-8")
      corrupted = text.sub("flag := 16", "flag := 0")
      refute_equal text, corrupted
      verdict = RailsFormal::GenAudit.verify(dir, "corrupted_ext.lean", corrupted)
      assert_equal "unknown", verdict["status"], verdict.inspect
    end
  end

  def test_cli_exit_codes_and_report_json
    tool = File.expand_path("../tools/gen_opcode_ext.rb", __dir__)
    Dir.mktmpdir do |dir|
      good_file = File.join(dir, "good.rb")
      File.binwrite(good_file, ALL_PATTERNS_SOURCE)
      good_out = File.join(dir, "good_out")
      out, err, status = Open3.capture3(RbConfig.ruby, tool, good_file, good_out)
      assert_equal 0, status.exitstatus, out + err
      report = JSON.parse(File.binread(File.join(good_out, "report.json")))
      assert_equal "proved", report["status"]
      assert_equal "unknown", report["whole_cruby_compiler_correctness"]
      assert_equal "unknown", report["dynamic_redefinition_absence"]
      assert_equal 62, report.dig("taxonomy", "verified_count")

      bad_file = File.join(dir, "bad.rb")
      File.binwrite(bad_file, "def f(x)\n  $g + x\nend\n")
      bad_out = File.join(dir, "bad_out")
      _out2, _err2, status2 = Open3.capture3(RbConfig.ruby, tool, bad_file, bad_out)
      assert_equal 1, status2.exitstatus

      _out3, _err3, status3 = Open3.capture3(RbConfig.ruby, tool)
      assert_equal 2, status3.exitstatus
    end
  end
end
