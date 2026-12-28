# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gen_opcode_deep"

class GenOpcodeDeepTest < Minitest::Test
  ALL_PATTERNS_SOURCE = <<~RUBY
    def closure1(x)
      y = 0
      1.times { y = x + 1 }
      y
    end

    def closure2(x)
      y = 1
      1.times { 1.times { y = x + y } }
      y
    end

    def ary_compound(x, y)
      a = [x, y]
      a[0] += 5
      a[0] + a[1]
    end

    def ary_set_value(x, y)
      a = [x, y]
      r = (a[0] = 9)
      r + a[0]
    end

    def hash_update(x, y)
      h = {"a" => x}
      h["b"] = y
      h["b"]
    end

    def kw_add(a:, b: a + 1)
      a + b
    end
  RUBY

  W80_OPCODES = %w[
    getlocal setlocal setlocal_WC_1 opt_aset opt_aset_with checkkeyword dupn setn
  ].freeze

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
    tax = RailsFormal::GenOpcodeDeep.opcode_taxonomy
    assert_equal "checked", tax["status"], tax.inspect
    assert_equal 220, tax["total_count"]
    assert_equal 110, tax["base_count"]
    assert_equal 110, tax["trace_count"]
    assert_equal 72, tax["verified_count"]
    assert_equal 72, tax["conditionally_verified"].length
    assert_equal 17, tax["expandable_pure_or_structured_unmodeled"].length
    assert_equal 21, tax["dynamic_vm_or_runtime_unmodeled"].length
    assert_equal 72 + 17 + 21, tax["base_count"]
    assert_empty tax["unclassified"]
    assert_empty tax["duplicates"]
    assert_empty tax["catalog_unknown"]
    assert_empty tax["trace_base_mismatches"]
    assert_empty tax["trace_base_missing"]
    W80_OPCODES.each do |op|
      assert_includes tax["conditionally_verified"], op
    end
    %w[getinstancevariable setinstancevariable nop branchnil opt_ary_freeze
       opt_hash_freeze duphash newhash opt_reverse expandarray].each do |op|
      assert_includes tax["conditionally_verified"], op
    end
  end

  def test_all_patterns_compile_prove_and_match_cruby_runtime
    opcodes = collect_opcodes(ALL_PATTERNS_SOURCE)
    W80_OPCODES.each do |op|
      assert_includes opcodes, op, "Expected CRuby 3.4.13 to emit #{op}, got: #{opcodes.sort.join(', ')}"
    end

    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeDeep.verify_source(ALL_PATTERNS_SOURCE, dir, path: "patterns.rb")
      assert_equal "unknown", res["whole_cruby_compiler_correctness"]
      assert_equal "unknown", res["dynamic_redefinition_absence"]
      assert_equal ["Prism.parse", "RubyVM::InstructionSequence#to_a", "unmodified core Ruby methods"],
                   res["tcb_assumptions"]
      assert_equal 6, res["methods"].size
      assert_equal "proved", res["status"], res.inspect
      res["methods"].each do |row|
        assert_equal "proved", row["status"], "Expected #{row['name']} proved: #{row.inspect}"
        assert File.file?(File.join(dir, row["certificate"]))
        assert_equal row["certificate_sha256"],
                     Digest::SHA256.hexdigest(File.binread(File.join(dir, row["certificate"])))
      end

      host = Class.new { class_eval(ALL_PATTERNS_SOURCE) }.new
      assert_equal 5, host.closure1(4)
      assert_equal 1, host.closure1(0)
      assert_equal 11, host.closure1(10)
      assert_equal 5, host.closure2(4)
      assert_equal 11, host.closure2(10)
      assert_equal 15, host.ary_compound(3, 7)
      assert_equal 15, host.ary_compound(0, 10)
      assert_equal 18, host.ary_set_value(3, 7)
      assert_equal 7, host.hash_update(3, 7)
      assert_equal 9, host.kw_add(a: 4)
      assert_equal 14, host.kw_add(a: 4, b: 10)
      assert_equal host.closure1(4), 4 + 1
      assert_equal host.closure2(4), 4 + 1
      assert_equal host.ary_compound(3, 7), (3 + 5) + 7
      assert_equal host.ary_set_value(3, 7), 9 + 9
      assert_equal host.kw_add(a: 4), 4 + (4 + 1)
      assert_equal host.kw_add(a: 4, b: 10), 4 + 10
    end
  end

  def test_unsupported_flag_tampering_and_lean_tampering_rejected
    unsupported_src = <<~RUBY
      def read_global(x)
        $g + x
      end
    RUBY
    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeDeep.verify_source(unsupported_src, dir, path: "bad.rb")
      assert_equal 1, res["methods"].size
      assert_equal "unknown", res["methods"].first["status"]
      assert_equal "unknown", res["whole_cruby_compiler_correctness"]
      assert_equal "unknown", res["dynamic_redefinition_absence"]
    end

    good_src = <<~RUBY
      def ary_compound(x, y)
        a = [x, y]
        a[0] += 5
        a[0] + a[1]
      end
    RUBY
    seq = RubyVM::InstructionSequence.compile(good_src).to_a
    method_seq = seq[13].find { |x| Array === x && x.first == :definemethod }[2]
    tampered_seq = Marshal.load(Marshal.dump(method_seq))
    aset = tampered_seq[13].find { |x| Array === x && x.first == :opt_aset }
    aset[1][:flag] = 0
    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeDeep.verify_source(
        good_src, dir, path: "tampered_flag.rb", yarv_overrides: {"ary_compound" => tampered_seq}
      )
      assert_equal "unknown", res["methods"].first["status"], res.inspect
      assert_match(/invalid_call_flag/, res["methods"].first["reason"].to_s)
      assert_equal "unknown", res["whole_cruby_compiler_correctness"]
    end

    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeDeep.verify_source(good_src, dir, path: "good.rb")
      assert_equal "proved", res["methods"].first["status"]
      cert_path = File.join(dir, res["methods"].first["certificate"])
      text = File.read(cert_path, encoding: "UTF-8")
      corrupted = text.sub("flag := 16", "flag := 0")
      refute_equal text, corrupted
      verdict = RailsFormal::GenAudit.verify(dir, "corrupted_deep.lean", corrupted)
      assert_equal "unknown", verdict["status"], verdict.inspect
    end
  end

  def test_cli_exit_codes_and_report_json
    tool = File.expand_path("../tools/gen_opcode_deep.rb", __dir__)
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
      assert_equal ["Prism.parse", "RubyVM::InstructionSequence#to_a", "unmodified core Ruby methods"],
                   report["tcb_assumptions"]
      assert_equal 72, report.dig("taxonomy", "verified_count")
      assert_equal "checked", report.dig("taxonomy", "status")
      assert_equal 6, report["methods"].length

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
