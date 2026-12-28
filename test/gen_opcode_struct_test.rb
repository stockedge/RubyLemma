# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gen_opcode_struct"

class GenOpcodeStructTest < Minitest::Test
  ALL_PATTERNS_SOURCE = <<~RUBY
    def yield_plus(x)
      yield(x + 1)
    end

    def block_param_default(x, &b)
      b ||= proc { |v| v }
      b.call(x)
    end

    def block_param_get(x, &b)
      b
    end

    def break_val(x)
      1.times { break x + 1 }
    end

    def make_sym(x)
      :"k_\#{x}"
    end

    def match_lit(s)
      /abc/ =~ s
    end

    def match_dyn(p, s)
      /\#{p}/ =~ s
    end

    def case_splat(x, a)
      case x
      when *a
        1
      else
        0
      end
    end

    def pat_pair(x)
      case x
      in [a, b]
        a + b
      else
        0
      end
    end

    def kw_ary(h)
      [1, **h]
    end

    def fwd_add(...)
      fwd_target(...)
    end
  RUBY

  W85_OPCODES = %w[
    adjuststack checkmatch checktype getblockparam getblockparamproxy
    intern invokeblock opt_regexpmatch2 pushtoarraykwsplat putself send
    sendforward setblockparam throw toregexp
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
    tax = RailsFormal::GenOpcodeStruct.opcode_taxonomy
    assert_equal "checked", tax["status"], tax.inspect
    assert_equal 220, tax["total_count"]
    assert_equal 110, tax["base_count"]
    assert_equal 110, tax["trace_count"]
    assert_equal 87, tax["verified_count"]
    assert_equal 87, tax["conditionally_verified"].length
    assert_equal 2, tax["expandable_pure_or_structured_unmodeled"].length
    assert_equal 21, tax["dynamic_vm_or_runtime_unmodeled"].length
    assert_equal 87 + 2 + 21, tax["base_count"]
    assert_equal %w[concatarray splatkw], tax["expandable_pure_or_structured_unmodeled"]
    assert_empty tax["unclassified"]
    assert_empty tax["duplicates"]
    assert_empty tax["catalog_unknown"]
    assert_empty tax["trace_base_mismatches"]
    assert_empty tax["trace_base_missing"]
    W85_OPCODES.each do |op|
      assert_includes tax["conditionally_verified"], op
    end
  end

  def test_all_patterns_compile_prove_and_match_cruby_runtime
    opcodes = collect_opcodes(ALL_PATTERNS_SOURCE)
    W85_OPCODES.each do |op|
      assert_includes opcodes, op, "Expected CRuby 3.4.13 to emit #{op}, got: #{opcodes.sort.join(', ')}"
    end

    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeStruct.verify_source(ALL_PATTERNS_SOURCE, dir, path: "patterns.rb")
      assert_equal "unknown", res["whole_cruby_compiler_correctness"]
      assert_equal "unknown", res["dynamic_redefinition_absence"]
      assert_equal ["Prism.parse", "RubyVM::InstructionSequence#to_a", "unmodified core Ruby methods"],
                   res["tcb_assumptions"]
      assert_equal 11, res["methods"].size
      assert_equal "proved", res["status"], res["methods"].map { |r| [r["name"], r["reason"], r["diagnostic"]] }.inspect
      res["methods"].each do |row|
        assert_equal "proved", row["status"], "Expected #{row['name']} proved: #{row.inspect}"
        assert File.file?(File.join(dir, row["certificate"]))
        assert_equal row["certificate_sha256"],
                     Digest::SHA256.hexdigest(File.binread(File.join(dir, row["certificate"])))
        assert_equal "proved",
                     RailsFormal::GenOpcodeStruct.reverify_certificate(dir, row)["status"]
      end

      host_class = Class.new do
        class_eval(ALL_PATTERNS_SOURCE)
        def fwd_target(a, b)
          a + b
        end
      end
      host = host_class.new
      assert_equal 12, host.yield_plus(5) { |v| v * 2 }
      assert_equal 7, host.block_param_default(7)
      assert_equal 10, host.block_param_default(7) { |v| v + 3 }
      assert_instance_of Proc, host.block_param_get(1) { |v| v }
      assert_equal 10, host.break_val(9)
      assert_equal :k_ok, host.make_sym("ok")
      assert_equal 2, host.match_lit("xxabcyy")
      assert_nil host.match_lit("zzz")
      assert_equal 2, host.match_dyn("ab", "zzab")
      assert_equal 1, host.case_splat(3, [1, 3, 5])
      assert_equal 0, host.case_splat(4, [1, 3, 5])
      assert_equal 10, host.pat_pair([4, 6])
      assert_equal 0, host.pat_pair([4])
      assert_equal 0, host.pat_pair(99)
      assert_equal [1], host.kw_ary({})
      assert_equal [1, {a: 2}], host.kw_ary({a: 2})
      assert_equal 7, host.fwd_add(3, 4)
    end
  end

  def test_unsupported_flag_tampering_and_lean_tampering_rejected
    unsupported_src = <<~RUBY
      def read_global(x)
        $g + x
      end
    RUBY
    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeStruct.verify_source(unsupported_src, dir, path: "bad.rb")
      assert_equal 1, res["methods"].size
      assert_equal "unknown", res["methods"].first["status"]
      assert_equal "unknown", res["whole_cruby_compiler_correctness"]
      assert_equal "unknown", res["dynamic_redefinition_absence"]
    end

    good_src = <<~RUBY
      def yield_plus(x)
        yield(x + 1)
      end
    RUBY
    seq = RubyVM::InstructionSequence.compile(good_src).to_a
    method_seq = seq[13].find { |x| Array === x && x.first == :definemethod }[2]
    tampered_seq = Marshal.load(Marshal.dump(method_seq))
    plus = tampered_seq[13].find { |x| Array === x && x.first == :opt_plus }
    plus[1][:flag] = 0
    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeStruct.verify_source(
        good_src, dir, path: "tampered_flag.rb", yarv_overrides: {"yield_plus" => tampered_seq}
      )
      assert_equal "unknown", res["methods"].first["status"], res.inspect
      assert_match(/invalid_call_flag/, res["methods"].first["reason"].to_s)
      assert_equal "unknown", res["whole_cruby_compiler_correctness"]
    end

    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeStruct.verify_source(good_src, dir, path: "good.rb")
      assert_equal "proved", res["methods"].first["status"], res.inspect
      cert_path = File.join(dir, res["methods"].first["certificate"])
      text = File.read(cert_path, encoding: "UTF-8")
      corrupted = text.sub("flag := 16", "flag := 0")
      refute_equal text, corrupted
      verdict = RailsFormal::GenAudit.verify(dir, "corrupted_struct.lean", corrupted)
      assert_equal "unknown", verdict["status"], verdict.inspect
      reverified = RailsFormal::GenOpcodeStruct.verify_certificate(
        dir, res["methods"].first["certificate"], expected_sha256: "0" * 64,
        theorem: "translation0"
      )
      assert_equal "unknown", reverified["status"], reverified.inspect
    end
  end

  def test_cli_exit_codes_and_report_json
    tool = File.expand_path("../tools/gen_opcode_struct.rb", __dir__)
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
      assert_equal 87, report.dig("taxonomy", "verified_count")
      assert_equal 110, report.dig("taxonomy", "base_count")
      assert_equal 110, report.dig("taxonomy", "trace_count")
      assert_equal "checked", report.dig("taxonomy", "status")
      assert_equal 11, report["methods"].length
      report["methods"].each do |row|
        assert File.file?(File.join(good_out, row["certificate"]))
      end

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
