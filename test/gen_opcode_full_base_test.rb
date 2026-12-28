# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gen_opcode_full_base"

class GenOpcodeFullBaseTest < Minitest::Test
  ALL_SOURCE = <<~'RUBY'
    $g = 0

    class W91Path
      D = 99
    end

    class W91Consts
      X = 1
    end

    class W91Base
      @@c = 0
      CONST = 10

      def get_global
        $g
      end

      def set_global(v)
        $g = v
      end

      def get_cvar
        @@c
      end

      def set_cvar(v)
        @@c = v
      end

      def const_value
        CONST
      end

      def path_const
        ::W91Path::D
      end

      def defined_ivar
        defined?(@x)
      end

      def defined_const
        defined?(String)
      end

      def regex_once(x)
        /#{x}/o
      end

      def backref
        "a" =~ /a/
        $~
      end

      def flipflop(x)
        if (x..x)
          1
        else
          2
        end
      end

      def splat_kw(h, &b)
        kw_target(**h, &b)
      end

      def kw_target(a: 0, b: 0)
        a + b
      end

      def pat_splat(x)
        case x
        in [*a]
          a
        else
          []
        end
      end

      def pat_kw(x)
        case x
        in {a: Integer => a}
          a
        else
          0
        end
      end

      def instance_m
        7
      end

      def self.singleton_m
        8
      end
    end

    class W91SuperBase
      def greet(x)
        x + 1
      end
    end

    class W91SuperChild < W91SuperBase
      def greet(x)
        super
      end
    end

    class W91FwdBase
      def pair(a, b)
        a + b
      end
    end

    class W91FwdChild < W91FwdBase
      def pair(...)
        super(...)
      end
    end
  RUBY

  W91_OPCODES = %w[
    concatarray splatkw defineclass defined definedivar definemethod
    definesmethod getclassvariable getconstant getglobal getspecial
    invokebuiltin invokesuper invokesuperforward once opt_getconstant_path
    opt_invokebuiltin_delegate opt_invokebuiltin_delegate_leave
    putspecialobject setclassvariable setconstant setglobal setspecial
  ].freeze

  DIRECT_OPCODES = %w[
    concatarray splatkw invokebuiltin opt_invokebuiltin_delegate
    opt_invokebuiltin_delegate_leave
  ].freeze

  EXPECTED_LIVE_W91 = %w[
    defineclass defined definedivar definemethod definesmethod
    getclassvariable getglobal getspecial invokesuper invokesuperforward
    once opt_getconstant_path putspecialobject setclassvariable setconstant
    setglobal setspecial splatkw
  ].freeze

  def collect_opcodes(source)
    seq = RubyVM::InstructionSequence.compile(source).to_a
    seen = []
    walk = lambda do |node|
      return unless node.is_a?(Array)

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

  def assert_unknown_boundaries(result)
    assert_equal "unknown", result["whole_cruby_compiler_correctness"], result.inspect
    assert_equal "unknown", result["dynamic_redefinition_absence"], result.inspect
    assert_equal "unknown", result["open_world_c_extension_soundness"], result.inspect
  end

  def test_110_of_110_base_opcode_taxonomy_and_trace_bijection
    tax = RailsFormal::GenOpcodeFullBase.opcode_taxonomy
    assert_equal "checked", tax["status"], tax.inspect
    assert_equal 220, tax["total_count"]
    assert_equal 110, tax["base_count"]
    assert_equal 110, tax["trace_count"]
    assert_equal 110, tax["verified_base_count"]
    assert_equal 110, tax["verified_count"]
    assert_equal 110, tax["conditionally_verified"].length
    assert_equal 110, tax["trace_mirrors"].length
    assert_equal tax["trace_mirrors"].sort, tax["trace_mirrors"]
    assert_empty tax["expandable_pure_or_structured_unmodeled"]
    assert_empty tax["dynamic_vm_or_runtime_unmodeled"]
    assert_empty tax["unclassified"]
    assert_empty tax["duplicates"]
    assert_empty tax["catalog_unknown"]
    assert_empty tax["trace_base_mismatches"]
    assert_empty tax["trace_base_missing"]
    W91_OPCODES.each do |op|
      assert_includes tax["conditionally_verified"], op
    end
    assert_equal tax["conditionally_verified"], tax["conditionally_verified"].sort
    assert_equal 220, (tax["conditionally_verified"] + tax["trace_mirrors"]).uniq.length
  end

  def test_live_cruby_w91_opcodes_prove_and_differentially_execute
    live = collect_opcodes(ALL_SOURCE)
    EXPECTED_LIVE_W91.each do |op|
      assert_includes live, op, "Expected CRuby 3.4.13 to emit #{op}, got: #{live.sort.join(', ')}"
    end

    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeFullBase.verify_source(ALL_SOURCE, dir, path: "w91_all.rb")
      assert_equal "proved", res["status"], res.inspect
      assert_unknown_boundaries(res)
      assert_equal ["Prism.parse", "RubyVM::InstructionSequence#to_a", "unmodified core Ruby methods"],
                   res["tcb_assumptions"]
      assert_equal EXPECTED_LIVE_W91.sort, res["w91_opcodes"]
      assert_equal "proved", res.dig("source_certificate", "status"), res["source_certificate"].inspect
      assert File.file?(File.join(dir, res.dig("source_certificate", "file")))
      assert_equal res.dig("source_certificate", "sha256"),
                   Digest::SHA256.hexdigest(File.binread(File.join(dir, res.dig("source_certificate", "file"))))

      assert_equal 21, res["methods"].size
      res["methods"].each do |row|
        assert_equal "proved", row["status"], "Expected #{row['name']} proved: #{row.inspect}"
        path = File.join(dir, row["certificate"])
        assert File.file?(path), path
        assert_equal row["certificate_sha256"], Digest::SHA256.hexdigest(File.binread(path))
        reverified = RailsFormal::GenOpcodeFullBase.reverify_certificate(dir, row)
        assert_equal "proved", reverified["status"], "#{row['name']}: #{reverified.inspect}"
      end

      Object.class_eval(ALL_SOURCE)
      host = Object.const_get(:W91Base).new
      assert_equal 0, host.get_global
      assert_equal 42, host.set_global(42)
      assert_equal 42, host.get_global
      assert_equal 0, host.get_cvar
      assert_equal 7, host.set_cvar(7)
      assert_equal 7, host.get_cvar
      assert_equal 10, host.const_value
      assert_equal 99, host.path_const
      assert_nil host.defined_ivar
      host.instance_variable_set(:@x, 1)
      assert_equal "instance-variable", host.defined_ivar
      assert_equal "constant", host.defined_const
      assert_equal "a", host.regex_once("a").source
      assert_equal "a", host.regex_once("z").source
      match = host.backref
      assert_equal "a", match[0]
      assert_equal 1, host.flipflop(5)
      assert_equal 5, host.splat_kw({ a: 2, b: 3 })
      assert_equal [1, 2], host.pat_splat([1, 2])
      assert_equal [], host.pat_splat(7)
      assert_equal 9, host.pat_kw({ a: 9 })
      assert_equal 0, host.pat_kw({ b: 9 })
      assert_equal 7, host.instance_m
      assert_equal 8, Object.const_get(:W91Base).singleton_m
      assert_equal 5, Object.const_get(:W91SuperChild).new.greet(4)
      assert_equal 5, Object.const_get(:W91FwdChild).new.pair(2, 3)
    end
  end

  def test_direct_opcode_certificates_verified_by_gen_audit
    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeFullBase.verify_direct_opcodes(dir)
      assert_equal "proved", res["status"], res.inspect
      assert_unknown_boundaries(res)
      DIRECT_OPCODES.each do |op|
        entry = res.fetch("opcodes").fetch(op)
        assert_equal "proved", entry["status"], entry.inspect
        path = File.join(dir, entry["certificate"])
        assert File.file?(path), path
        assert_equal entry["certificate_sha256"], Digest::SHA256.hexdigest(File.binread(path))
        reverified = RailsFormal::GenOpcodeFullBase.verify_certificate(
          dir, entry["certificate"], expected_sha256: entry["certificate_sha256"],
          theorem: entry["theorem"]
        )
        assert_equal "proved", reverified["status"], reverified.inspect
      end
    end
  end

  def test_fail_closed_tampered_flags_open_world_and_lean_rejection
    good_src = <<~'RUBY'
      def plus_one(x)
        x + 1
      end
    RUBY
    compiled = RubyVM::InstructionSequence.compile(good_src)
    top = compiled.to_a
    method_seq = top[13].find { |x| x.is_a?(Array) && x[0] == :definemethod }[2]

    tampered_flag_zero = Marshal.load(Marshal.dump(method_seq))
    plus = tampered_flag_zero[13].find { |x| x.is_a?(Array) && x[0] == :opt_plus }
    refute_nil plus
    plus[1][:flag] = 0

    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeFullBase.verify_source(
        good_src, dir, path: "tampered_flag.rb", yarv_overrides: { "plus_one" => tampered_flag_zero }
      )
      assert_equal "unknown", res["status"], res.inspect
      assert_unknown_boundaries(res)
      assert_equal "unknown", res["methods"].first["status"], res.inspect
      assert_match(/invalid_call_flag/, res["methods"].first["reason"].to_s)
    end

    tampered_unknown_flag = Marshal.load(Marshal.dump(method_seq))
    plus2 = tampered_unknown_flag[13].find { |x| x.is_a?(Array) && x[0] == :opt_plus }
    plus2[1][:flag] = 0x4000
    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeFullBase.verify_source(
        good_src, dir, path: "tampered_unknown_flag.rb", yarv_overrides: { "plus_one" => tampered_unknown_flag }
      )
      assert_equal "unknown", res["status"], res.inspect
      assert_unknown_boundaries(res)
      assert_match(/flag/, res["methods"].first["reason"].to_s)
    end

    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeFullBase.verify_source(
        good_src, dir, path: "open_world.rb", yarv_overrides: { "plus_one" => { open_world: true } }
      )
      assert_equal "unknown", res["status"], res.inspect
      assert_unknown_boundaries(res)
      assert_match(/open_world/, res.inspect)
    end

    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeFullBase.verify_source(
        good_src, dir, path: "open_world_option.rb", open_world: true
      )
      assert_equal "unknown", res["status"], res.inspect
      assert_unknown_boundaries(res)
      assert_match(/open_world/, res["reason"].to_s)
    end

    Dir.mktmpdir do |dir|
      res = RailsFormal::GenOpcodeFullBase.verify_source(good_src, dir, path: "good.rb")
      assert_equal "proved", res["status"], res.inspect
      cert_path = File.join(dir, res["methods"].first["certificate"])
      text = File.read(cert_path, encoding: "UTF-8")
      corrupted = text.sub(
        "theorem translation0 : allClosed m0_ops = true := by decide",
        "theorem translation0 : allClosed m0_ops = false := by decide"
      )
      refute_equal text, corrupted
      verdict = RailsFormal::GenAudit.verify(dir, "corrupted_full_base.lean", corrupted)
      assert_equal "unknown", verdict["status"], verdict.inspect
      reverified = RailsFormal::GenOpcodeFullBase.verify_certificate(
        dir, res["methods"].first["certificate"], expected_sha256: "0" * 64,
        theorem: "translation0"
      )
      assert_equal "unknown", reverified["status"], reverified.inspect
    end
  end

  def test_cli_exit_codes_report_and_unknown_boundaries
    tool = File.expand_path("../tools/gen_opcode_full_base.rb", __dir__)
    out, err, status = Open3.capture3(RbConfig.ruby, tool, "--taxonomy")
    assert_equal 0, status.exitstatus, out + err
    tax = JSON.parse(out)
    assert_equal "checked", tax["status"]
    assert_equal 220, tax["total_count"]
    assert_equal 110, tax["base_count"]
    assert_equal 110, tax["trace_count"]
    assert_equal 110, tax["verified_base_count"]
    assert_equal 110, tax["verified_count"]
    assert_empty tax["expandable_pure_or_structured_unmodeled"]
    assert_empty tax["dynamic_vm_or_runtime_unmodeled"]
    assert_empty tax["unclassified"]
    assert_empty tax["duplicates"]

    Dir.mktmpdir do |dir|
      good_file = File.join(dir, "good.rb")
      File.binwrite(good_file, "$g = 0\ndef read_global\n  $g\nend\n")
      good_out = File.join(dir, "good_out")
      stdout, stderr, ok = Open3.capture3(RbConfig.ruby, tool, good_file, good_out)
      assert_equal 0, ok.exitstatus, stdout + stderr
      summary = JSON.parse(stdout)
      assert_equal "proved", summary["status"]
      report = JSON.parse(File.binread(File.join(good_out, "report.json")))
      assert_equal "proved", report["status"]
      assert_unknown_boundaries(report)
      assert_equal ["Prism.parse", "RubyVM::InstructionSequence#to_a", "unmodified core Ruby methods"],
                   report["tcb_assumptions"]
      assert_equal 110, report.dig("taxonomy", "verified_base_count")
      assert_equal 110, report.dig("taxonomy", "verified_count")
      assert_equal 110, report.dig("taxonomy", "base_count")
      assert_equal 110, report.dig("taxonomy", "trace_count")
      assert_equal 220, report.dig("taxonomy", "total_count")
      assert_equal "checked", report.dig("taxonomy", "status")
      refute_empty report["methods"]
      report["methods"].each do |row|
        assert_equal "proved", row["status"], row.inspect
        assert File.file?(File.join(good_out, row["certificate"]))
      end

      bad_file = File.join(dir, "bad.rb")
      File.binwrite(bad_file, "def broken(\n")
      _bad_out, _bad_err, bad_status = Open3.capture3(
        RbConfig.ruby, tool, bad_file, File.join(dir, "bad_out")
      )
      assert_equal 1, bad_status.exitstatus

      _no_out, _no_err, no_args = Open3.capture3(RbConfig.ruby, tool)
      assert_equal 2, no_args.exitstatus
      _miss_out, _miss_err, missing = Open3.capture3(
        RbConfig.ruby, tool, File.join(dir, "missing.rb"), File.join(dir, "miss_out")
      )
      assert_equal 2, missing.exitstatus
    end
  end
end
