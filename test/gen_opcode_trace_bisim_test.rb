# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gen_opcode_trace_bisim"

class GenOpcodeTraceBisimTest < Minitest::Test
  REQUIRED_THEOREMS = %w[
    trace_bijection_110_to_110
    trace_nop_hook_step_bisimulation
    trace_program_preserves_base_semantics
    active_tracepoint_mutation_breaks_bisimulation
    active_tracepoint_raise_breaks_bisimulation
    trace_bisimulation_closed_under_composition
  ].freeze

  def test_full_220_opcode_bijection_and_trace_mirrors
    bij = RailsFormal::GenOpcodeTraceBisim.opcode_bijection
    assert_equal "checked", bij["status"], bij.inspect
    assert_equal true, bij["bijection"]
    assert_equal 220, bij["total_count"]
    assert_equal 220, bij["expected_total_count"]
    assert_equal 110, bij["base_count"]
    assert_equal 110, bij["trace_count"]
    assert_equal 110, bij["paired_count"]
    assert_equal 220, bij["covered_count"]
    assert_equal "220/220", bij["coverage"]
    assert_equal 0, bij["mismatch_count"]
    assert_equal 0, bij["missing_count"]
    assert_equal 0, bij["duplicate_count"]
    assert_empty bij["mismatches"]
    assert_empty bij["missing"]
    assert_empty bij["duplicates"]
    assert_empty bij["duplicate_stems"]
    assert_equal 110, bij["pairs"].length
    assert_equal "unknown", bij["whole_cruby_compiler_correctness"]
    assert_equal "unknown", bij["arbitrary_tracepoint_hooks"]
    assert_equal "unknown", bij["dynamic_redefinition_absence"]

    names = RubyVM::INSTRUCTION_NAMES
    base = names.reject { |name| name.start_with?("trace_") }
    traces = names.select { |name| name.start_with?("trace_") }
    assert_equal 220, names.length
    assert_equal 110, base.length
    assert_equal 110, traces.length
    traces.each do |trace_name|
      assert_includes base, trace_name.delete_prefix("trace_")
    end
    base.each do |base_name|
      assert_includes traces, "trace_#{base_name}"
    end
  end

  def test_live_tracepoint_pure_observer_and_mutating_raising_counterexamples
    runtime = RailsFormal::GenOpcodeTraceBisim.tracepoint_runtime_verification
    assert_equal "checked", runtime["status"], runtime.inspect
    assert_equal "unknown", runtime["whole_cruby_compiler_correctness"]
    assert_equal "unknown", runtime["arbitrary_tracepoint_hooks"]
    assert_equal "unknown", runtime["dynamic_redefinition_absence"]

    baseline = runtime["baseline"]
    pure = runtime["pure_observer"]
    assert_equal baseline["return_value"], pure["return_value"]
    assert_equal baseline["state"], pure["state"]
    assert_equal true, pure["same_return_value"]
    assert_equal true, pure["same_state"]
    assert_equal true, pure["bisimulation_preserved"]
    assert_operator pure["observation_count"], :>, 0
    assert_includes pure["tracepoint_events"].uniq, "line"
    assert_includes pure["tracepoint_events"].uniq, "call"

    mutating = runtime["mutating_hook"]
    assert_equal true, mutating["diverged"], mutating.inspect
    refute_equal mutating["baseline_return_value"], mutating["return_value"]
    refute_equal mutating["baseline_state"], mutating["state"]

    raising = runtime["raising_hook"]
    assert_equal true, raising["baseline_succeeded"]
    assert_equal true, raising["raised"]
    assert_equal "RuntimeError", raising["exception_class"]
    assert_match(/active TracePoint hook raised/, raising["exception_message"])
    assert_nil raising["return_value"]
    assert_equal true, raising["aborted_where_base_succeeds"]

    counterexample = runtime["counterexample"]
    assert_equal true, counterexample["observed"]
    assert_equal true, counterexample["mutation_breaks_bisimulation"]
    assert_equal true, counterexample["raising_breaks_bisimulation"]
  end

  def test_lean_certificate_verifies_all_six_theorems
    base_text = RailsFormal::GenOpcodeTraceBisim.lean_base_text
    refute_match(/\b(?:sorry|admit|axiom|native_decide)\b/, base_text)
    REQUIRED_THEOREMS.each do |theorem|
      assert_match(/^\s*theorem\s+#{Regexp.escape(theorem)}\b/m, base_text)
    end

    Dir.mktmpdir do |dir|
      cert = RailsFormal::GenOpcodeTraceBisim.verify_lean_certificate(dir)
      assert_equal "proved", cert["status"], cert.inspect
      assert_equal "unknown", cert["whole_cruby_compiler_correctness"]
      assert_equal "unknown", cert["arbitrary_tracepoint_hooks"]
      assert_equal "unknown", cert["dynamic_redefinition_absence"]

      path = File.join(dir, cert["file"])
      assert File.file?(path)
      text = File.binread(path)
      assert_equal Digest::SHA256.hexdigest(text), cert["sha256"]
      REQUIRED_THEOREMS.each do |theorem|
        assert_includes text, "theorem #{theorem}"
      end
      assert_includes text, "theorem w92_generated_certificate"
      refute_match(/\b(?:sorry|admit|axiom|native_decide)\b/, text)
    end
  end

  def test_cli_exit_codes_and_report_json
    tool = File.expand_path("../tools/gen_opcode_trace_bisim.rb", __dir__)
    Dir.mktmpdir do |dir|
      out_dir = File.join(dir, "out")
      out, err, status = Open3.capture3(RbConfig.ruby, tool, out_dir)
      assert_equal 0, status.exitstatus, out + err

      report = JSON.parse(File.binread(File.join(out_dir, "report.json")))
      assert_equal "proved", report["status"]
      assert_equal "220/220", report["coverage"]
      assert_equal 110, report["base_count"]
      assert_equal 110, report["trace_count"]
      assert_equal 220, report["total_count"]
      assert_equal 220, report["covered_count"]
      assert_equal 0, report["mismatch_count"]
      assert_equal 0, report["missing_count"]
      assert_equal 0, report["duplicate_count"]
      assert_equal "checked", report.dig("opcode_bijection", "status")
      assert_equal 220, report.dig("opcode_bijection", "covered_count")
      assert_equal "checked", report.dig("tracepoint_runtime", "status")
      assert_equal true, report.dig("tracepoint_runtime", "pure_observer", "bisimulation_preserved")
      assert_equal true, report.dig("tracepoint_runtime", "mutating_hook", "diverged")
      assert_equal true, report.dig("tracepoint_runtime", "raising_hook", "raised")
      assert_equal "proved", report.dig("certificate", "status")
      assert_equal "unknown", report["whole_cruby_compiler_correctness"]
      assert_equal "unknown", report["arbitrary_tracepoint_hooks"]
      assert_equal "unknown", report["dynamic_redefinition_absence"]

      cert_path = File.join(out_dir, report.dig("certificate", "file"))
      assert File.file?(cert_path)

      summary = JSON.parse(out)
      assert_equal "proved", summary["status"]
      assert_equal "220/220", summary["coverage"]
      assert_equal "checked", summary["bijection_status"]
      assert_equal "checked", summary["runtime_status"]
      assert_equal "proved", summary["certificate_status"]
      assert_equal "unknown", summary["whole_cruby_compiler_correctness"]
      assert_equal "unknown", summary["arbitrary_tracepoint_hooks"]
      assert_equal "unknown", summary["dynamic_redefinition_absence"]

      _out2, _err2, status2 = Open3.capture3(RbConfig.ruby, tool)
      assert_equal 2, status2.exitstatus

      _out3, _err3, status3 = Open3.capture3(RbConfig.ruby, tool, out_dir, "extra")
      assert_equal 2, status3.exitstatus
    end
  end
end
