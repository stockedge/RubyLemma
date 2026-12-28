# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W92: 110 base CRuby 3.4.13 opcodes and their 110 trace_* mirrors
  # (220/220) under closed-world trace-free preconditions, plus live
  # TracePoint comparison showing pure observers preserve semantics while
  # mutating/raising hooks break bisimulation.
  module GenOpcodeTraceBisim
    module_function

    BASE_OPCODE_COUNT = 110
    TRACE_OPCODE_COUNT = 110
    TOTAL_OPCODE_COUNT = 220

    PROBE_PATH = "(gen_opcode_trace_bisim_probe.rb)"
    PROBE_INPUT = 6

    PROBE_SOURCE = <<~'RUBY'
      def run(n)
        i = 0
        while i < n
          @acc = @acc + i
          i = i + 1
        end
        @acc
      end
    RUBY

    TCB_ASSUMPTIONS = [
      "RubyVM::INSTRUCTION_NAMES",
      "TracePoint observer hooks",
      "closed-world trace-free base semantics"
    ].freeze

    UNKNOWN_BOUNDARIES = {
      "whole_cruby_compiler_correctness" => "unknown",
      "arbitrary_tracepoint_hooks" => "unknown",
      "dynamic_redefinition_absence" => "unknown"
    }.freeze

    class Unsupported < StandardError; end

    def opcode_bijection
      names = RubyVM::INSTRUCTION_NAMES.map(&:to_s)
      base = names.reject { |name| name.start_with?("trace_") }
      traces = names.select { |name| name.start_with?("trace_") }
      pairs = traces.map do |trace_name|
        [trace_name.delete_prefix("trace_"), trace_name]
      end.sort

      base_set = base.each_with_object({}) { |name, acc| acc[name] = true }
      trace_set = traces.each_with_object({}) { |name, acc| acc[name] = true }

      mismatches = pairs.reject { |stem, _| base_set[stem] }.map(&:last).sort
      missing = base.reject { |stem| trace_set["trace_#{stem}"] }.sort
      duplicates = names.tally.select { |_, count| count > 1 }.keys.sort
      duplicate_stems = pairs.map(&:first).tally.select { |_, count| count > 1 }.keys.sort
      covered_pairs = pairs.count do |stem, trace_name|
        base_set[stem] && trace_set[trace_name] && trace_name == "trace_#{stem}"
      end
      covered_count = covered_pairs * 2

      consistent =
        names.length == TOTAL_OPCODE_COUNT &&
        base.length == BASE_OPCODE_COUNT &&
        traces.length == TRACE_OPCODE_COUNT &&
        pairs.length == TRACE_OPCODE_COUNT &&
        covered_count == TOTAL_OPCODE_COUNT &&
        mismatches.empty? &&
        missing.empty? &&
        duplicates.empty? &&
        duplicate_stems.empty? &&
        base.uniq.length == BASE_OPCODE_COUNT &&
        traces.uniq.length == TRACE_OPCODE_COUNT &&
        base.all? { |name| trace_set["trace_#{name}"] } &&
        traces.all? { |name| base_set[name.delete_prefix("trace_")] }

      {
        "status" => consistent ? "checked" : "unknown",
        "bijection" => consistent,
        "runtime" => RUBY_DESCRIPTION,
        "base_count" => base.length,
        "trace_count" => traces.length,
        "total_count" => names.length,
        "expected_total_count" => TOTAL_OPCODE_COUNT,
        "paired_count" => covered_pairs,
        "covered_count" => covered_count,
        "coverage" => "#{covered_count}/#{TOTAL_OPCODE_COUNT}",
        "mismatch_count" => mismatches.length,
        "missing_count" => missing.length,
        "duplicate_count" => duplicates.length,
        "mismatches" => mismatches,
        "missing" => missing,
        "duplicates" => duplicates,
        "duplicate_stems" => duplicate_stems,
        "pairs" => pairs.map { |stem, trace_name| { "base" => stem, "trace" => trace_name } },
        "preconditions" => {
          "closed_world_opcode_catalog" => "220/220",
          "trace_free_base_semantics" => "required",
          "pure_observer_hook" => "required"
        },
        **UNKNOWN_BOUNDARIES
      }
    end

    def opcode_taxonomy
      opcode_bijection
    end

    def trace_bijection
      opcode_bijection
    end

    def build_probe
      klass = Class.new do
        def initialize
          @acc = 0
        end
      end
      klass.class_eval(PROBE_SOURCE, PROBE_PATH, 1)
      klass.new
    end

    def probe_state(object)
      {
        "acc" => object.instance_variable_get(:@acc),
        "ivars" => object.instance_variables.sort.to_h do |name|
          [name.to_s, object.instance_variable_get(name)]
        end
      }
    end

    def trace_with(tracepoint)
      tracepoint.enable
      begin
        yield
      ensure
        tracepoint.disable
      end
    end

    def tracepoint_runtime_verification
      baseline_object = build_probe
      baseline_result = baseline_object.run(PROBE_INPUT)
      baseline_state = probe_state(baseline_object)

      pure_object = build_probe
      events = []
      pure_tracepoint = TracePoint.new(:line, :call) do |tp|
        next unless tp.path == PROBE_PATH
        events << tp.event.to_s
      end
      pure_result = trace_with(pure_tracepoint) { pure_object.run(PROBE_INPUT) }
      pure_state = probe_state(pure_object)
      pure_same_return = pure_result == baseline_result
      pure_same_state = pure_state == baseline_state
      pure_bisimulation_preserved = pure_same_return && pure_same_state && !events.empty?

      mutating_object = build_probe
      mutating_tracepoint = TracePoint.new(:line) do |tp|
        next unless tp.path == PROBE_PATH
        current = mutating_object.instance_variable_get(:@acc)
        mutating_object.instance_variable_set(:@acc, current + 1)
      end
      mutating_result = trace_with(mutating_tracepoint) { mutating_object.run(PROBE_INPUT) }
      mutating_state = probe_state(mutating_object)
      mutation_diverged =
        mutating_result != baseline_result || mutating_state != baseline_state

      raising_object = build_probe
      raising_tracepoint = TracePoint.new(:line) do |tp|
        next unless tp.path == PROBE_PATH
        raise RuntimeError, "active TracePoint hook raised"
      end
      raising_raised = false
      raising_class = nil
      raising_message = nil
      raising_result = nil
      begin
        raising_result = trace_with(raising_tracepoint) { raising_object.run(PROBE_INPUT) }
      rescue StandardError => e
        raising_raised = true
        raising_class = e.class.name
        raising_message = e.message
      end
      raising_state = probe_state(raising_object)
      raising_breaks = raising_raised && raising_result.nil?

      runtime_checked =
        pure_bisimulation_preserved &&
        events.include?("line") &&
        events.include?("call") &&
        mutation_diverged &&
        raising_breaks

      {
        "status" => runtime_checked ? "checked" : "unknown",
        "runtime" => RUBY_DESCRIPTION,
        "baseline" => {
          "return_value" => baseline_result,
          "state" => baseline_state
        },
        "pure_observer" => {
          "tracepoint_events" => events,
          "observation_count" => events.length,
          "return_value" => pure_result,
          "state" => pure_state,
          "same_return_value" => pure_same_return,
          "same_state" => pure_same_state,
          "bisimulation_preserved" => pure_bisimulation_preserved
        },
        "mutating_hook" => {
          "return_value" => mutating_result,
          "state" => mutating_state,
          "baseline_return_value" => baseline_result,
          "baseline_state" => baseline_state,
          "diverged" => mutation_diverged
        },
        "raising_hook" => {
          "baseline_succeeded" => !baseline_result.nil?,
          "raised" => raising_raised,
          "exception_class" => raising_class,
          "exception_message" => raising_message,
          "return_value" => raising_result,
          "state" => raising_state,
          "aborted_where_base_succeeds" => raising_breaks
        },
        "counterexample" => {
          "mutation_breaks_bisimulation" => mutation_diverged,
          "raising_breaks_bisimulation" => raising_breaks,
          "observed" => mutation_diverged && raising_breaks
        },
        **UNKNOWN_BOUNDARIES
      }
    end

    def tracepoint_runtime
      tracepoint_runtime_verification
    end

    def runtime_verification
      tracepoint_runtime_verification
    end

    def lean_base_text
      File.read(File.expand_path("../../Rails/GenOpcodeTraceBisim.lean", __dir__),
                encoding: "UTF-8")
    end

    def certificate_text
      base = lean_base_text
      <<~LEAN
        #{base}

        namespace GenOpcodeTraceBisim

        theorem w92_generated_certificate :
            baseOpcodeCount = 110 ∧ traceOpcodeCount = 110 ∧
              totalOpcodeCount = 220 ∧
              baseOpcodeCount + traceOpcodeCount = totalOpcodeCount := by
          have _ := trace_bijection_110_to_110
          have _ := trace_nop_hook_step_bisimulation
          have _ := trace_program_preserves_base_semantics
          have _ := active_tracepoint_mutation_breaks_bisimulation
          have _ := active_tracepoint_raise_breaks_bisimulation
          have _ := trace_bisimulation_closed_under_composition
          exact ⟨rfl, rfl, rfl, rfl⟩

        end GenOpcodeTraceBisim
      LEAN
    end

    def verify_lean_certificate(output_dir,
                                filename: "gen_opcode_trace_bisim_certificate.lean")
      FileUtils.mkdir_p(output_dir)
      text = certificate_text
      checked = GenAudit.verify(output_dir, filename, text)
      checked.merge(
        "status" => checked["status"] == "proved" ? "proved" : "unknown",
        **UNKNOWN_BOUNDARIES
      )
    rescue StandardError => e
      {
        "status" => "unknown",
        "file" => filename,
        "reason" => "#{e.class}: #{e.message}",
        **UNKNOWN_BOUNDARIES
      }
    end

    def verify(output_dir = nil)
      dir = output_dir || Dir.mktmpdir("gen_opcode_trace_bisim")
      FileUtils.mkdir_p(dir)
      bijection = opcode_bijection
      runtime = tracepoint_runtime_verification
      certificate = verify_lean_certificate(dir)
      ok = bijection["status"] == "checked" &&
           runtime["status"] == "checked" &&
           certificate["status"] == "proved"
      {
        "status" => ok ? "proved" : "unknown",
        "tool" => "gen_opcode_trace_bisim",
        "runtime" => RUBY_DESCRIPTION,
        "coverage" => bijection["coverage"],
        "base_count" => bijection["base_count"],
        "trace_count" => bijection["trace_count"],
        "total_count" => bijection["total_count"],
        "covered_count" => bijection["covered_count"],
        "mismatch_count" => bijection["mismatch_count"],
        "missing_count" => bijection["missing_count"],
        "duplicate_count" => bijection["duplicate_count"],
        "opcode_bijection" => bijection,
        "tracepoint_runtime" => runtime,
        "certificate" => certificate,
        "tcb_assumptions" => TCB_ASSUMPTIONS.dup,
        **UNKNOWN_BOUNDARIES
      }
    end

    def run(argv)
      return 2 unless argv.length == 1 && !argv[0].to_s.empty?

      output_dir = argv[0]
      FileUtils.mkdir_p(output_dir)
      result = verify(output_dir)
      File.binwrite(File.join(output_dir, "report.json"), JSON.pretty_generate(result))
      puts JSON.generate(
        "status" => result["status"],
        "coverage" => result["coverage"],
        "base_count" => result["base_count"],
        "trace_count" => result["trace_count"],
        "total_count" => result["total_count"],
        "covered_count" => result["covered_count"],
        "bijection_status" => result.dig("opcode_bijection", "status"),
        "runtime_status" => result.dig("tracepoint_runtime", "status"),
        "certificate_status" => result.dig("certificate", "status"),
        "whole_cruby_compiler_correctness" => "unknown",
        "arbitrary_tracepoint_hooks" => "unknown",
        "dynamic_redefinition_absence" => "unknown"
      )
      result["status"] == "proved" ? 0 : 1
    rescue StandardError => e
      warn "#{e.class}: #{e.message}"
      1
    end
  end
end
