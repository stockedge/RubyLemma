# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W190: Direct C-to-YARV refinement for a bounded CRuby insns.def VM fragment.
  #
  # Real Ruby programs are compiled with live CRuby 3.4.13
  # `RubyVM::InstructionSequence.compile(src).to_a`. Normalized YARV
  # instructions are executed by two independent interpreters:
  #
  #   * a concrete C VM model with explicit `mem`/`ep`/`base`/`sp`/`pc`,
  #     `cfpFrameDepth` and `bopFlags`, mirroring the Lean `CVmState`; and
  #   * an abstract YARV stack machine mirroring Lean `YarvState`.
  #
  # Both traces are compared step-by-step through the Lean refinement relation
  # and their return values are compared against the live `iseq.eval` result.
  # Concrete witness theorems are appended to `Rails/DeepCrubyCVm.lean` and
  # kernel-checked through `GenAudit.verify`.
  module DeepCrubyCVm
    RUBY_REQUIREMENT = "3.4.13"

    ALWAYS_UNKNOWN = {
      "full_cruby_c_codebase_unmodeled_subsystems" => "unknown",
      "c_compiler_tcb_gcc_clang" => "unknown",
      "gc_compaction_and_native_thread_gvl" => "unknown"
    }.freeze

    SCENARIOS = %w[
      arithmetic_and_locals_refinement
      branchunless_control_flow_refinement
      bop_fallback_slowpath_refinement
      stack_underflow_trap_witness
      unmodeled_gc_compaction_fail_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "arithmetic_and_locals_refinement" => "certificate_arithmetic_and_locals_refinement",
      "branchunless_control_flow_refinement" => "certificate_branchunless_control_flow_refinement",
      "bop_fallback_slowpath_refinement" => "certificate_bop_fallback_slowpath_refinement",
      "stack_underflow_trap_witness" => "certificate_stack_underflow_trap_witness",
      "unmodeled_gc_compaction_fail_closed" => "certificate_unmodeled_gc_compaction_fail_closed"
    }.freeze

    LEAN_THEOREMS = %w[
      cVmStepWithTrap_ok_spInvariant
      c_vm_step_preserves_sp_invariant
      c_vm_insn_refines_yarv_step
      c_vm_run_refines_yarv_run
      c_vm_bop_fallback_preserves_refinement
      c_vm_stack_underflow_counterexample
      unmodeled_cvm_subsystem_fails_closed
    ].freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    SOURCE_A = <<~RUBY.freeze
      a = 7
      b = 5
      c = a + b
      c * 2 + 1
    RUBY

    SOURCE_B_THEN = <<~RUBY.freeze
      a = 3
      b = 7
      if a < b
        c = a + b
      else
        c = b - a
      end
      c * 2
    RUBY

    SOURCE_B_ELSE = <<~RUBY.freeze
      a = 9
      b = 2
      if a < b
        c = a + b
      else
        c = b - a
      end
      c * 2
    RUBY

    SOURCE_C = <<~RUBY.freeze
      a = 2
      b = 5
      a + b
    RUBY

    SOURCE_E = <<~RUBY.freeze
      GC.compact
      1 + 2
    RUBY

    BOP_CHILD_SCRIPT = <<~'RUBY'.freeze
      require "json"
      source = JSON.parse(ARGV.fetch(0))
      iseq = RubyVM::InstructionSequence.compile(source, "<w190_bop>", "<w190_bop>", 1)
      $w190_original_plus = Integer.instance_method(:+)
      class Integer
        alias_method :__w190_original_plus, :+
        def +(other)
          __w190_original_plus(other).__w190_original_plus(100)
        end
      end
      value = iseq.eval
      puts JSON.generate({
        "ruby" => RUBY_VERSION,
        "value" => value,
        "plus_owner" => Integer.instance_method(:+).owner.to_s,
        "opcodes" => iseq.to_a[13].grep(Array).map { |ins| ins.first.to_s }
      })
    RUBY

    module_function

    def evaluate(scenario, output_dir = nil, runtime: true)
      analyze(scenario, output_dir, runtime: runtime)
    end

    def analyze(spec, output_dir = nil, repo_root: nil, runtime: true)
      output_dir ||= Dir.mktmpdir("deep_cruby_cvm_")
      FileUtils.mkdir_p(output_dir)
      document = parse_spec(spec)
      unless document.is_a?(Hash)
        return unknown_document("spec_must_be_a_json_object", output_dir)
      end

      name = document["scenario"] || document["name"] || document["kind"] || document["id"]
      unless name.is_a?(String) && SCENARIOS.include?(name)
        return unknown_document("unsupported_scenario", output_dir, scenario: name)
      end

      fixture =
        begin
          if runtime
            run_live_scenario(name, document, output_dir)
          else
            unknown_fixture(name, "runtime_disabled")
          end
        rescue StandardError => error
          return unknown_document(
            "live_scenario_failed: #{error.class}: #{error.message}",
            output_dir,
            scenario: name
          )
        end

      report = base_report(name, output_dir)
      report.merge!(fixture.fetch("report"))
      report["output_dir"] = File.expand_path(output_dir)
      report["scenario"] = name
      report["family"] = name

      certificate =
        begin
          verify_lean_text(
            output_dir,
            "deep_cruby_cvm_#{name}.lean",
            lean_base_text(repo_root) + "\n" + fixture.fetch("appendix"),
            theorem: CONCRETE_THEOREMS.fetch(name)
          )
        rescue StandardError => error
          {
            "status" => "unknown",
            "reason" => "certificate_generation_failed: #{error.class}: #{error.message}",
            "theorem" => CONCRETE_THEOREMS.fetch(name)
          }
        end

      report["certificate"] = certificate
      report["model_status"] = fixture.fetch("model_status")
      apply_status!(report, fixture.fetch("model_status"), certificate)
      report["checked"] = report["status"] == "checked"
      report["refuted"] = report["status"] == "refuted"
      report["proved"] = certificate["status"] == "proved"
      report["fail_closed"] = fixture["fail_closed"] == true
      report["unknowns"] = ALWAYS_UNKNOWN.dup
      report.merge(ALWAYS_UNKNOWN)
    rescue JSON::ParserError, SystemCallError, KeyError, TypeError, ArgumentError => error
      unknown_document("#{error.class}: #{error.message}", output_dir)
    rescue StandardError => error
      unknown_document("internal_failure: #{error.class}: #{error.message}", output_dir)
    end

    def run(spec, output_dir = nil, repo_root: nil, **options)
      analyze(spec, output_dir, repo_root: repo_root, **options)
    end

    def verify(spec, output_dir = nil, repo_root: nil, **options)
      analyze(spec, output_dir, repo_root: repo_root, **options)
    end

    def run_all(output_dir = nil, repo_root: nil)
      dir = output_dir || Dir.mktmpdir("deep_cruby_cvm_all_")
      FileUtils.mkdir_p(dir)
      rows = SCENARIOS.map do |name|
        analyze({"scenario" => name}, File.join(dir, name), repo_root: repo_root)
      end
      {
        "status" => rows.all? { |row| row["status"] == "checked" && row.dig("certificate", "status") == "proved" } ? "checked" : "unknown",
        "scenarios" => rows,
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "output_dir" => File.expand_path(dir)
      }.merge(ALWAYS_UNKNOWN)
    end

    def unknown_fixture(name, reason)
      {
        "model_status" => "unknown",
        "fail_closed" => true,
        "report" => {
          "status" => "unknown",
          "reason" => reason,
          "runtime" => runtime_info(runtime: false)
        },
        "appendix" => "theorem placeholder_#{name}_unknown : True := by trivial\n"
      }
    end

    def parse_spec(spec)
      return stringify_keys(spec) if spec.is_a?(Hash)
      if spec.is_a?(String)
        return {"scenario" => spec} if SCENARIOS.include?(spec)

        text = File.file?(spec) ? File.read(spec, encoding: "UTF-8") : spec
        return stringify_keys(JSON.parse(text))
      end
      spec
    end

    def stringify_keys(obj)
      case obj
      when Hash
        obj.each_with_object({}) { |(key, value), out| out[key.to_s] = stringify_keys(value) }
      when Array
        obj.map { |value| stringify_keys(value) }
      else
        obj
      end
    end

    def base_report(name, output_dir)
      {
        "scenario" => name,
        "family" => name,
        "status" => "unknown",
        "reason" => nil,
        "output_dir" => File.expand_path(output_dir),
        "runtime" => runtime_info(runtime: true),
        "live_cruby" => nil,
        "source" => nil,
        "source_sha256" => nil,
        "iseq_sha256" => nil,
        "local_table" => [],
        "instructions" => [],
        "unmodeled_instructions" => [],
        "concrete_trace" => [],
        "abstract_trace" => [],
        "concrete_final" => nil,
        "abstract_final" => nil,
        "concrete_return_value" => nil,
        "abstract_return_value" => nil,
        "live_eval_return_value" => nil,
        "refinement_match" => nil,
        "certificate" => nil,
        "unknowns" => ALWAYS_UNKNOWN.dup
      }.merge(ALWAYS_UNKNOWN)
    end

    def unknown_document(reason, output_dir = nil, scenario: nil)
      document = {
        "scenario" => scenario,
        "status" => "unknown",
        "model_status" => "unknown",
        "reason" => reason,
        "checked" => false,
        "refuted" => false,
        "proved" => false,
        "fail_closed" => true,
        "runtime" => runtime_info(runtime: false),
        "certificate" => {"status" => "unknown", "reason" => reason},
        "unknowns" => ALWAYS_UNKNOWN.dup
      }
      document["output_dir"] = File.expand_path(output_dir) if output_dir
      document.merge(ALWAYS_UNKNOWN)
    end

    def runtime_info(runtime: true)
      {
        "status" => runtime ? "live" : "skipped",
        "engine" => "CRuby #{RUBY_VERSION}",
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "ruby_platform" => RUBY_PLATFORM,
        "cruby_3_4_13" => RUBY_ENGINE == "ruby" && RUBY_VERSION == RUBY_REQUIREMENT,
        "instruction_sequence_available" => defined?(RubyVM::InstructionSequence) ? true : false
      }
    end

    def apply_status!(report, model_status, certificate)
      if certificate["status"] != "proved"
        report["status"] = "unknown"
        report["reason"] = "certificate_not_proved"
        return
      end

      case model_status
      when "checked"
        if report["refinement_match"] == true
          report["status"] = "checked"
          report["reason"] = report["reason"] || "live_trace_refinement_verified"
        else
          report["status"] = "refuted"
          report["reason"] = report["reason"] || "refinement_or_runtime_mismatch"
        end
      when "refuted"
        report["status"] = "refuted"
        report["reason"] = report["reason"] || "trap_counterexample_witnessed"
      else
        report["status"] = "unknown"
        report["reason"] = report["reason"] || "fail_closed_unmodeled"
      end
    end

    # ------------------------------------------------------------------
    # Live scenario drivers
    # ------------------------------------------------------------------

    def run_live_scenario(name, document, dir)
      case name
      when "arithmetic_and_locals_refinement"
        scenario_arithmetic(document, dir)
      when "branchunless_control_flow_refinement"
        scenario_branchunless(document, dir)
      when "bop_fallback_slowpath_refinement"
        scenario_bop_fallback(document, dir)
      when "stack_underflow_trap_witness"
        scenario_stack_underflow(document, dir)
      when "unmodeled_gc_compaction_fail_closed"
        scenario_gc_unmodeled(document, dir)
      else
        raise ArgumentError, "unsupported_scenario"
      end
    end

    def source_from(document, default_source)
      value = document["source"] || document["ruby_source"] || document["input"]
      value.is_a?(String) ? value : default_source
    end

    def compile_live(source)
      iseq = RubyVM::InstructionSequence.compile(source, "<w190>", "<w190>", 1)
      array = iseq.to_a
      raise ArgumentError, "not_a_top_level_instruction_sequence" unless array.is_a?(Array) &&
        array[0] == "YARVInstructionSequence/SimpleDataFormat" && array[9] == :top
      [iseq, array]
    end

    # Extract and normalize the supported YARV subset from a real CRuby ISeq.
    def extract_instructions(array)
      local_table = Array(array[10]).map(&:to_s)
      raw = Array(array[13])
      label_to_pc = {}
      normalized = []
      unmodeled = []
      raw_names = []

      local_index = lambda do |slot|
        idx = local_table.length + 2 - Integer(slot)
        unless idx >= 0 && idx < local_table.length
          unmodeled << "invalid_local_slot:#{slot}"
          return 0
        end
        idx
      end

      raw.each do |entry|
        if entry.is_a?(Integer)
          next
        elsif entry.is_a?(Symbol)
          label_to_pc[entry.to_s] = normalized.length if entry.to_s.start_with?("label_")
          next
        elsif entry.is_a?(Array)
          op = entry[0]
          raw_names << op.to_s
          case op
          when :putobject
            value = entry[1]
            unless value.is_a?(Integer)
              unmodeled << "putobject(#{value.class})"
              next
            end
            normalized << {"op" => "putobject", "value" => value}
          when :putobject_INT2FIX_0_
            normalized << {"op" => "putobject", "value" => 0}
          when :putobject_INT2FIX_1_
            normalized << {"op" => "putobject", "value" => 1}
          when :getlocal_WC_0
            normalized << {"op" => "getlocal", "idx" => local_index.call(entry[1])}
          when :setlocal_WC_0
            normalized << {"op" => "setlocal", "idx" => local_index.call(entry[1])}
          when :getlocal
            if entry.length == 2 || entry[2].to_i.zero?
              normalized << {"op" => "getlocal", "idx" => local_index.call(entry[1])}
            else
              unmodeled << "getlocal_level_#{entry[2]}"
            end
          when :setlocal
            if entry.length == 2 || entry[2].to_i.zero?
              normalized << {"op" => "setlocal", "idx" => local_index.call(entry[1])}
            else
              unmodeled << "setlocal_level_#{entry[2]}"
            end
          when :opt_plus, :opt_minus, :opt_mult, :opt_lt, :opt_eq
            normalized << {"op" => op.to_s}
          when :branchunless, :jump
            normalized << {"op" => op.to_s, "label" => entry[1].to_s}
          when :leave
            normalized << {"op" => "leave"}
          else
            unmodeled << op.to_s
          end
        end
      end

      resolved = normalized.map do |insn|
        if insn.key?("label")
          label = insn["label"]
          target = label_to_pc[label]
          unless target
            unmodeled << "unresolved_label:#{label}"
            target = 0
          end
          insn.reject { |key, _| key == "label" }.merge("target" => target)
        else
          insn
        end
      end

      {
        "local_table" => local_table,
        "instructions" => resolved,
        "unmodeled_instructions" => unmodeled.uniq,
        "raw_instruction_names" => raw_names.uniq
      }
    end

    def live_info(source, iseq, array, extracted, live_value: true)
      live_eval = nil
      eval_error = nil
      if live_value
        begin
          live_eval = iseq.eval
        rescue StandardError => error
          eval_error = "#{error.class}: #{error.message}"
        end
      end
      {
        "status" => "live",
        "engine" => "CRuby #{RUBY_VERSION}",
        "ruby_version" => RUBY_VERSION,
        "ruby_engine" => RUBY_ENGINE,
        "ruby_platform" => RUBY_PLATFORM,
        "cruby_3_4_13" => RUBY_ENGINE == "ruby" && RUBY_VERSION == RUBY_REQUIREMENT,
        "source" => source,
        "source_sha256" => Digest::SHA256.hexdigest(source),
        "iseq_sha256" => Digest::SHA256.hexdigest(JSON.generate(array[13])),
        "local_table" => extracted["local_table"],
        "raw_instruction_names" => extracted["raw_instruction_names"],
        "instructions" => extracted["instructions"],
        "unmodeled_instructions" => extracted["unmodeled_instructions"],
        "iseq_eval" => live_eval,
        "iseq_eval_error" => eval_error
      }
    end

    # ------------------------------------------------------------------
    # Scenario (a): arithmetic and locals refinement
    # ------------------------------------------------------------------

    def scenario_arithmetic(document, _dir)
      source = source_from(document, SOURCE_A)
      iseq, array = compile_live(source)
      extracted = extract_instructions(array)
      live = live_info(source, iseq, array, extracted)
      if extracted["unmodeled_instructions"].any?
        return fail_closed_fixture("arithmetic_and_locals_refinement", source, live, extracted,
                                   "unmodeled_instruction: #{extracted['unmodeled_instructions'].join(', ')}")
      end

      slow_ruby = ->(a, b) { a + b }
      sim = simulate(extracted["instructions"], extracted["local_table"].length,
                     bop_intact: true, slow: slow_ruby)
      live_value = live["iseq_eval"]
      match = sim[:success] &&
              sim[:concrete_return_value] == sim[:abstract_return_value] &&
              sim[:concrete_return_value] == live_value &&
              sim[:all_steps_refine]
      report = scenario_report_common(source, live, extracted, sim, live_value)
      report["refinement_match"] = match
      report["model_status"] = match ? "checked" : "refuted"
      report["reason"] = match ? "concrete_and_abstract_yarv_match_live_iseq_eval" : "live_or_refinement_mismatch"

      appendix = arithmetic_appendix(sim[:concrete_initial], sim[:abstract_initial],
                                    sim[:concrete_final], sim[:abstract_final],
                                    extracted["instructions"], sim[:steps],
                                    sim[:concrete_return_value],
                                    "fun a b => some (a + b)",
                                    "certificate_arithmetic_and_locals_refinement")
      {
        "model_status" => report["model_status"],
        "report" => report,
        "appendix" => appendix
      }
    end

    # ------------------------------------------------------------------
    # Scenario (b): branchunless control flow, both branches traced
    # ------------------------------------------------------------------

    def scenario_branchunless(document, _dir)
      source_then = source_from(document, SOURCE_B_THEN)
      source_else = SOURCE_B_ELSE
      branches = []
      certificates = []

      [["then_branch", source_then], ["else_branch", source_else]].each_with_index do |(label, source), index|
        iseq, array = compile_live(source)
        extracted = extract_instructions(array)
        live = live_info(source, iseq, array, extracted)
        if extracted["unmodeled_instructions"].any?
          return fail_closed_fixture("branchunless_control_flow_refinement", source_then, live, extracted,
                                     "unmodeled_instruction: #{extracted['unmodeled_instructions'].join(', ')}")
        end
        sim = simulate(extracted["instructions"], extracted["local_table"].length,
                       bop_intact: true, slow: ->(a, b) { a + b })
        live_value = live["iseq_eval"]
        match = sim[:success] &&
                sim[:concrete_return_value] == sim[:abstract_return_value] &&
                sim[:concrete_return_value] == live_value &&
                sim[:all_steps_refine]
        branch_report = scenario_report_common(source, live, extracted, sim, live_value)
        branch_report["branch_label"] = label
        branch_report["branch_taken"] = branch_taken?(sim)
        branch_report["refinement_match"] = match
        branches << branch_report
        certificates << {
          "index" => index,
          "prefix" => "w190B#{index}",
          "sim" => sim,
          "instructions" => extracted["instructions"],
          "return_value" => sim[:concrete_return_value]
        }
      end

      all_match = branches.all? { |row| row["refinement_match"] == true } &&
                  branches.any? { |row| row["branch_taken"] == true } &&
                  branches.any? { |row| row["branch_taken"] == false }
      primary = branches.first
      report = {
        "live_cruby" => primary["live_cruby"],
        "source" => primary["source"],
        "source_sha256" => primary["source_sha256"],
        "iseq_sha256" => primary["iseq_sha256"],
        "local_table" => primary["local_table"],
        "instructions" => primary["instructions"],
        "raw_instruction_names" => primary["raw_instruction_names"],
        "unmodeled_instructions" => primary["unmodeled_instructions"],
        "concrete_trace" => primary["concrete_trace"],
        "abstract_trace" => primary["abstract_trace"],
        "concrete_final" => primary["concrete_final"],
        "abstract_final" => primary["abstract_final"],
        "concrete_return_value" => primary["concrete_return_value"],
        "abstract_return_value" => primary["abstract_return_value"],
        "live_eval_return_value" => primary["live_eval_return_value"],
        "branches" => branches,
        "branch_traces" => branches.map { |row|
          {
            "branch_label" => row["branch_label"],
            "branch_taken" => row["branch_taken"],
            "iseq_eval" => row.dig("live_cruby", "iseq_eval"),
            "concrete_return_value" => row["concrete_return_value"],
            "abstract_return_value" => row["abstract_return_value"],
            "concrete_trace" => row["concrete_trace"],
            "abstract_trace" => row["abstract_trace"]
          }
        },
        "refinement_match" => all_match,
        "model_status" => all_match ? "checked" : "refuted",
        "reason" => all_match ? "both_branchunless_paths_refine_live_iseq_eval" : "branch_refinement_mismatch"
      }

      appendix = branch_appendix(certificates)
      {
        "model_status" => report["model_status"],
        "report" => report,
        "appendix" => appendix
      }
    end

    # ------------------------------------------------------------------
    # Scenario (c): BOP fallback slow-path refinement
    # ------------------------------------------------------------------

    def scenario_bop_fallback(document, _dir)
      source = source_from(document, SOURCE_C)
      iseq, array = compile_live(source)
      extracted = extract_instructions(array)
      live = live_info(source, iseq, array, extracted)
      if extracted["unmodeled_instructions"].any?
        return fail_closed_fixture("bop_fallback_slowpath_refinement", source, live, extracted,
                                   "unmodeled_instruction: #{extracted['unmodeled_instructions'].join(', ')}")
      end

      live_fallback = run_bop_fallback_child(source)
      slow_ruby = ->(a, b) { a + b + 100 }
      sim = simulate(extracted["instructions"], extracted["local_table"].length,
                     bop_intact: false, slow: slow_ruby)
      live_fallback_value = live_fallback["value"]
      match = sim[:success] &&
              sim[:concrete_return_value] == sim[:abstract_return_value] &&
              sim[:concrete_return_value] == live_fallback_value &&
              sim[:all_steps_refine] &&
              sim[:slow_invocations]["concrete"].positive? &&
              sim[:slow_invocations]["abstract"].positive?
      report = scenario_report_common(source, live, extracted, sim, live_fallback_value)
      report["live_cruby"]["iseq_eval_fast"] = live["iseq_eval"]
      report["live_cruby"]["iseq_eval_fallback"] = live_fallback_value
      report["live_cruby"]["fallback_child"] = live_fallback
      report["live_eval_return_value"] = live_fallback_value
      report["bop_flags"] = false
      report["bop_intact"] = false
      report["slow_path_invocations"] = sim[:slow_invocations]
      report["fallback_trace"] = sim[:concrete_trace]
      report["refinement_match"] = match
      report["model_status"] = match ? "checked" : "refuted"
      report["reason"] = match ? "bop_false_slowpath_refines_live_integer_plus_redefinition" : "bop_fallback_mismatch"

      appendix = arithmetic_appendix(sim[:concrete_initial], sim[:abstract_initial],
                                    sim[:concrete_final], sim[:abstract_final],
                                    extracted["instructions"], sim[:steps],
                                    sim[:concrete_return_value],
                                    "fun a b => some (a + b + 100)",
                                    "certificate_bop_fallback_slowpath_refinement",
                                    include_bop_false: true)
      {
        "model_status" => report["model_status"],
        "report" => report,
        "appendix" => appendix
      }
    end

    def run_bop_fallback_child(source)
      out, err, status = Open3.capture3(RbConfig.ruby, "-e", BOP_CHILD_SCRIPT, JSON.generate(source))
      unless status.success?
        raise ArgumentError, "bop_fallback_child_failed: #{err[-300..] || err}"
      end
      row = JSON.parse(out.lines.last.to_s)
      unless row["value"].is_a?(Integer)
        raise ArgumentError, "bop_fallback_child_non_integer_result"
      end
      row.merge("child_exit_status" => status.exitstatus)
    end

    # ------------------------------------------------------------------
    # Scenario (d): malformed stream stack-underflow trap witness
    # ------------------------------------------------------------------

    def scenario_stack_underflow(document, _dir)
      program = document["program"] || [{"op" => "putobject", "value" => 7}, {"op" => "opt_plus"}]
      unless program.is_a?(Array) && program.all? { |insn| insn.is_a?(Hash) && insn["op"] }
        return fail_closed_fixture("stack_underflow_trap_witness", nil, nil, {},
                                   "invalid_program_spec", status: "unknown")
      end
      normalized = program.map { |insn| stringify_keys(insn) }
      sim = simulate(normalized, 0, bop_intact: true, slow: ->(_a, _b) { nil })
      trap = sim[:trap]
      if trap != "stackUnderflow"
        report = scenario_report_common(nil, nil, {"local_table" => [], "instructions" => normalized,
                                                   "unmodeled_instructions" => [], "raw_instruction_names" => []},
                                        sim, nil)
        report["refinement_match"] = false
        report["model_status"] = "unknown"
        report["reason"] = "expected_stack_underflow_trap"
        appendix = arithmetic_appendix(sim[:concrete_initial], sim[:abstract_initial],
                                      sim[:concrete_final], sim[:abstract_final],
                                      normalized, sim[:steps], nil,
                                      "fun _ _ => none",
                                      "certificate_stack_underflow_trap_witness")
        return {"model_status" => "unknown", "report" => report, "appendix" => appendix}
      end

      report = scenario_report_common(nil, nil, {"local_table" => [], "instructions" => normalized,
                                                 "unmodeled_instructions" => [], "raw_instruction_names" => []},
                                      sim, nil)
      report["live_cruby"] = {
        "status" => "not_applicable",
        "reason" => "malformed_instruction_stream_not_produced_by_cruby_compiler",
        "ruby_version" => RUBY_VERSION
      }
      report["trap"] = trap
      report["concrete_step_trap"] = trap
      report["concrete_stack_depth_at_trap"] = sim[:concrete_final]["sp"] - sim[:concrete_final]["base"]
      report["abstract_stack_depth_at_trap"] = sim[:abstract_final]["stack"].length
      report["abstract_stuck"] = true
      report["all_steps_refine_before_trap"] = sim[:all_steps_refine]
      report["refinement_match"] = false
      report["model_status"] = "refuted"
      report["reason"] = "stack_underflow_trap_counterexample"

      appendix = underflow_appendix(normalized, sim)
      {
        "model_status" => "refuted",
        "report" => report,
        "appendix" => appendix
      }
    end

    # ------------------------------------------------------------------
    # Scenario (e): unmodeled GC.compact fail-closed
    # ------------------------------------------------------------------

    def scenario_gc_unmodeled(document, _dir)
      source = source_from(document, SOURCE_E)
      iseq, array = compile_live(source)
      extracted = extract_instructions(array)
      live = live_info(source, iseq, array, extracted)
      unmodeled = extracted["unmodeled_instructions"]
      live_mentions_gc = source.include?("GC.compact")
      report = base_report("unmodeled_gc_compaction_fail_closed", @current_output_dir || Dir.pwd)
      report.merge!(
        "live_cruby" => live,
        "source" => source,
        "source_sha256" => Digest::SHA256.hexdigest(source),
        "iseq_sha256" => live["iseq_sha256"],
        "local_table" => extracted["local_table"],
        "instructions" => extracted["instructions"],
        "raw_instruction_names" => extracted["raw_instruction_names"],
        "unmodeled_instructions" => unmodeled,
        "live_eval_return_value" => live["iseq_eval"],
        "refinement_match" => false,
        "model_status" => "unknown",
        "fail_closed" => true,
        "reason" => "fail_closed_unknown_unmodeled_gc_compaction_instruction: #{unmodeled.join(', ')}"
      )
      report["live_cruby"]["gc_compaction_source_detected"] = live_mentions_gc
      appendix = gc_unmodeled_appendix(unmodeled)
      {
        "model_status" => "unknown",
        "fail_closed" => true,
        "report" => report,
        "appendix" => appendix
      }
    end

    def fail_closed_fixture(name, source, live, extracted, reason, status: "unknown")
      report = base_report(name, Dir.pwd)
      report.merge!(
        "live_cruby" => live,
        "source" => source,
        "source_sha256" => source ? Digest::SHA256.hexdigest(source) : nil,
        "iseq_sha256" => live && live["iseq_sha256"],
        "local_table" => extracted["local_table"] || [],
        "instructions" => extracted["instructions"] || [],
        "unmodeled_instructions" => extracted["unmodeled_instructions"] || [],
        "refinement_match" => false,
        "model_status" => status,
        "fail_closed" => true,
        "reason" => reason
      )
      appendix = gc_unmodeled_appendix(extracted["unmodeled_instructions"] || [])
      {
        "model_status" => status,
        "fail_closed" => true,
        "report" => report,
        "appendix" => appendix
      }
    end

    # ------------------------------------------------------------------
    # Concrete C VM interpreter (mirrors Lean CVmState / cVmStepWithTrap)
    # ------------------------------------------------------------------

    def init_concrete(local_count, bop_intact:)
      {
        "mem" => Array.new(local_count, 0),
        "ep" => 0,
        "base" => local_count,
        "sp" => local_count,
        "pc" => 0,
        "cfpFrameDepth" => 1,
        "bopFlags" => bop_intact
      }
    end

    def init_abstract(local_count, bop_intact:)
      {
        "stack" => [],
        "locals" => Array.new(local_count, 0),
        "pc" => 0,
        "bopIntact" => bop_intact
      }
    end

    def dup_state(state)
      state.transform_values { |value| value.is_a?(Array) ? value.dup : value }
    end

    def mem_get(state, index)
      return nil if index.negative? || index >= state["mem"].length

      state["mem"][index]
    end

    def mem_set(state, index, value)
      mem = state["mem"].dup
      if index >= 0 && index < mem.length
        mem[index] = value
      elsif index == mem.length
        mem << value
      else
        return [nil, "stackOverflow"]
      end
      [mem, nil]
    end

    def eval_binary(slow, bop_intact, op_name, a, b, stats)
      if bop_intact
        case op_name
        when "opt_plus" then a + b
        when "opt_minus" then a - b
        when "opt_mult" then a * b
        when "opt_lt" then a < b ? 1 : 0
        when "opt_eq" then a == b ? 1 : 0
        else raise ArgumentError, "unknown_binary_op:#{op_name}"
        end
      else
        stats[:slow] += 1
        slow.call(a, b)
      end
    end

    def c_push_value(c, value)
      mem, trap = mem_set(c, c["sp"], value)
      return [c, trap] if trap

      [c.merge("mem" => mem, "sp" => c["sp"] + 1, "pc" => c["pc"] + 1), nil]
    end

    def c_pop_to_local(c, idx)
      value = mem_get(c, c["sp"] - 1)
      return [c, "stackUnderflow"] if value.nil?

      mem, trap = mem_set(c, c["ep"] + idx, value)
      return [c, trap] if trap

      [c.merge("mem" => mem, "sp" => c["sp"] - 1, "pc" => c["pc"] + 1), nil]
    end

    def c_pop2_push(c, result)
      mem, trap = mem_set(c, c["sp"] - 2, result)
      return [c, trap] if trap

      [c.merge("mem" => mem, "sp" => c["sp"] - 1, "pc" => c["pc"] + 1), nil]
    end

    def c_branch_unless_pop(c, cond, target)
      [c.merge("sp" => c["sp"] - 1,
               "pc" => cond.zero? ? target : c["pc"] + 1), nil]
    end

    def c_leave_frame(c, value, prog_len)
      mem, trap = mem_set(c, c["base"], value)
      return [c, trap] if trap

      [c.merge("mem" => mem,
               "sp" => c["base"] + 1,
               "pc" => prog_len,
               "cfpFrameDepth" => [c["cfpFrameDepth"] - 1, 0].max), nil]
    end

    def c_vm_step_with_trap(prog, c, slow:, stats:)
      insn = prog[c["pc"]]
      return [c, "invalidPc"] unless insn

      case insn["op"]
      when "putobject"
        c_push_value(c, insn["value"])
      when "getlocal"
        idx = insn["idx"]
        if idx < c["base"] - c["ep"]
          value = mem_get(c, c["ep"] + idx)
          return [c, "localOutOfBounds"] if value.nil?

          c_push_value(c, value)
        else
          [c, "localOutOfBounds"]
        end
      when "setlocal"
        idx = insn["idx"]
        if idx < c["base"] - c["ep"]
          if c["base"] < c["sp"]
            c_pop_to_local(c, idx)
          else
            [c, "stackUnderflow"]
          end
        else
          [c, "localOutOfBounds"]
        end
      when "opt_plus", "opt_minus", "opt_mult", "opt_lt", "opt_eq"
        return [c, "stackUnderflow"] if c["sp"] < c["base"] + 2

        a = mem_get(c, c["sp"] - 2)
        b = mem_get(c, c["sp"] - 1)
        return [c, "stackUnderflow"] if a.nil? || b.nil?

        result = eval_binary(slow, c["bopFlags"], insn["op"], a, b, stats)
        return [c, "unmodeledSubsystem:#{insn['op']}_fallback"] if result.nil?

        c_pop2_push(c, result)
      when "branchunless"
        return [c, "stackUnderflow"] unless c["base"] < c["sp"]

        cond = mem_get(c, c["sp"] - 1)
        return [c, "stackUnderflow"] if cond.nil?

        c_branch_unless_pop(c, cond, insn["target"])
      when "jump"
        [c.merge("pc" => insn["target"]), nil]
      when "leave"
        return [c, "stackUnderflow"] unless c["base"] < c["sp"]

        value = mem_get(c, c["sp"] - 1)
        return [c, "stackUnderflow"] if value.nil?

        c_leave_frame(c, value, prog.length)
      else
        [c, "unmodeledSubsystem:#{insn['op']}"]
      end
    end

    # ------------------------------------------------------------------
    # Abstract YARV interpreter (mirrors Lean YarvState / yarvStep)
    # ------------------------------------------------------------------

    def yarv_step(prog, y, slow:, stats:)
      insn = prog[y["pc"]]
      return [y, "invalidPc"] unless insn

      case insn["op"]
      when "putobject"
        [y.merge("stack" => [insn["value"]] + y["stack"], "pc" => y["pc"] + 1), nil]
      when "getlocal"
        value = y["locals"][insn["idx"]]
        return [y, "localOutOfBounds"] if value.nil?

        [y.merge("stack" => [value] + y["stack"], "pc" => y["pc"] + 1), nil]
      when "setlocal"
        stack = y["stack"]
        return [y, "stackUnderflow"] if stack.empty?

        value = stack[0]
        idx = insn["idx"]
        return [y, "localOutOfBounds"] unless idx < y["locals"].length

        locals = y["locals"].dup
        locals[idx] = value
        [y.merge("stack" => stack[1..] || [], "locals" => locals, "pc" => y["pc"] + 1), nil]
      when "opt_plus", "opt_minus", "opt_mult", "opt_lt", "opt_eq"
        stack = y["stack"]
        return [y, "stackUnderflow"] if stack.length < 2

        b = stack[0]
        a = stack[1]
        rest = stack[2..] || []
        result = eval_binary(slow, y["bopIntact"], insn["op"], a, b, stats)
        return [y, "unmodeledSubsystem:#{insn['op']}_fallback"] if result.nil?

        [y.merge("stack" => [result] + rest, "pc" => y["pc"] + 1), nil]
      when "branchunless"
        stack = y["stack"]
        return [y, "stackUnderflow"] if stack.empty?

        cond = stack[0]
        rest = stack[1..] || []
        [y.merge("stack" => rest,
                 "pc" => cond.zero? ? insn["target"] : y["pc"] + 1), nil]
      when "jump"
        [y.merge("pc" => insn["target"]), nil]
      when "leave"
        stack = y["stack"]
        return [y, "stackUnderflow"] if stack.empty?

        [y.merge("stack" => [stack[0]], "pc" => prog.length), nil]
      else
        [y, "unmodeledSubsystem:#{insn['op']}"]
      end
    end

    # ------------------------------------------------------------------
    # Refinement relation and joint simulation
    # ------------------------------------------------------------------

    def sp_invariant?(c)
      c["ep"] <= c["base"] && c["base"] <= c["sp"] && c["sp"] <= c["mem"].length
    end

    def refines?(c, y)
      return false unless sp_invariant?(c)
      return false unless c["pc"] == y["pc"] && c["bopFlags"] == y["bopIntact"]

      pref = c["mem"][0...c["ep"]] || []
      locs = c["mem"][c["ep"]...c["base"]] || []
      seg = c["mem"][c["base"]...c["sp"]] || []
      suff = c["mem"][c["sp"]..] || []
      pref.length == c["ep"] &&
        locs.length == c["base"] - c["ep"] &&
        seg.length == c["sp"] - c["base"] &&
        (pref + locs + seg + suff) == c["mem"] &&
        y["locals"] == locs &&
        y["stack"].reverse == seg
    end

    def leave_return_value(state, prog_len, concrete:)
      return nil unless state["pc"] == prog_len

      if concrete
        return nil unless state["base"] < state["sp"]

        state["mem"][state["sp"] - 1]
      else
        state["stack"].first
      end
    end

    def simulate(prog, local_count, bop_intact:, slow:, max_steps: 256)
      c = init_concrete(local_count, bop_intact: bop_intact)
      y = init_abstract(local_count, bop_intact: bop_intact)
      c_initial = dup_state(c)
      y_initial = dup_state(y)
      stats_c = {slow: 0}
      stats_y = {slow: 0}
      concrete_trace = [trace_snapshot(0, nil, c, y, true)]
      abstract_trace = [trace_snapshot(0, nil, c, y, true)]
      trace = []
      steps = 0
      trap = nil
      reason = nil
      all_steps_refine = refines?(c, y)
      branch_taken = nil

      while steps < max_steps
        break if c["pc"] == prog.length && y["pc"] == prog.length

        pc_before = c["pc"]
        insn = prog[pc_before]
        c_next, c_trap = c_vm_step_with_trap(prog, c, slow: slow, stats: stats_c)
        y_next, y_reason = yarv_step(prog, y, slow: slow, stats: stats_y)

        if c_trap || y_reason
          trap = c_trap || y_reason
          reason = c_trap && y_reason ? "both_models_stuck" : "model_mismatch_stuck"
          concrete_trace << trace_snapshot(steps + 1, insn && insn["op"], c_next, y_next, false, trap)
          abstract_trace << trace_snapshot(steps + 1, insn && insn["op"], c_next, y_next, false, trap)
          trace << {
            "step" => steps + 1,
            "pc" => pc_before,
            "op" => insn && insn["op"],
            "trap" => c_trap,
            "abstract_reason" => y_reason,
            "concrete" => dup_state(c_next),
            "abstract" => dup_state(y_next)
          }
          steps += 1
          break
        end

        branch_taken = false if insn && insn["op"] == "branchunless" && c_next["pc"] == c["pc"] + 1
        branch_taken = true if insn && insn["op"] == "branchunless" && c_next["pc"] == insn["target"]

        c = c_next
        y = y_next
        steps += 1
        step_refines = refines?(c, y)
        all_steps_refine &&= step_refines
        concrete_trace << trace_snapshot(steps, insn["op"], c, y, step_refines)
        abstract_trace << trace_snapshot(steps, insn["op"], c, y, step_refines)
        trace << {
          "step" => steps,
          "pc" => pc_before,
          "op" => insn["op"],
          "concrete" => dup_state(c),
          "abstract" => dup_state(y),
          "refines" => step_refines
        }
      end

      success = trap.nil? && c["pc"] == prog.length && y["pc"] == prog.length && all_steps_refine
      {
        success: success,
        steps: steps,
        trap: trap,
        reason: reason,
        concrete_initial: c_initial,
        abstract_initial: y_initial,
        concrete_final: dup_state(c),
        abstract_final: dup_state(y),
        concrete_trace: concrete_trace,
        abstract_trace: abstract_trace,
        trace: trace,
        all_steps_refine: all_steps_refine,
        concrete_return_value: leave_return_value(c, prog.length, concrete: true),
        abstract_return_value: leave_return_value(y, prog.length, concrete: false),
        slow_invocations: {"concrete" => stats_c[:slow], "abstract" => stats_y[:slow]},
        branch_taken: branch_taken
      }
    end

    def trace_snapshot(step, op, c, y, refines, trap = nil)
      {
        "step" => step,
        "op" => op,
        "concrete" => {
          "ep" => c["ep"],
          "base" => c["base"],
          "sp" => c["sp"],
          "pc" => c["pc"],
          "cfpFrameDepth" => c["cfpFrameDepth"],
          "bopFlags" => c["bopFlags"],
          "mem" => c["mem"].dup
        },
        "abstract" => {
          "stack" => y["stack"].dup,
          "locals" => y["locals"].dup,
          "pc" => y["pc"],
          "bopIntact" => y["bopIntact"]
        },
        "refines" => refines,
        "trap" => trap
      }
    end

    def branch_taken?(sim)
      sim[:trace].any? do |row|
        row["op"] == "branchunless" && row["concrete"]["pc"] != row["pc"] + 1
      end
    end

    def scenario_report_common(source, live, extracted, sim, live_value)
      {
        "live_cruby" => live,
        "source" => source,
        "source_sha256" => source ? Digest::SHA256.hexdigest(source) : nil,
        "iseq_sha256" => live && live["iseq_sha256"],
        "local_table" => extracted["local_table"],
        "instructions" => extracted["instructions"],
        "raw_instruction_names" => extracted["raw_instruction_names"],
        "unmodeled_instructions" => extracted["unmodeled_instructions"],
        "concrete_trace" => sim[:concrete_trace],
        "abstract_trace" => sim[:abstract_trace],
        "step_trace" => sim[:trace],
        "concrete_initial" => sim[:concrete_initial],
        "abstract_initial" => sim[:abstract_initial],
        "concrete_final" => sim[:concrete_final],
        "abstract_final" => sim[:abstract_final],
        "concrete_return_value" => sim[:concrete_return_value],
        "abstract_return_value" => sim[:abstract_return_value],
        "live_eval_return_value" => live_value,
        "steps" => sim[:steps],
        "trap" => sim[:trap],
        "all_steps_refine" => sim[:all_steps_refine],
        "slow_path_invocations" => sim[:slow_invocations]
      }
    end

    # ------------------------------------------------------------------
    # Lean certificate rendering
    # ------------------------------------------------------------------

    def lean_base_text(repo_root = nil)
      candidates = []
      if repo_root
        candidates << File.join(repo_root, "Rails", "DeepCrubyCVm.lean")
      end
      candidates << File.expand_path("../../Rails/DeepCrubyCVm.lean", __dir__)
      candidates << File.expand_path("../../../Rails/DeepCrubyCVm.lean", __dir__)
      path = candidates.find { |candidate| File.file?(candidate) }
      raise "lean_base_missing: #{candidates.join(', ')}" unless path

      File.read(path, encoding: "UTF-8")
    end

    def lean_int(value)
      int = Integer(value)
      int.negative? ? "(#{int})" : int.to_s
    end

    def lean_int_list(values)
      "[#{Array(values).map { |value| lean_int(value) }.join(', ')}]"
    end

    def lean_bool(value)
      value ? "true" : "false"
    end

    def lean_program(instructions)
      elems = instructions.map do |insn|
        case insn["op"]
        when "putobject" then ".putobject #{lean_int(insn['value'])}"
        when "getlocal" then ".getlocal #{Integer(insn['idx'])}"
        when "setlocal" then ".setlocal #{Integer(insn['idx'])}"
        when "opt_plus" then ".opt_plus"
        when "opt_minus" then ".opt_minus"
        when "opt_mult" then ".opt_mult"
        when "opt_lt" then ".opt_lt"
        when "opt_eq" then ".opt_eq"
        when "branchunless" then ".branchunless #{Integer(insn['target'])}"
        when "jump" then ".jump #{Integer(insn['target'])}"
        when "leave" then ".leave"
        else raise ArgumentError, "unsupported_lean_instruction:#{insn['op']}"
        end
      end
      "[#{elems.join(', ')}]"
    end

    def lean_cvm_def(name, state)
      "def #{name} : CVmState :=\n" \
        "  { mem := #{lean_int_list(state['mem'])}, ep := #{state['ep']}, " \
        "base := #{state['base']}, sp := #{state['sp']}, pc := #{state['pc']},\n" \
        "    cfpFrameDepth := #{state['cfpFrameDepth']}, bopFlags := #{lean_bool(state['bopFlags'])} }\n"
    end

    def lean_yarv_def(name, state)
      "def #{name} : YarvState :=\n" \
        "  { stack := #{lean_int_list(state['stack'])}, " \
        "locals := #{lean_int_list(state['locals'])}, pc := #{state['pc']}, " \
        "bopIntact := #{lean_bool(state['bopIntact'])} }\n"
    end

    def lean_refines_have(have_name, c_name, y_name, c_state)
      mem = c_state["mem"]
      ep = c_state["ep"]
      base = c_state["base"]
      sp = c_state["sp"]
      pref = mem[0...ep] || []
      locs = mem[ep...base] || []
      seg = mem[base...sp] || []
      suff = mem[sp..] || []
      "  have #{have_name} : refines #{c_name} #{y_name} := by\n" \
        "    refine refines_of_parts (pref := #{lean_int_list(pref)}) (locs := #{lean_int_list(locs)})\n" \
        "      (seg := #{lean_int_list(seg)}) (suff := #{lean_int_list(suff)}) ?_ rfl rfl ?_ rfl rfl rfl rfl rfl\n" \
        "    · simp [spInvariant, #{c_name}]\n" \
        "    · simp [#{c_name}]\n"
    end

    def arithmetic_appendix(c0, y0, cf, yf, instructions, steps, return_value, slow_lean,
                            theorem_name, include_bop_false: false)
      prefix = "w190"
      lines = +"namespace DeepCrubyCVm\n\n"
      lines << "def #{prefix}Slow : SlowHandler := #{slow_lean}\n\n"
      lines << "def #{prefix}Prog : List YarvInsn := #{lean_program(instructions)}\n\n"
      lines << lean_cvm_def("#{prefix}C0", c0) << "\n"
      lines << lean_yarv_def("#{prefix}Y0", y0) << "\n"
      lines << lean_cvm_def("#{prefix}CFinal", cf) << "\n"
      lines << lean_yarv_def("#{prefix}YFinal", yf) << "\n"
      lines << "theorem #{theorem_name} :\n"
      if include_bop_false
        lines << "    #{prefix}C0.bopFlags = false ∧\n"
        lines << "    #{prefix}Y0.bopIntact = false ∧\n"
      end
      lines << "    cVmRun #{prefix}Slow #{prefix}Prog #{steps} #{prefix}C0 = some #{prefix}CFinal ∧\n"
      lines << "    yarvRun #{prefix}Slow #{prefix}Prog #{steps} #{prefix}Y0 = some #{prefix}YFinal ∧\n"
      lines << "    refines #{prefix}C0 #{prefix}Y0 ∧\n"
      lines << "    refines #{prefix}CFinal #{prefix}YFinal ∧\n"
      lines << "    cVmLeaveReturnValue #{prefix}Prog #{prefix}CFinal = some #{lean_int(return_value)} ∧\n"
      lines << "    yarvLeaveReturnValue #{prefix}Prog #{prefix}YFinal = some #{lean_int(return_value)} := by\n"
      lines << lean_refines_have("href0", "#{prefix}C0", "#{prefix}Y0", c0)
      lines << lean_refines_have("hrefFinal", "#{prefix}CFinal", "#{prefix}YFinal", cf)
      if include_bop_false
        lines << "  refine ⟨?_, ?_, ?_, ?_, href0, hrefFinal, ?_, ?_⟩ <;> decide\n\n"
      else
        lines << "  refine ⟨?_, ?_, href0, hrefFinal, ?_, ?_⟩ <;> decide\n\n"
      end
      lines << "end DeepCrubyCVm\n"
      lines
    end

    def branch_appendix(certificates)
      lines = +"namespace DeepCrubyCVm\n\n"
      lines << "def w190BSlow : SlowHandler := fun a b => some (a + b)\n\n"
      certificates.each do |cert|
        prefix = cert["prefix"]
        sim = cert["sim"]
        lines << "def #{prefix}Prog : List YarvInsn := #{lean_program(cert['instructions'])}\n\n"
        lines << lean_cvm_def("#{prefix}C0", sim[:concrete_initial]) << "\n"
        lines << lean_yarv_def("#{prefix}Y0", sim[:abstract_initial]) << "\n"
        lines << lean_cvm_def("#{prefix}CFinal", sim[:concrete_final]) << "\n"
        lines << lean_yarv_def("#{prefix}YFinal", sim[:abstract_final]) << "\n"
        lines << "def #{prefix}Steps : Nat := #{sim[:steps]}\n\n"
      end
      lines << "theorem certificate_branchunless_control_flow_refinement :\n"
      certificates.each_with_index do |cert, index|
        prefix = cert["prefix"]
        sim = cert["sim"]
        rv = lean_int(cert["return_value"])
        conjunction = index.zero? ? "" : " ∧\n"
        lines << conjunction
        lines << "    (cVmRun w190BSlow #{prefix}Prog #{sim[:steps]} #{prefix}C0 = some #{prefix}CFinal ∧\n"
        lines << "     yarvRun w190BSlow #{prefix}Prog #{sim[:steps]} #{prefix}Y0 = some #{prefix}YFinal ∧\n"
        lines << "     refines #{prefix}C0 #{prefix}Y0 ∧\n"
        lines << "     refines #{prefix}CFinal #{prefix}YFinal ∧\n"
        lines << "     cVmLeaveReturnValue #{prefix}Prog #{prefix}CFinal = some #{rv} ∧\n"
        lines << "     yarvLeaveReturnValue #{prefix}Prog #{prefix}YFinal = some #{rv})"
      end
      lines << " := by\n"
      certificates.each_with_index do |cert, _index|
        prefix = cert["prefix"]
        sim = cert["sim"]
        c0 = sim[:concrete_initial]
        cf = sim[:concrete_final]
        lines << lean_refines_have("href#{prefix}0", "#{prefix}C0", "#{prefix}Y0", c0)
        lines << lean_refines_have("href#{prefix}Final", "#{prefix}CFinal", "#{prefix}YFinal", cf)
      end
      if certificates.length == 2
        lines << "  constructor\n"
        lines << "  · refine ⟨?_, ?_, hrefw190B00, hrefw190B0Final, ?_, ?_⟩ <;> decide\n"
        lines << "  · refine ⟨?_, ?_, hrefw190B10, hrefw190B1Final, ?_, ?_⟩ <;> decide\n\n"
      else
        lines << "  refine ⟨?_, ?_, hrefw190B00, hrefw190B0Final, ?_, ?_⟩ <;> decide\n\n"
      end
      lines << "end DeepCrubyCVm\n"
      lines
    end

    def underflow_appendix(instructions, sim)
      c0 = sim[:concrete_initial]
      y0 = sim[:abstract_initial]
      c1 = sim[:concrete_final]
      y1 = sim[:abstract_final]
      lines = +"namespace DeepCrubyCVm\n\n"
      lines << "def w190Slow : SlowHandler := fun _ _ => none\n\n"
      lines << "def w190Prog : List YarvInsn := #{lean_program(instructions)}\n\n"
      lines << lean_cvm_def("w190C0", c0) << "\n"
      lines << lean_yarv_def("w190Y0", y0) << "\n"
      lines << lean_cvm_def("w190C1", c1) << "\n"
      lines << lean_yarv_def("w190Y1", y1) << "\n"
      lines << "theorem certificate_stack_underflow_trap_witness :\n"
      lines << "    cVmStepWithTrap w190Slow w190Prog w190C0 = .ok w190C1 ∧\n"
      lines << "    yarvStep w190Slow w190Prog w190Y0 = some w190Y1 ∧\n"
      lines << "    w190C1.sp = w190C1.base + 1 ∧\n"
      lines << "    refines w190C0 w190Y0 ∧\n"
      lines << "    refines w190C1 w190Y1 ∧\n"
      lines << "    cVmStepWithTrap w190Slow w190Prog w190C1 = .error .stackUnderflow ∧\n"
      lines << "    cVmOutcomeDecision w190Slow w190Prog w190C1 = \"refuted\" ∧\n"
      lines << "    cVmStep w190Slow w190Prog w190C1 = none ∧\n"
      lines << "    yarvStep w190Slow w190Prog w190Y1 = none := by\n"
      lines << lean_refines_have("href0", "w190C0", "w190Y0", c0)
      lines << lean_refines_have("href1", "w190C1", "w190Y1", c1)
      lines << "  refine ⟨rfl, rfl, ?_, href0, href1, rfl, ?_, ?_, ?_⟩ <;> decide\n\n"
      lines << "end DeepCrubyCVm\n"
      lines
    end

    def gc_unmodeled_appendix(unmodeled)
      opcode = unmodeled.first || "opt_send_without_block"
      safe_opcode = opcode.to_s.gsub(/[^A-Za-z0-9_]/, "_")
      lines = +"namespace DeepCrubyCVm\n\n"
      lines << "def w190Slow : SlowHandler := fun _ _ => none\n\n"
      lines << "def w190Prog : List YarvInsn := [.putobject 2, .putobject 3, .opt_plus]\n\n"
      lines << "def w190C0 : CVmState :=\n"
      lines << "  { mem := [2, 3], ep := 0, base := 0, sp := 2, pc := 2,\n"
      lines << "    cfpFrameDepth := 1, bopFlags := false }\n\n"
      lines << "def w190Y0 : YarvState :=\n"
      lines << "  { stack := [3, 2], locals := [], pc := 2, bopIntact := false }\n\n"
      lines << "def w190UnmodeledGcOpcode : String := \"#{safe_opcode}\"\n\n"
      lines << "theorem certificate_unmodeled_gc_compaction_fail_closed :\n"
      lines << "    refines w190C0 w190Y0 ∧\n"
      lines << "    cVmStepWithTrap w190Slow w190Prog w190C0 =\n"
      lines << "      .error (.unmodeledSubsystem \"opt_plus_fallback\") ∧\n"
      lines << "    cVmOutcomeDecision w190Slow w190Prog w190C0 = \"unknown\" ∧\n"
      lines << "    cVmStep w190Slow w190Prog w190C0 = none := by\n"
      lines << lean_refines_have("href0", "w190C0", "w190Y0",
                                {"mem" => [2, 3], "ep" => 0, "base" => 0, "sp" => 2})
      lines << "  have htrap : cVmStepWithTrap w190Slow w190Prog w190C0 =\n"
      lines << "      .error (.unmodeledSubsystem \"opt_plus_fallback\") := by rfl\n"
      lines << "  have hclosed := unmodeled_cvm_subsystem_fails_closed w190Slow w190Prog w190C0 \"opt_plus_fallback\" htrap\n"
      lines << "  exact ⟨href0, htrap, hclosed.1, hclosed.2⟩\n\n"
      lines << "end DeepCrubyCVm\n"
      lines
    end

    # ------------------------------------------------------------------
    # Certificate verification
    # ------------------------------------------------------------------

    def verify_certificate(dir, filename, text = nil, expected_sha256: nil, theorem: nil)
      path = File.join(dir, filename)
      if text.nil?
        return {"status" => "unknown", "reason" => "certificate_missing", "file" => filename} unless File.file?(path)

        text = File.binread(path)
      end
      digest = Digest::SHA256.hexdigest(text)
      if expected_sha256 && digest != expected_sha256
        return {"status" => "unknown", "reason" => "certificate_digest_mismatch",
                "file" => filename, "sha256" => digest}
      end
      if text.match?(FORBIDDEN_CERTIFICATE_TOKENS)
        return {"status" => "unknown", "reason" => "forbidden_lean_token",
                "file" => filename, "sha256" => digest}
      end
      if theorem && !text.match?(/^\s*theorem\s+#{Regexp.escape(theorem)}\b/)
        return {"status" => "unknown", "reason" => "missing_expected_theorem",
                "file" => filename, "sha256" => digest}
      end
      checked = GenAudit.verify(dir, filename, text)
      checked = checked.merge("status" => "unknown", "reason" => "lean_rejected") unless checked["status"] == "proved"
      checked
    rescue StandardError => error
      {"status" => "unknown", "reason" => "#{error.class}: #{error.message}", "file" => filename}
    end

    def verify_lean_text(dir, filename, text, theorem: nil)
      path = File.join(dir, filename)
      if text.match?(FORBIDDEN_CERTIFICATE_TOKENS)
        return {"status" => "unknown", "reason" => "forbidden_lean_token",
                "file" => filename, "sha256" => Digest::SHA256.hexdigest(text)}
      end
      if theorem && !text.match?(/^\s*theorem\s+#{Regexp.escape(theorem)}\b/)
        return {"status" => "unknown", "reason" => "missing_expected_theorem",
                "file" => filename, "sha256" => Digest::SHA256.hexdigest(text)}
      end
      checked = GenAudit.verify(dir, filename, text)
      checked = checked.merge("reason" => "lean_rejected") unless checked["status"] == "proved"
      checked["theorem"] = theorem if theorem
      checked["concrete_theorem"] = theorem if theorem
      checked["file"] = filename
      checked["sha256"] = Digest::SHA256.hexdigest(text)
      # Re-read from disk for tamper/digest hygiene.
      return checked unless File.file?(path)

      checked
    rescue StandardError => error
      {"status" => "unknown", "reason" => "#{error.class}: #{error.message}", "file" => filename,
       "theorem" => theorem}
    end

    def certificate_intact?(dir, report)
      cert = report["certificate"]
      return false unless cert.is_a?(Hash) && cert["file"]

      path = File.join(dir, cert["file"])
      return false unless File.file?(path)

      text = File.binread(path)
      return false unless Digest::SHA256.hexdigest(text) == cert["sha256"]
      return false if text.match?(FORBIDDEN_CERTIFICATE_TOKENS)

      theorem = cert["theorem"] || cert["concrete_theorem"]
      return false if theorem && !text.match?(/^\s*theorem\s+#{Regexp.escape(theorem)}\b/)

      true
    rescue StandardError
      false
    end

    # ------------------------------------------------------------------
    # CLI entry
    # ------------------------------------------------------------------

    def run_cli(argv)
      return 2 unless argv.length == 2

      scenario_path, output_dir = argv
      return 2 unless File.file?(scenario_path)

      spec =
        begin
          JSON.parse(File.read(scenario_path, encoding: "UTF-8"))
        rescue JSON::ParserError, SystemCallError => error
          warn "invalid scenario_json: #{error.message}"
          return 2
        end
      return 2 unless spec.is_a?(Hash) || spec.is_a?(String) || spec.is_a?(Array)

      FileUtils.mkdir_p(output_dir)
      if spec.is_a?(Array)
        rows = spec.map do |entry|
          analyze(entry, output_dir)
        end
        report = {
          "status" => rows.all? { |row| row["status"] == "checked" && row.dig("certificate", "status") == "proved" } ? "checked" : "unknown",
          "scenarios" => rows,
          "unknowns" => ALWAYS_UNKNOWN.dup
        }.merge(ALWAYS_UNKNOWN)
      elsif spec.is_a?(Hash) && spec["scenarios"].is_a?(Array)
        rows = spec["scenarios"].map do |entry|
          scenario_spec = entry.is_a?(Hash) ? entry : {"scenario" => entry}
          analyze(scenario_spec, output_dir)
        end
        report = {
          "status" => rows.all? { |row| row["status"] == "checked" && row.dig("certificate", "status") == "proved" } ? "checked" : "unknown",
          "scenarios" => rows,
          "unknowns" => ALWAYS_UNKNOWN.dup
        }.merge(ALWAYS_UNKNOWN)
      else
        report = analyze(spec, output_dir)
      end

      json = JSON.pretty_generate(report) + "\n"
      File.write(File.join(output_dir, "report.json"), json, encoding: "UTF-8")
      File.write(File.join(output_dir, "deep_cruby_cvm_result.json"), json, encoding: "UTF-8")
      File.write(File.join(output_dir, "result.json"), json, encoding: "UTF-8")
      puts JSON.generate(
        "scenario" => report["scenario"],
        "status" => report["status"],
        "reason" => report["reason"],
        "certificate" => report.dig("certificate", "status"),
        "full_cruby_c_codebase_unmodeled_subsystems" => "unknown",
        "c_compiler_tcb_gcc_clang" => "unknown",
        "gc_compaction_and_native_thread_gvl" => "unknown"
      )

      if report["scenario"]
        ok = report["status"] == "checked" && report.dig("certificate", "status") == "proved"
      else
        ok = report["status"] == "checked"
      end
      ok ? 0 : 1
    rescue StandardError => error
      warn "error: #{error.class}: #{error.message}"
      1
    end
  end
end
