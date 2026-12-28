# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require_relative "gen_audit"

module RailsFormal
  # W195: Extended CRuby C VM refinement for multi-frame calls, arrays and
  # strings, exception-table unwind, and block closures.
  #
  # Real Ruby programs are compiled with live CRuby 3.4.13
  # `RubyVM::InstructionSequence.compile(src).to_a`.  Extracted YARV
  # instructions are executed by two independent interpreters:
  #
  #   * a concrete C VM model with explicit cfp frames (`base`/`ep`/`stack`/
  #     `pc`, exception tables, pending exception and block closures); and
  #   * an abstract YARV frame machine mirroring the Lean `AState`.
  #
  # Both traces are checked against the Lean refinement relation at every
  # step, final values are compared with live `iseq.eval`, and concrete Lean
  # certificate theorems appended to `Rails/DeepCrubyCVmExt.lean` are
  # verified through `GenAudit.verify`.
  module DeepCrubyCVmExt
    RUBY_REQUIREMENT = "3.4.13"

    ALWAYS_UNKNOWN = {
      "full_cruby_c_codebase_unmodeled_subsystems" => "unknown",
      "c_compiler_tcb_gcc_clang" => "unknown",
      "native_thread_gvl_and_gc_compaction" => "unknown"
    }.freeze

    SCENARIOS = %w[
      multi_frame_method_call_refinement
      array_and_string_insns_refinement
      rescue_ensure_exception_unwind_refinement
      block_yield_closure_refinement
      stack_overflow_or_fiber_fail_closed
    ].freeze

    CONCRETE_THEOREMS = SCENARIOS.to_h do |name|
      [name, "certificate_#{name}"]
    end.freeze

    LEAN_THEOREMS = %w[
      multi_frame_call_leave_refines_cfp_stack
      array_and_string_insns_refine_yarv
      exception_table_rescue_and_ensure_unwind_refines
      block_closure_invokeblock_refines_captured_env
      uncaught_exception_or_frame_overflow_counterexample
      unmodeled_cvm_ext_subsystem_fails_closed
    ].freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    SOURCE_CALL = <<~RUBY.freeze
      def helper(x)
        x + 5
      end
      helper(10) + 5
    RUBY

    SOURCE_ARRAY_STRING = <<~RUBY.freeze
      x = 10
      a = [x, x + 10, x + 20]
      len = a.length
      p = "lean"
      q = "-"
      r = "ruby"
      "\#{p}\#{q}\#{r}\#{len}"
    RUBY

    SOURCE_EXC = <<~RUBY.freeze
      def risky
        raise "boom"
      end
      begin
        risky
      rescue
        7
      ensure
        9
      end
    RUBY

    SOURCE_BLOCK = <<~RUBY.freeze
      def apply(x)
        yield(x) + 1
      end
      offset = 10
      apply(5) { |v| v + offset }
    RUBY

    SOURCE_STACK_OVERFLOW = <<~RUBY.freeze
      def rec
        rec
      end
      rec
    RUBY

    SOURCE_FIBER = <<~RUBY.freeze
      f = Fiber.new do
        1 + 2
      end
      f.resume
    RUBY

    DEFAULT_SOURCES = {
      "multi_frame_method_call_refinement" => SOURCE_CALL,
      "array_and_string_insns_refinement" => SOURCE_ARRAY_STRING,
      "rescue_ensure_exception_unwind_refinement" => SOURCE_EXC,
      "block_yield_closure_refinement" => SOURCE_BLOCK,
      "stack_overflow_or_fiber_fail_closed" => SOURCE_STACK_OVERFLOW
    }.freeze

    DEFAULT_MAX_DEPTHS = {
      "multi_frame_method_call_refinement" => 8,
      "array_and_string_insns_refinement" => 8,
      "rescue_ensure_exception_unwind_refinement" => 8,
      "block_yield_closure_refinement" => 8,
      "stack_overflow_or_fiber_fail_closed" => 2
    }.freeze

    module_function

    # ------------------------------------------------------------------
    # Public API
    # ------------------------------------------------------------------

    def evaluate(scenario, output_dir = nil, runtime: true)
      analyze(scenario, output_dir, runtime: runtime)
    end

    def analyze(spec, output_dir = nil, repo_root: nil, runtime: true)
      output_dir ||= Dir.mktmpdir("deep_cruby_cvm_ext_")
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
            "deep_cruby_cvm_ext_#{name}.lean",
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
      dir = output_dir || Dir.mktmpdir("deep_cruby_cvm_ext_all_")
      FileUtils.mkdir_p(dir)
      rows = SCENARIOS.map do |name|
        analyze({"scenario" => name}, File.join(dir, name), repo_root: repo_root)
      end
      all_ok = rows.all? { |row| row["certificate"]["status"] == "proved" } &&
               rows.all? { |row| %w[checked refuted unknown].include?(row["status"]) }
      {
        "status" => all_ok ? "checked" : "unknown",
        "scenarios" => rows,
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "output_dir" => File.expand_path(dir)
      }.merge(ALWAYS_UNKNOWN)
    end

    # ------------------------------------------------------------------
    # Scenario drivers
    # ------------------------------------------------------------------

    def run_live_scenario(name, document, dir)
      case name
      when "stack_overflow_or_fiber_fail_closed"
        scenario_stack_overflow_or_fiber(document, dir)
      else
        scenario_modeled(name, document, dir)
      end
    end

    def source_from(document, default_source)
      value = document["source"] || document["ruby_source"] || document["input"]
      value.is_a?(String) ? value : default_source
    end

    def scenario_modeled(name, document, _dir)
      source = source_from(document, DEFAULT_SOURCES.fetch(name))
      max_depth = Integer(document["max_cfp_depth"] || DEFAULT_MAX_DEPTHS.fetch(name))
      iseq, array = compile_live(source)
      extracted = extract_program(array)
      live = live_info(source, iseq, array, extracted)

      if extracted["unmodeled_instructions"].any?
        return unmodeled_fixture(name, source, live, extracted, "unmodeled_cvm_ext",
                                 reason_prefix: "fail_closed_unknown_unmodeled_instruction")
      end

      resolve_captured_closures(extracted, max_depth)
      sim = simulate(extracted["instructions"], extracted["methods"], extracted["blocks"],
                     extracted["exc_table"], max_depth,
                     local_count: extracted["local_table"].length)

      live_value = live["iseq_eval"]
      match = sim[:success] &&
              sim[:concrete_return_value] == sim[:abstract_return_value] &&
              sim[:concrete_return_value] == live_value &&
              sim[:all_steps_refine]
      report = scenario_report_common(name, source, live, extracted, sim, live_value, max_depth)
      report["methods"] = extracted["methods"].map { |entry| entry["mid"] }
      report["method_codes"] = extracted["methods"]
      report["blocks"] = extracted["blocks"]
      report["block_closures"] = block_closures(extracted["instructions"])
      report["catch_table"] = extracted["exc_table"]
      report["refinement_match"] = match
      report["model_status"] = match ? "checked" : "refuted"
      report["reason"] = match ? "live_trace_refinement_verified" : "live_or_refinement_mismatch"
      report["trap"] = sim[:trap]

      appendix = success_appendix(CONCRETE_THEOREMS.fetch(name), sim)
      {
        "model_status" => report["model_status"],
        "report" => report,
        "appendix" => appendix
      }
    end

    def scenario_stack_overflow_or_fiber(document, _dir)
      declared_source = document["source"] || document["ruby_source"] || document["input"]
      mode = (document["mode"] || document["variant"] || document["case"]).to_s
      fiber = mode.match?(/fiber/i) ||
              (declared_source.is_a?(String) && declared_source.include?("Fiber"))
      source = source_from(document, fiber ? SOURCE_FIBER : SOURCE_STACK_OVERFLOW)
      return scenario_fiber(source) if fiber

      iseq, array = compile_live(source)
      extracted = extract_program(array)
      live = live_info(source, iseq, array, extracted)

      if extracted["unmodeled_instructions"].any?
        return unmodeled_fixture("stack_overflow_or_fiber_fail_closed", source, live, extracted,
                                 "fiber_c_stack_switch",
                                 reason_prefix: "fail_closed_unknown_unmodeled_fiber_c_stack_switch")
      end

      max_depth = Integer(document["max_cfp_depth"] || 2)
      resolve_captured_closures(extracted, max_depth)
      sim = simulate(extracted["instructions"], extracted["methods"], extracted["blocks"],
                     extracted["exc_table"], max_depth,
                     local_count: extracted["local_table"].length)
      trap = sim[:trap]
      live_overflow = live["stack_overflow"] == true
      refuted = trap == "stackLevelTooDeep" && live_overflow && sim[:all_steps_refine]

      report = scenario_report_common("stack_overflow_or_fiber_fail_closed", source, live,
                                      extracted, sim, live["iseq_eval"], max_depth)
      report["model_status"] = refuted ? "refuted" : "unknown"
      report["reason"] = refuted ? "stack_overflow_trap_counterexample" : "expected_stack_overflow_trap"
      report["refinement_match"] = false
      report["trace"] = "stack_overflow_witness"
      report["trap"] = trap
      report["abstract_stuck"] = trap == "stackLevelTooDeep"
      report["live_stack_overflow"] = live_overflow
      report["concrete_stack_depth_at_trap"] = sim[:concrete_before_trap] ? sim[:concrete_before_trap]["cfp"].length : nil
      report["abstract_stack_depth_at_trap"] = sim[:abstract_before_trap] ? sim[:abstract_before_trap]["frames"].length : nil

      appendix = if refuted
        stack_overflow_appendix(CONCRETE_THEOREMS.fetch("stack_overflow_or_fiber_fail_closed"), sim)
      else
        unmodeled_appendix(CONCRETE_THEOREMS.fetch("stack_overflow_or_fiber_fail_closed"),
                           "fiber_c_stack_switch", ["stackOverflow"])
      end
      {
        "model_status" => report["model_status"],
        "report" => report,
        "appendix" => appendix
      }
    end

    def scenario_fiber(source)
      iseq, array = compile_live(source)
      extracted = extract_program(array)
      live = live_info(source, iseq, array, extracted)
      # A Fiber.new execution crosses the native C stack, which is outside the
      # modeled fragment: fail closed with the Lean theorem that proves every
      # unmodeled subsystem and subsystem name returns .unknown.
      report = scenario_report_common("stack_overflow_or_fiber_fail_closed", source, live,
                                      extracted, empty_sim, live["iseq_eval"], 8)
      report["model_status"] = "unknown"
      report["reason"] = "fail_closed_unknown_unmodeled_fiber_c_stack_switch: " \
                         "#{extracted['unmodeled_instructions'].join(', ')}"
      report["refinement_match"] = false
      report["trace"] = "fiber_fail_closed"
      report["fiber_detected"] = true
      report["unmodeled_subsystems"] = ["fiber_c_stack_switch"]
      report["fail_closed"] = true
      appendix = unmodeled_appendix(
        CONCRETE_THEOREMS.fetch("stack_overflow_or_fiber_fail_closed"),
        "fiber_c_stack_switch",
        extracted["unmodeled_instructions"]
      )
      {
        "model_status" => "unknown",
        "fail_closed" => true,
        "report" => report,
        "appendix" => appendix
      }
    end

    def unmodeled_fixture(name, source, live, extracted, subsystem, reason_prefix:)
      report = base_report(name, Dir.pwd)
      report.merge!(
        "live_cruby" => live,
        "source" => source,
        "source_sha256" => source ? Digest::SHA256.hexdigest(source) : nil,
        "iseq_sha256" => live && live["iseq_sha256"],
        "local_table" => extracted["local_table"] || [],
        "instructions" => extracted["instructions"] || [],
        "raw_instruction_names" => extracted["raw_instruction_names"] || [],
        "unmodeled_instructions" => extracted["unmodeled_instructions"] || [],
        "methods" => (extracted["methods"] || []).map { |entry| entry["mid"] },
        "blocks" => extracted["blocks"] || [],
        "catch_table" => extracted["exc_table"] || [],
        "concrete_trace" => [],
        "abstract_trace" => [],
        "step_trace" => [],
        "refinement_match" => false,
        "model_status" => "unknown",
        "fail_closed" => true,
        "reason" => "#{reason_prefix}: #{(extracted['unmodeled_instructions'] || []).join(', ')}"
      )
      appendix = unmodeled_appendix(CONCRETE_THEOREMS.fetch(name), subsystem,
                                    extracted["unmodeled_instructions"] || [])
      {
        "model_status" => "unknown",
        "fail_closed" => true,
        "report" => report,
        "appendix" => appendix
      }
    end

    def empty_sim
      {
        success: false,
        steps: 0,
        trap: nil,
        reason: "unmodeled",
        concrete_initial: nil,
        abstract_initial: nil,
        concrete_final: nil,
        abstract_final: nil,
        concrete_before_trap: nil,
        abstract_before_trap: nil,
        concrete_trace: [],
        abstract_trace: [],
        trace: [],
        all_steps_refine: false,
        concrete_return_value: nil,
        abstract_return_value: nil
      }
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

    # ------------------------------------------------------------------
    # Parsing and live compilation
    # ------------------------------------------------------------------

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
        "raw_instruction_names" => [],
        "unmodeled_instructions" => [],
        "methods" => [],
        "method_codes" => [],
        "blocks" => [],
        "block_closures" => [],
        "catch_table" => [],
        "concrete_trace" => [],
        "abstract_trace" => [],
        "step_trace" => [],
        "concrete_initial" => nil,
        "abstract_initial" => nil,
        "concrete_final" => nil,
        "abstract_final" => nil,
        "concrete_return_value" => nil,
        "abstract_return_value" => nil,
        "live_eval_return_value" => nil,
        "steps" => 0,
        "trap" => nil,
        "all_steps_refine" => false,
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

    def compile_live(source)
      iseq = RubyVM::InstructionSequence.compile(source)
      array = iseq.to_a
      unless array.is_a?(Array) &&
             array[0] == "YARVInstructionSequence/SimpleDataFormat" &&
             array[9] == :top
        raise ArgumentError, "not_a_top_level_instruction_sequence"
      end
      [iseq, array]
    end

    def live_info(source, iseq, array, extracted, live_value: true)
      live_eval = nil
      eval_error = nil
      stack_overflow = false
      if live_value
        begin
          live_eval = iseq.eval
        rescue SystemStackError => error
          stack_overflow = true
          eval_error = "#{error.class}: #{error.message}"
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
        "iseq_eval_error" => eval_error,
        "stack_overflow" => stack_overflow
      }
    end

    # ------------------------------------------------------------------
    # Real YARV -> ExtInsn extraction
    # ------------------------------------------------------------------

    def extract_program(array)
      ctx = {
        "methods" => [],
        "blocks" => [],
        "unmodeled" => [],
        "raw_names" => []
      }
      root = parse_iseq(ctx, array, outer_local_table: [], context: :top, process_catch: true)
      {
        "instructions" => root["instructions"],
        "exc_table" => root["exc_table"],
        "local_table" => root["local_table"],
        "labels" => root["labels"],
        "methods" => ctx["methods"],
        "blocks" => ctx["blocks"],
        "unmodeled_instructions" => ctx["unmodeled"].uniq,
        "raw_instruction_names" => ctx["raw_names"].uniq
      }
    end

    def op_entry?(entry, name)
      entry.is_a?(Array) && entry[0] == name
    end

    def parse_iseq(ctx, arr, outer_local_table:, context:, process_catch:)
      _ = context
      local_table = Array(arr[10]).map(&:to_s)
      entries = Array(arr[13])
      labels = {}
      instructions = []
      i = 0
      while i < entries.length
        entry = entries[i]
        if entry.is_a?(Integer)
          i += 1
          next
        elsif entry.is_a?(Symbol)
          name = entry.to_s
          labels[name] = instructions.length if name.start_with?("label_")
          i += 1
          next
        elsif !entry.is_a?(Array)
          i += 1
          next
        end

        op = entry[0]
        ctx["raw_names"] << op.to_s
        if op == :dup && op_entry?(entries[i + 1], :objtostring) &&
           op_entry?(entries[i + 2], :anytostring)
          ctx["raw_names"] << "objtostring" << "anytostring"
          instructions << {"op" => "tostring"}
          i += 3
          next
        end

        case op
        when :definemethod
          mid = entry[1].to_s
          child = entry[2]
          if child.is_a?(Array)
            child_result = parse_iseq(ctx, child, outer_local_table: local_table,
                                                 context: :method, process_catch: false)
            ctx["methods"] << {"mid" => mid, "code" => child_result["instructions"]}
          else
            ctx["unmodeled"] << "definemethod_child_missing"
          end
        when :putobject
          value = entry[1]
          if value.is_a?(Integer) || value.is_a?(String)
            instructions << {"op" => "putobject", "value" => value}
          else
            ctx["unmodeled"] << "putobject(#{value.class})"
          end
        when :putobject_INT2FIX_0_
          instructions << {"op" => "putobject", "value" => 0}
        when :putobject_INT2FIX_1_
          instructions << {"op" => "putobject", "value" => 1}
        when :putchilledstring, :putstring
          if entry[1].is_a?(String)
            instructions << {"op" => "putobject", "value" => entry[1]}
          else
            ctx["unmodeled"] << op.to_s
          end
        when :putself
          instructions << {"op" => "putself"}
        when :getlocal_WC_0, :getlocal
          idx = local_index(local_table, entry[1])
          if idx
            instructions << {"op" => "getlocal", "idx" => idx}
          else
            ctx["unmodeled"] << "invalid_local_slot:#{op}:#{entry[1]}"
          end
        when :setlocal_WC_0, :setlocal
          idx = local_index(local_table, entry[1])
          if idx
            instructions << {"op" => "setlocal", "idx" => idx}
          else
            ctx["unmodeled"] << "invalid_local_slot:#{op}:#{entry[1]}"
          end
        when :getlocal_WC_1, :setlocal_WC_1
          slot = integer_slot(entry[1])
          outer_idx = slot && outer_local_table.length + 2 - slot
          if outer_idx && outer_idx >= 0 && outer_idx < outer_local_table.length
            idx = local_table.length + outer_idx
            instructions << {"op" => op == :getlocal_WC_1 ? "getlocal" : "setlocal", "idx" => idx}
          else
            ctx["unmodeled"] << "invalid_outer_local_slot:#{op}:#{entry[1]}"
          end
        when :dup
          instructions << {"op" => "dup"}
        when :objtostring, :anytostring
          ctx["unmodeled"] << op.to_s
        when :opt_plus
          instructions << {"op" => "opt_plus"}
        when :newarray
          instructions << {"op" => "newarray", "n" => Integer(entry[1])}
        when :opt_length
          instructions << {"op" => "opt_length"}
        when :concatstrings
          instructions << {"op" => "concatstrings", "n" => Integer(entry[1])}
        when :opt_send_without_block
          opts = entry[1] || {}
          mid = (opts[:mid] || opts["mid"]).to_s
          argc = Integer(opts[:orig_argc] || opts["orig_argc"] || 0)
          instructions << {"op" => "opt_send_without_block", "mid" => mid, "argc" => argc}
        when :send
          opts = entry[1] || {}
          mid = (opts[:mid] || opts["mid"]).to_s
          argc = Integer(opts[:orig_argc] || opts["orig_argc"] || 0)
          block_arr = entry[2]
          if block_arr.is_a?(Array)
            block_result = parse_iseq(ctx, block_arr, outer_local_table: local_table,
                                                   context: :block, process_catch: false)
            body_id = ctx["blocks"].length
            ctx["blocks"] << block_result["instructions"]
            closure = {"bodyId" => body_id, "captured" => [], "captureOuter" => true}
            instructions << {
              "op" => "send_with_block", "mid" => mid, "argc" => argc, "block" => closure
            }
          else
            ctx["unmodeled"] << "send_without_block_iseq"
          end
        when :invokeblock
          opts = entry[1] || {}
          argc = Integer(opts[:orig_argc] || opts["orig_argc"] || 0)
          instructions << {"op" => "invokeblock", "argc" => argc}
        when :nop
          # bookkeeping
        when :leave
          instructions << {"op" => "leave"}
        else
          ctx["unmodeled"] << op.to_s
        end
        i += 1
      end

      exc_table = process_catch ? extract_catch_table(ctx, arr, labels, instructions, local_table) : []
      {
        "instructions" => instructions,
        "labels" => labels,
        "exc_table" => exc_table,
        "local_table" => local_table
      }
    end

    def integer_slot(value)
      Integer(value)
    rescue ArgumentError, TypeError
      nil
    end

    def local_index(local_table, slot_value)
      slot = integer_slot(slot_value)
      return nil unless slot

      idx = local_table.length + 2 - slot
      idx >= 0 && idx < local_table.length ? idx : nil
    end

    def extract_catch_table(ctx, arr, labels, instructions, local_table)
      catch = Array(arr[12])
      ensure_data = []
      rescue_data = []
      catch.each do |entry|
        next unless entry.is_a?(Array)

        kind = entry[0]
        child = entry[1]
        next unless %i[rescue ensure].include?(kind)
        next unless child.is_a?(Array)

        start_pc = labels[entry[2].to_s] || 0
        end_pc = labels[entry[3].to_s] || instructions.length
        row = [child, start_pc, end_pc]
        kind == :ensure ? ensure_data << row : rescue_data << row
      end

      ensure_entries = ensure_data.map do |child, start_pc, end_pc|
        code = extract_ensure_code(ctx, child, local_table)
        target_pc = instructions.length
        instructions.concat(code)
        {"kind" => "ensure", "startPc" => start_pc, "endPc" => end_pc, "targetPc" => target_pc}
      end
      rescue_entries = rescue_data.map do |child, start_pc, end_pc|
        code = extract_rescue_body(ctx, child, local_table)
        target_pc = instructions.length
        instructions.concat(code)
        {"kind" => "rescue", "startPc" => start_pc, "endPc" => end_pc, "targetPc" => target_pc}
      end
      ensure_entries + rescue_entries
    end

    def extract_ensure_code(ctx, child_arr, _parent_table)
      raw = Array(child_arr[13])
      ops = raw.select { |entry| entry.is_a?(Array) }.map { |entry| entry[0] }
      # A trivial ensure body only re-raises the pending exception.
      meaningful = ops - %i[throw getlocal_WC_0 getlocal_WC_1 putobject putchilledstring]
      return [{"op" => "rethrow"}] if meaningful.empty?

      ctx["unmodeled"] << "complex_ensure_body"
      [{"op" => "rethrow"}]
    end

    def extract_rescue_body(ctx, child_arr, _parent_table)
      raw = Array(child_arr[13])
      local_table = Array(child_arr[10]).map(&:to_s)
      start_idx = raw.index { |entry| op_entry?(entry, :branchunless) }
      start_idx = start_idx ? start_idx + 1 : 0
      body = []
      raw[start_idx..].to_a.each do |entry|
        next unless entry.is_a?(Array)

        op = entry[0]
        if op == :leave
          body << {"op" => "leave"}
          break
        end
        insn = simple_body_insn(ctx, entry, local_table)
        body << insn if insn
      end
      body
    end

    def simple_body_insn(ctx, entry, local_table)
      op = entry[0]
      case op
      when :putobject
        value = entry[1]
        if value.is_a?(Integer) || value.is_a?(String)
          return {"op" => "putobject", "value" => value}
        end
      when :putobject_INT2FIX_0_
        return {"op" => "putobject", "value" => 0}
      when :putobject_INT2FIX_1_
        return {"op" => "putobject", "value" => 1}
      when :putchilledstring, :putstring
        return {"op" => "putobject", "value" => entry[1]} if entry[1].is_a?(String)
      when :getlocal_WC_0
        idx = local_index(local_table, entry[1])
        return idx ? {"op" => "getlocal", "idx" => idx} : nil
      when :setlocal_WC_0
        idx = local_index(local_table, entry[1])
        return idx ? {"op" => "setlocal", "idx" => idx} : nil
      when :dup
        return {"op" => "dup"}
      when :opt_plus
        return {"op" => "opt_plus"}
      when :newarray
        return {"op" => "newarray", "n" => Integer(entry[1])}
      when :opt_length
        return {"op" => "opt_length"}
      when :concatstrings
        return {"op" => "concatstrings", "n" => Integer(entry[1])}
      when :opt_send_without_block
        opts = entry[1] || {}
        return {
          "op" => "opt_send_without_block",
          "mid" => (opts[:mid] || opts["mid"]).to_s,
          "argc" => Integer(opts[:orig_argc] || opts["orig_argc"] || 0)
        }
      end
      # Internal rescuable check/match bookkeeping is not part of the modeled body.
      nil
    end

    def resolve_captured_closures(extracted, max_depth)
      instructions = extracted["instructions"]
      methods = extracted["methods"]
      blocks = extracted["blocks"]
      exc_table = extracted["exc_table"]
      instructions.each_with_index do |insn, index|
        next unless insn["op"] == "send_with_block"

        closure = insn["block"]
        next unless closure && closure["captureOuter"] == true

        state = initial_c_state(instructions, methods, blocks, exc_table, max_depth,
                                extracted["local_table"].length)
        steps = 0
        trap = nil
        while steps < 256
          top = state["cfp"].first
          break unless top && state["cfp"].length == 1 && top["pc"] < index

          next_state, trap = c_step(state, methods, blocks)
          break if trap

          state = next_state
          steps += 1
        end
        top = state && state["cfp"].first
        closure["captured"] = (top && state["cfp"].length == 1 ? top["locals"] : []).map do |value|
          copy_val(value)
        end
        closure.delete("captureOuter")
      end
      instructions.each do |insn|
        next unless insn["op"] == "send_with_block"
        next unless insn["block"].is_a?(Hash)

        insn["block"].delete("captureOuter")
        insn["block"]["captured"] ||= []
      end
    end

    def copy_val(value)
      value.is_a?(Array) ? value.dup : value
    end

    # ------------------------------------------------------------------
    # Concrete C VM interpreter (mirrors Lean CVmExtState / cStep)
    # ------------------------------------------------------------------

    def initial_c_state(code, methods, blocks, exc_table, max_depth, local_count = 0)
      {
        "cfp" => [{
          "code" => code, "locals" => Array.new(local_count, 0), "stack" => [], "base" => 0, "ep" => 0,
          "pc" => 0, "block" => nil, "excTable" => exc_table
        }],
        "env" => [], "methods" => methods, "blocks" => blocks,
        "maxCfpDepth" => max_depth, "pendingExc" => nil,
        "pendingRescueTarget" => nil, "inEnsure" => false
      }
    end

    def initial_a_state(code, methods, blocks, exc_table, max_depth, local_count = 0)
      {
        "frames" => [{
          "code" => code, "locals" => Array.new(local_count, 0), "stack" => [], "pc" => 0,
          "block" => nil, "excTable" => exc_table
        }],
        "env" => [], "methods" => methods, "blocks" => blocks,
        "maxCfpDepth" => max_depth, "pendingExc" => nil,
        "pendingRescueTarget" => nil, "inEnsure" => false
      }
    end

    def val_plus(a, b)
      if a.is_a?(Integer) && b.is_a?(Integer)
        a + b
      elsif a.is_a?(String) && b.is_a?(String)
        a + b
      elsif a.is_a?(Array) && b.is_a?(Array)
        a + b
      end
    end

    def val_length(value)
      value.is_a?(String) || value.is_a?(Array) ? value.length : nil
    end

    def val_to_string(value)
      case value
      when String then value
      when Integer then value.to_s
      else nil
      end
    end

    def vals_to_ints(values)
      return nil unless values.all? { |value| value.is_a?(Integer) }

      values
    end

    def concat_strings(values)
      out = +""
      values.each do |value|
        text = val_to_string(value)
        return nil unless text

        out << text
      end
      out
    end

    def lookup_method(methods, mid)
      entry = methods.find { |row| row["mid"] == mid }
      entry ? entry["code"] : nil
    end

    def find_entry(table, kind, pc)
      table.find do |entry|
        entry["kind"] == kind && entry["startPc"] <= pc && pc < entry["endPc"]
      end
    end

    def unwind_frames(base, frames, exc, pc, concrete:)
      return [base, "uncaughtException"] if frames.empty?

      f = frames[0]
      rest = frames[1..] || []
      ensure_entry = find_entry(f["excTable"], "ensure", pc)
      if ensure_entry
        rescue_entry = find_entry(f["excTable"], "rescue", pc)
        new_frame = f.merge("pc" => ensure_entry["targetPc"])
        key = concrete ? "cfp" : "frames"
        state = base.merge(
          key => [new_frame] + rest,
          "pendingExc" => exc,
          "pendingRescueTarget" => rescue_entry ? rescue_entry["targetPc"] : nil,
          "inEnsure" => true
        )
        return [state, nil]
      end

      rescue_entry = find_entry(f["excTable"], "rescue", pc)
      if rescue_entry
        new_frame = f.merge(
          "pc" => rescue_entry["targetPc"],
          "stack" => [exc] + f["stack"]
        )
        key = concrete ? "cfp" : "frames"
        state = base.merge(
          key => [new_frame] + rest,
          "pendingExc" => nil,
          "pendingRescueTarget" => nil,
          "inEnsure" => false
        )
        return [state, nil]
      end

      return [base, "uncaughtException"] if rest.empty?

      caller = rest[0]
      rest2 = rest[1..] || []
      cp = caller["pc"].zero? ? 0 : caller["pc"] - 1
      unwind_frames(base, [caller] + rest2, exc, cp, concrete: concrete)
    end

    def c_step(c, methods, blocks)
      cfp = c["cfp"]
      return [c, "invalidPc"] if cfp.empty?

      f = cfp[0]
      rest = cfp[1..] || []
      insn = f["code"][f["pc"]]
      return [c, "invalidPc"] unless insn

      case insn["op"]
      when "putobject"
        nf = f.merge("stack" => [insn["value"]] + f["stack"], "pc" => f["pc"] + 1)
        [c.merge("cfp" => [nf] + rest), nil]
      when "putself"
        nf = f.merge("stack" => [0] + f["stack"], "pc" => f["pc"] + 1)
        [c.merge("cfp" => [nf] + rest), nil]
      when "getlocal"
        value = f["locals"][insn["idx"]]
        return [c, "localOutOfBounds"] if value.nil?

        nf = f.merge("stack" => [value] + f["stack"], "pc" => f["pc"] + 1)
        [c.merge("cfp" => [nf] + rest), nil]
      when "setlocal"
        return [c, "stackUnderflow"] if f["stack"].empty?

        value = f["stack"][0]
        st = f["stack"][1..] || []
        return [c, "localOutOfBounds"] unless insn["idx"] < f["locals"].length

        locals = f["locals"].dup
        locals[insn["idx"]] = value
        nf = f.merge("stack" => st, "locals" => locals, "pc" => f["pc"] + 1)
        [c.merge("cfp" => [nf] + rest), nil]
      when "dup"
        return [c, "stackUnderflow"] if f["stack"].empty?

        value = f["stack"][0]
        nf = f.merge("stack" => [value, value] + (f["stack"][1..] || []),
                     "pc" => f["pc"] + 1)
        [c.merge("cfp" => [nf] + rest), nil]
      when "tostring"
        return [c, "stackUnderflow"] if f["stack"].empty?

        value = f["stack"][0]
        st = f["stack"][1..] || []
        text = val_to_string(value)
        return [c, "typeError"] unless text

        nf = f.merge("stack" => [text] + st, "pc" => f["pc"] + 1)
        [c.merge("cfp" => [nf] + rest), nil]
      when "opt_plus"
        stack = f["stack"]
        return [c, "stackUnderflow"] if stack.length < 2

        b = stack[0]
        a = stack[1]
        st = stack[2..] || []
        result = val_plus(a, b)
        return [c, "typeError"] unless result

        nf = f.merge("stack" => [result] + st, "pc" => f["pc"] + 1)
        [c.merge("cfp" => [nf] + rest), nil]
      when "newarray"
        n = insn["n"]
        stack = f["stack"]
        return [c, "stackUnderflow"] if n > stack.length

        elems = stack[0, n].reverse
        st = stack[n..] || []
        values = vals_to_ints(elems)
        return [c, "typeError"] unless values

        nf = f.merge("stack" => [values] + st, "pc" => f["pc"] + 1)
        [c.merge("cfp" => [nf] + rest), nil]
      when "opt_length"
        return [c, "stackUnderflow"] if f["stack"].empty?

        value = f["stack"][0]
        st = f["stack"][1..] || []
        len = val_length(value)
        return [c, "typeError"] unless len

        nf = f.merge("stack" => [len] + st, "pc" => f["pc"] + 1)
        [c.merge("cfp" => [nf] + rest), nil]
      when "concatstrings"
        n = insn["n"]
        stack = f["stack"]
        return [c, "stackUnderflow"] if n > stack.length

        vals = stack[0, n].reverse
        st = stack[n..] || []
        text = concat_strings(vals)
        return [c, "typeError"] unless text

        nf = f.merge("stack" => [text] + st, "pc" => f["pc"] + 1)
        [c.merge("cfp" => [nf] + rest), nil]
      when "opt_send_without_block"
        mid = insn["mid"]
        argc = insn["argc"]
        stack = f["stack"]
        return [c, "stackUnderflow"] if argc + 1 > stack.length

        args = stack[0, argc].reverse
        st = stack[(argc + 1)..] || []
        if mid == "raise"
          return [c, "stackUnderflow"] if args.empty?

          frames = [f.merge("stack" => st)] + rest
          return unwind_frames(c, frames, args[0], f["pc"], concrete: true)
        end
        code = lookup_method(methods, mid)
        return [c, "unmodeledSubsystem(unknown_method:#{mid})"] unless code
        return [c, "stackLevelTooDeep"] if cfp.length + 1 > c["maxCfpDepth"]

        caller = f.merge("stack" => st, "pc" => f["pc"] + 1)
        nb = f["base"] + st.length
        callee = {
          "code" => code, "locals" => args, "stack" => [],
          "base" => nb, "ep" => nb, "pc" => 0, "block" => nil, "excTable" => []
        }
        [c.merge("cfp" => [callee, caller] + rest), nil]
      when "send_with_block"
        mid = insn["mid"]
        argc = insn["argc"]
        stack = f["stack"]
        return [c, "stackUnderflow"] if argc + 1 > stack.length

        args = stack[0, argc].reverse
        st = stack[(argc + 1)..] || []
        code = lookup_method(methods, mid)
        return [c, "unmodeledSubsystem(unknown_method:#{mid})"] unless code
        return [c, "stackLevelTooDeep"] if cfp.length + 1 > c["maxCfpDepth"]

        caller = f.merge("stack" => st, "pc" => f["pc"] + 1)
        nb = f["base"] + st.length
        callee = {
          "code" => code, "locals" => args, "stack" => [],
          "base" => nb, "ep" => nb, "pc" => 0,
          "block" => insn["block"], "excTable" => []
        }
        [c.merge("cfp" => [callee, caller] + rest), nil]
      when "invokeblock"
        argc = insn["argc"]
        stack = f["stack"]
        return [c, "stackUnderflow"] if argc > stack.length

        args = stack[0, argc].reverse
        st = stack[argc..] || []
        closure = f["block"]
        return [c, "unmodeledSubsystem(no_block)"] unless closure

        body = blocks[closure["bodyId"]]
        return [c, "unmodeledSubsystem(unknown_block)"] unless body
        return [c, "stackLevelTooDeep"] if cfp.length + 1 > c["maxCfpDepth"]

        caller = f.merge("stack" => st, "pc" => f["pc"] + 1)
        nb = f["base"] + st.length
        callee = {
          "code" => body, "locals" => args + closure["captured"], "stack" => [],
          "base" => nb, "ep" => nb, "pc" => 0, "block" => nil, "excTable" => []
        }
        [c.merge("cfp" => [callee, caller] + rest), nil]
      when "raiseExc"
        return [c, "stackUnderflow"] if f["stack"].empty?

        exc = f["stack"][0]
        st = f["stack"][1..] || []
        frames = [f.merge("stack" => st)] + rest
        unwind_frames(c, frames, exc, f["pc"], concrete: true)
      when "rethrow"
        return [c, "uncaughtException"] if c["pendingExc"].nil?
        return [c, "uncaughtException"] if c["pendingRescueTarget"].nil?

        nf = f.merge("pc" => c["pendingRescueTarget"], "stack" => [c["pendingExc"]] + f["stack"])
        state = c.merge(
          "cfp" => [nf] + rest,
          "pendingExc" => nil, "pendingRescueTarget" => nil, "inEnsure" => false
        )
        [state, nil]
      when "leave"
        return [c, "stackUnderflow"] if f["stack"].empty?

        value = f["stack"][0]
        if rest.empty?
          final = f.merge("stack" => [value], "pc" => f["code"].length)
          [c.merge("cfp" => [final]), nil]
        else
          caller = rest[0]
          rest2 = rest[1..] || []
          new_caller = caller.merge("stack" => [value] + caller["stack"])
          [c.merge("cfp" => [new_caller] + rest2), nil]
        end
      else
        [c, "unmodeledSubsystem(#{insn['op']})"]
      end
    end

    # ------------------------------------------------------------------
    # Abstract YARV interpreter (mirrors Lean AState / aStep)
    # ------------------------------------------------------------------

    def a_step(a, methods, blocks)
      frames = a["frames"]
      return [a, "invalidPc"] if frames.empty?

      f = frames[0]
      rest = frames[1..] || []
      insn = f["code"][f["pc"]]
      return [a, "invalidPc"] unless insn

      case insn["op"]
      when "putobject"
        nf = f.merge("stack" => [insn["value"]] + f["stack"], "pc" => f["pc"] + 1)
        [a.merge("frames" => [nf] + rest), nil]
      when "putself"
        nf = f.merge("stack" => [0] + f["stack"], "pc" => f["pc"] + 1)
        [a.merge("frames" => [nf] + rest), nil]
      when "getlocal"
        value = f["locals"][insn["idx"]]
        return [a, "localOutOfBounds"] if value.nil?

        nf = f.merge("stack" => [value] + f["stack"], "pc" => f["pc"] + 1)
        [a.merge("frames" => [nf] + rest), nil]
      when "setlocal"
        return [a, "stackUnderflow"] if f["stack"].empty?

        value = f["stack"][0]
        st = f["stack"][1..] || []
        return [a, "localOutOfBounds"] unless insn["idx"] < f["locals"].length

        locals = f["locals"].dup
        locals[insn["idx"]] = value
        nf = f.merge("stack" => st, "locals" => locals, "pc" => f["pc"] + 1)
        [a.merge("frames" => [nf] + rest), nil]
      when "dup"
        return [a, "stackUnderflow"] if f["stack"].empty?

        value = f["stack"][0]
        nf = f.merge("stack" => [value, value] + (f["stack"][1..] || []),
                     "pc" => f["pc"] + 1)
        [a.merge("frames" => [nf] + rest), nil]
      when "tostring"
        return [a, "stackUnderflow"] if f["stack"].empty?

        value = f["stack"][0]
        st = f["stack"][1..] || []
        text = val_to_string(value)
        return [a, "typeError"] unless text

        nf = f.merge("stack" => [text] + st, "pc" => f["pc"] + 1)
        [a.merge("frames" => [nf] + rest), nil]
      when "opt_plus"
        stack = f["stack"]
        return [a, "stackUnderflow"] if stack.length < 2

        b = stack[0]
        av = stack[1]
        st = stack[2..] || []
        result = val_plus(av, b)
        return [a, "typeError"] unless result

        nf = f.merge("stack" => [result] + st, "pc" => f["pc"] + 1)
        [a.merge("frames" => [nf] + rest), nil]
      when "newarray"
        n = insn["n"]
        stack = f["stack"]
        return [a, "stackUnderflow"] if n > stack.length

        elems = stack[0, n].reverse
        st = stack[n..] || []
        values = vals_to_ints(elems)
        return [a, "typeError"] unless values

        nf = f.merge("stack" => [values] + st, "pc" => f["pc"] + 1)
        [a.merge("frames" => [nf] + rest), nil]
      when "opt_length"
        return [a, "stackUnderflow"] if f["stack"].empty?

        value = f["stack"][0]
        st = f["stack"][1..] || []
        len = val_length(value)
        return [a, "typeError"] unless len

        nf = f.merge("stack" => [len] + st, "pc" => f["pc"] + 1)
        [a.merge("frames" => [nf] + rest), nil]
      when "concatstrings"
        n = insn["n"]
        stack = f["stack"]
        return [a, "stackUnderflow"] if n > stack.length

        vals = stack[0, n].reverse
        st = stack[n..] || []
        text = concat_strings(vals)
        return [a, "typeError"] unless text

        nf = f.merge("stack" => [text] + st, "pc" => f["pc"] + 1)
        [a.merge("frames" => [nf] + rest), nil]
      when "opt_send_without_block"
        mid = insn["mid"]
        argc = insn["argc"]
        stack = f["stack"]
        return [a, "stackUnderflow"] if argc + 1 > stack.length

        args = stack[0, argc].reverse
        st = stack[(argc + 1)..] || []
        if mid == "raise"
          return [a, "stackUnderflow"] if args.empty?

          call_frames = [f.merge("stack" => st)] + rest
          return unwind_frames(a, call_frames, args[0], f["pc"], concrete: false)
        end
        code = lookup_method(methods, mid)
        return [a, "unmodeledSubsystem(unknown_method:#{mid})"] unless code
        return [a, "stackLevelTooDeep"] if frames.length + 1 > a["maxCfpDepth"]

        caller = f.merge("stack" => st, "pc" => f["pc"] + 1)
        callee = {
          "code" => code, "locals" => args, "stack" => [],
          "pc" => 0, "block" => nil, "excTable" => []
        }
        [a.merge("frames" => [callee, caller] + rest), nil]
      when "send_with_block"
        mid = insn["mid"]
        argc = insn["argc"]
        stack = f["stack"]
        return [a, "stackUnderflow"] if argc + 1 > stack.length

        args = stack[0, argc].reverse
        st = stack[(argc + 1)..] || []
        code = lookup_method(methods, mid)
        return [a, "unmodeledSubsystem(unknown_method:#{mid})"] unless code
        return [a, "stackLevelTooDeep"] if frames.length + 1 > a["maxCfpDepth"]

        caller = f.merge("stack" => st, "pc" => f["pc"] + 1)
        callee = {
          "code" => code, "locals" => args, "stack" => [],
          "pc" => 0, "block" => insn["block"], "excTable" => []
        }
        [a.merge("frames" => [callee, caller] + rest), nil]
      when "invokeblock"
        argc = insn["argc"]
        stack = f["stack"]
        return [a, "stackUnderflow"] if argc > stack.length

        args = stack[0, argc].reverse
        st = stack[argc..] || []
        closure = f["block"]
        return [a, "unmodeledSubsystem(no_block)"] unless closure

        body = blocks[closure["bodyId"]]
        return [a, "unmodeledSubsystem(unknown_block)"] unless body
        return [a, "stackLevelTooDeep"] if frames.length + 1 > a["maxCfpDepth"]

        caller = f.merge("stack" => st, "pc" => f["pc"] + 1)
        callee = {
          "code" => body, "locals" => args + closure["captured"], "stack" => [],
          "pc" => 0, "block" => nil, "excTable" => []
        }
        [a.merge("frames" => [callee, caller] + rest), nil]
      when "raiseExc"
        return [a, "stackUnderflow"] if f["stack"].empty?

        exc = f["stack"][0]
        st = f["stack"][1..] || []
        call_frames = [f.merge("stack" => st)] + rest
        unwind_frames(a, call_frames, exc, f["pc"], concrete: false)
      when "rethrow"
        return [a, "uncaughtException"] if a["pendingExc"].nil?
        return [a, "uncaughtException"] if a["pendingRescueTarget"].nil?

        nf = f.merge("pc" => a["pendingRescueTarget"], "stack" => [a["pendingExc"]] + f["stack"])
        state = a.merge(
          "frames" => [nf] + rest,
          "pendingExc" => nil, "pendingRescueTarget" => nil, "inEnsure" => false
        )
        [state, nil]
      when "leave"
        return [a, "stackUnderflow"] if f["stack"].empty?

        value = f["stack"][0]
        if rest.empty?
          final = f.merge("stack" => [value], "pc" => f["code"].length)
          [a.merge("frames" => [final]), nil]
        else
          caller = rest[0]
          rest2 = rest[1..] || []
          new_caller = caller.merge("stack" => [value] + caller["stack"])
          [a.merge("frames" => [new_caller] + rest2), nil]
        end
      else
        [a, "unmodeledSubsystem(#{insn['op']})"]
      end
    end

    # ------------------------------------------------------------------
    # Refinement relation and joint simulation
    # ------------------------------------------------------------------

    def refines?(c, a)
      return false unless c["env"] == a["env"] &&
                          c["methods"] == a["methods"] &&
                          c["blocks"] == a["blocks"] &&
                          c["maxCfpDepth"] == a["maxCfpDepth"] &&
                          c["pendingExc"] == a["pendingExc"] &&
                          c["pendingRescueTarget"] == a["pendingRescueTarget"] &&
                          c["inEnsure"] == a["inEnsure"]
      return false unless c["cfp"].length == a["frames"].length

      c["cfp"].zip(a["frames"]).all? do |cf, af|
        cf["code"] == af["code"] &&
          cf["locals"] == af["locals"] &&
          cf["stack"] == af["stack"] &&
          cf["pc"] == af["pc"] &&
          cf["block"] == af["block"] &&
          cf["excTable"] == af["excTable"]
      end
    end

    def terminal_state?(state, concrete:)
      frames = concrete ? state["cfp"] : state["frames"]
      return false unless frames.length == 1

      top = frames[0]
      top["pc"] == top["code"].length && !top["stack"].empty?
    end

    def return_value(state, concrete:)
      frames = concrete ? state["cfp"] : state["frames"]
      top = frames[0]
      return nil unless top && top["pc"] == top["code"].length

      top["stack"][0]
    end

    def simulate(instructions, methods, blocks, exc_table, max_depth, local_count: 0, max_steps: 512)
      c = initial_c_state(instructions, methods, blocks, exc_table, max_depth, local_count)
      a = initial_a_state(instructions, methods, blocks, exc_table, max_depth, local_count)
      c_initial = c
      a_initial = a
      steps = 0
      trap = nil
      reason = nil
      all_steps_refine = refines?(c, a)
      trace = []
      concrete_trace = []
      abstract_trace = []
      initial_row = trace_row(0, nil, c, a, all_steps_refine, nil)
      trace << initial_row
      concrete_trace << initial_row
      abstract_trace << initial_row

      while steps < max_steps
        break if terminal_state?(c, concrete: true) && terminal_state?(a, concrete: false)

        frames = c["cfp"]
        insn = frames.empty? ? nil : frames[0]["code"][frames[0]["pc"]]
        op = insn && insn["op"]
        pc_before = frames.empty? ? nil : frames[0]["pc"]
        c_next, c_trap = c_step(c, methods, blocks)
        a_next, a_trap = a_step(a, methods, blocks)

        if c_trap || a_trap
          trap = c_trap || a_trap
          reason = c_trap && a_trap ? "both_models_stuck" : "model_mismatch_stuck"
          row = trace_row(steps + 1, op, c, a, refines?(c, a), trap)
          row["pc"] = pc_before
          trace << row
          concrete_trace << row
          abstract_trace << row
          steps += 1
          break
        end

        c = c_next
        a = a_next
        steps += 1
        step_refines = refines?(c, a)
        all_steps_refine &&= step_refines
        row = trace_row(steps, op, c, a, step_refines, nil)
        row["pc"] = pc_before
        trace << row
        concrete_trace << row
        abstract_trace << row
      end

      success = trap.nil? &&
                terminal_state?(c, concrete: true) &&
                terminal_state?(a, concrete: false) &&
                all_steps_refine
      {
        success: success,
        steps: steps,
        trap: trap,
        reason: reason,
        concrete_initial: c_initial,
        abstract_initial: a_initial,
        concrete_final: c,
        abstract_final: a,
        concrete_before_trap: trap ? c : nil,
        abstract_before_trap: trap ? a : nil,
        concrete_trace: concrete_trace,
        abstract_trace: abstract_trace,
        trace: trace,
        all_steps_refine: all_steps_refine,
        concrete_return_value: success ? return_value(c, concrete: true) : nil,
        abstract_return_value: success ? return_value(a, concrete: false) : nil
      }
    end

    def compact_c_state(c)
      top = c["cfp"].first
      {
        "cfp_length" => c["cfp"].length,
        "top_stack" => top ? top["stack"] : nil,
        "top_locals" => top ? top["locals"] : nil,
        "top_pc" => top ? top["pc"] : nil,
        "base" => top ? top["base"] : nil,
        "ep" => top ? top["ep"] : nil,
        "pendingExc" => c["pendingExc"],
        "pendingRescueTarget" => c["pendingRescueTarget"],
        "inEnsure" => c["inEnsure"]
      }
    end

    def compact_a_state(a)
      top = a["frames"].first
      {
        "frames_length" => a["frames"].length,
        "top_stack" => top ? top["stack"] : nil,
        "top_locals" => top ? top["locals"] : nil,
        "top_pc" => top ? top["pc"] : nil,
        "pendingExc" => a["pendingExc"],
        "pendingRescueTarget" => a["pendingRescueTarget"],
        "inEnsure" => a["inEnsure"]
      }
    end

    def public_c_state(c)
      top = c["cfp"].first
      {
        "cfp" => c["cfp"].map do |frame|
          {
            "code" => frame["code"], "locals" => frame["locals"], "stack" => frame["stack"],
            "base" => frame["base"], "ep" => frame["ep"], "pc" => frame["pc"],
            "block" => frame["block"], "excTable" => frame["excTable"]
          }
        end,
        "cfp_length" => c["cfp"].length,
        "stack" => top ? top["stack"] : nil,
        "locals" => top ? top["locals"] : nil,
        "pc" => top ? top["pc"] : nil,
        "top_stack" => top ? top["stack"] : nil,
        "top_locals" => top ? top["locals"] : nil,
        "top_pc" => top ? top["pc"] : nil,
        "base" => top ? top["base"] : nil,
        "ep" => top ? top["ep"] : nil,
        "pendingExc" => c["pendingExc"],
        "pendingRescueTarget" => c["pendingRescueTarget"],
        "inEnsure" => c["inEnsure"],
        "maxCfpDepth" => c["maxCfpDepth"],
        "env" => c["env"]
      }
    end

    def public_a_state(a)
      top = a["frames"].first
      {
        "frames" => a["frames"].map do |frame|
          {
            "code" => frame["code"], "locals" => frame["locals"], "stack" => frame["stack"],
            "pc" => frame["pc"], "block" => frame["block"], "excTable" => frame["excTable"]
          }
        end,
        "frames_length" => a["frames"].length,
        "stack" => top ? top["stack"] : nil,
        "locals" => top ? top["locals"] : nil,
        "pc" => top ? top["pc"] : nil,
        "top_stack" => top ? top["stack"] : nil,
        "top_locals" => top ? top["locals"] : nil,
        "top_pc" => top ? top["pc"] : nil,
        "pendingExc" => a["pendingExc"],
        "pendingRescueTarget" => a["pendingRescueTarget"],
        "inEnsure" => a["inEnsure"],
        "maxCfpDepth" => a["maxCfpDepth"],
        "env" => a["env"]
      }
    end

    def trace_row(step, op, c, a, refines, trap)
      {
        "step" => step,
        "op" => op,
        "concrete" => compact_c_state(c),
        "abstract" => compact_a_state(a),
        "refines" => refines,
        "trap" => trap
      }
    end

    def scenario_report_common(name, source, live, extracted, sim, live_value, max_depth)
      report = base_report(name, Dir.pwd)
      report.merge!(
        "live_cruby" => live,
        "source" => source,
        "source_sha256" => source ? Digest::SHA256.hexdigest(source) : nil,
        "iseq_sha256" => live && live["iseq_sha256"],
        "local_table" => extracted["local_table"],
        "instructions" => extracted["instructions"],
        "raw_instruction_names" => extracted["raw_instruction_names"],
        "unmodeled_instructions" => extracted["unmodeled_instructions"],
        "methods" => extracted["methods"].map { |entry| entry["mid"] },
        "method_codes" => extracted["methods"],
        "blocks" => extracted["blocks"],
        "block_closures" => block_closures(extracted["instructions"]),
        "catch_table" => extracted["exc_table"],
        "max_cfp_depth" => max_depth,
        "concrete_trace" => sim[:concrete_trace],
        "abstract_trace" => sim[:abstract_trace],
        "step_trace" => sim[:trace],
        "concrete_initial" => sim[:concrete_initial] ? public_c_state(sim[:concrete_initial]) : nil,
        "abstract_initial" => sim[:abstract_initial] ? public_a_state(sim[:abstract_initial]) : nil,
        "concrete_final" => sim[:concrete_final] ? public_c_state(sim[:concrete_final]) : nil,
        "abstract_final" => sim[:abstract_final] ? public_a_state(sim[:abstract_final]) : nil,
        "concrete_return_value" => sim[:concrete_return_value],
        "abstract_return_value" => sim[:abstract_return_value],
        "live_eval_return_value" => live_value,
        "steps" => sim[:steps],
        "trap" => sim[:trap],
        "all_steps_refine" => sim[:all_steps_refine]
      )
      report
    end

    def block_closures(instructions)
      instructions.filter_map do |insn|
        next unless insn["op"] == "send_with_block"

        {
          "mid" => insn["mid"],
          "argc" => insn["argc"],
          "body_id" => insn["block"]["bodyId"],
          "captured" => insn["block"]["captured"]
        }
      end
    end

    # ------------------------------------------------------------------
    # Lean certificate rendering
    # ------------------------------------------------------------------

    def lean_base_text(repo_root = nil)
      candidates = []
      if repo_root
        candidates << File.join(repo_root, "Rails", "DeepCrubyCVmExt.lean")
      end
      candidates << File.expand_path("../../Rails/DeepCrubyCVmExt.lean", __dir__)
      candidates << File.expand_path("../../../Rails/DeepCrubyCVmExt.lean", __dir__)
      path = candidates.find { |candidate| File.file?(candidate) }
      raise "lean_base_missing: #{candidates.join(', ')}" unless path

      File.read(path, encoding: "UTF-8")
    end

    def lean_string(text)
      text.to_s.gsub("\\", "\\\\\\\\").gsub("\"", "\\\\\"").gsub("\n", "\\\\n")
    end

    def lean_val(value)
      case value
      when Integer
        value.negative? ? "(Val.int (#{value}))" : "Val.int #{value}"
      when String
        "Val.str \"#{lean_string(value)}\""
      when Array
        "Val.arr [#{value.map { |item| lean_int(item) }.join(', ')}]"
      else
        raise ArgumentError, "unsupported_val:#{value.class}"
      end
    end

    def lean_int(value)
      int = Integer(value)
      int.negative? ? "(#{int})" : int.to_s
    end

    def lean_val_list(values)
      "[#{Array(values).map { |value| lean_val(value) }.join(', ')}]"
    end

    def lean_option_val(value)
      value.nil? ? "none" : "some (#{lean_val(value)})"
    end

    def lean_option_nat(value)
      value.nil? ? "none" : "some #{Integer(value)}"
    end

    def lean_block(block)
      return "none" if block.nil?

      "some ({ bodyId := #{Integer(block['bodyId'])}, " \
        "captured := #{lean_val_list(block['captured'])} } : BlockClosure)"
    end

    def lean_exc_kind(kind)
      case kind
      when "rescue" then ".rescue"
      when "ensure" then ".ensure"
      else raise ArgumentError, "unsupported_exc_kind:#{kind}"
      end
    end

    def lean_exc_table(table)
      rows = Array(table).map do |entry|
        "{ kind := #{lean_exc_kind(entry['kind'])}, startPc := #{Integer(entry['startPc'])}, " \
          "endPc := #{Integer(entry['endPc'])}, targetPc := #{Integer(entry['targetPc'])} }"
      end
      "[#{rows.join(', ')}]"
    end

    def lean_ext_insn(insn)
      case insn["op"]
      when "putobject" then ".putobject (#{lean_val(insn['value'])})"
      when "putself" then ".putself"
      when "getlocal" then ".getlocal #{Integer(insn['idx'])}"
      when "setlocal" then ".setlocal #{Integer(insn['idx'])}"
      when "dup" then ".dup"
      when "tostring" then ".tostring"
      when "opt_plus" then ".opt_plus"
      when "opt_send_without_block"
        ".opt_send_without_block \"#{lean_string(insn['mid'])}\" #{Integer(insn['argc'])}"
      when "send_with_block"
        block = insn["block"]
        closure = "bodyId := #{Integer(block['bodyId'])}, " \
                  "captured := #{lean_val_list(block['captured'])}"
        ".send_with_block \"#{lean_string(insn['mid'])}\" #{Integer(insn['argc'])} " \
          "({ #{closure} } : BlockClosure)"
      when "newarray" then ".newarray #{Integer(insn['n'])}"
      when "opt_length" then ".opt_length"
      when "concatstrings" then ".concatstrings #{Integer(insn['n'])}"
      when "invokeblock" then ".invokeblock #{Integer(insn['argc'])}"
      when "raiseExc" then ".raiseExc"
      when "rethrow" then ".rethrow"
      when "leave" then ".leave"
      else raise ArgumentError, "unsupported_lean_instruction:#{insn['op']}"
      end
    end

    def lean_insn_list(instructions)
      "[#{Array(instructions).map { |insn| lean_ext_insn(insn) }.join(', ')}]"
    end

    def lean_methods(methods)
      rows = Array(methods).map do |entry|
        "(\"#{lean_string(entry['mid'])}\", #{lean_insn_list(entry['code'])})"
      end
      "[#{rows.join(', ')}]"
    end

    def lean_blocks(blocks)
      "[#{Array(blocks).map { |code| lean_insn_list(code) }.join(', ')}]"
    end

    def lean_cframe(frame)
      "{ code := #{lean_insn_list(frame['code'])}, locals := #{lean_val_list(frame['locals'])}, " \
        "stack := #{lean_val_list(frame['stack'])}, base := #{Integer(frame['base'])}, " \
        "ep := #{Integer(frame['ep'])}, pc := #{Integer(frame['pc'])}, " \
        "block := #{lean_block(frame['block'])}, excTable := #{lean_exc_table(frame['excTable'])} }"
    end

    def lean_aframe(frame)
      "{ code := #{lean_insn_list(frame['code'])}, stack := #{lean_val_list(frame['stack'])}, " \
        "locals := #{lean_val_list(frame['locals'])}, pc := #{Integer(frame['pc'])}, " \
        "block := #{lean_block(frame['block'])}, excTable := #{lean_exc_table(frame['excTable'])} }"
    end

    def lean_cstate_def(name, state)
      frames = state["cfp"].map { |frame| lean_cframe(frame) }.join(", ")
      "def #{name} : CVmExtState :=\n" \
        "  { cfp := [#{frames}], env := [], methods := #{lean_methods(state['methods'])},\n" \
        "    blocks := #{lean_blocks(state['blocks'])}, maxCfpDepth := #{Integer(state['maxCfpDepth'])},\n" \
        "    pendingExc := #{lean_option_val(state['pendingExc'])},\n" \
        "    pendingRescueTarget := #{lean_option_nat(state['pendingRescueTarget'])},\n" \
        "    inEnsure := #{state['inEnsure'] ? 'true' : 'false'} }\n"
    end

    def lean_astate_def(name, state)
      frames = state["frames"].map { |frame| lean_aframe(frame) }.join(", ")
      "def #{name} : AState :=\n" \
        "  { frames := [#{frames}], env := [], methods := #{lean_methods(state['methods'])},\n" \
        "    blocks := #{lean_blocks(state['blocks'])}, maxCfpDepth := #{Integer(state['maxCfpDepth'])},\n" \
        "    pendingExc := #{lean_option_val(state['pendingExc'])},\n" \
        "    pendingRescueTarget := #{lean_option_nat(state['pendingRescueTarget'])},\n" \
        "    inEnsure := #{state['inEnsure'] ? 'true' : 'false'} }\n"
    end

    def success_appendix(theorem, sim)
      c0 = sim[:concrete_initial]
      a0 = sim[:abstract_initial]
      cf = sim[:concrete_final]
      af = sim[:abstract_final]
      steps = sim[:steps]
      rv = sim[:concrete_return_value]
      lines = +"namespace DeepCrubyCVmExt\n\n"
      lines << lean_cstate_def("w195C0", c0) << "\n"
      lines << lean_astate_def("w195A0", a0) << "\n"
      lines << lean_cstate_def("w195CFinal", cf) << "\n"
      lines << lean_astate_def("w195AFinal", af) << "\n"
      lines << "theorem #{theorem} :\n"
      lines << "    refines w195C0 w195A0 = true ∧\n"
      lines << "    cRun #{steps} w195C0 = .ok w195CFinal ∧\n"
      lines << "    aRun #{steps} w195A0 = .ok w195AFinal ∧\n"
      lines << "    refines w195CFinal w195AFinal = true ∧\n"
      lines << "    cTopStack w195CFinal = some [#{lean_val(rv)}] ∧\n"
      lines << "    aTopStack w195AFinal = some [#{lean_val(rv)}] := by\n"
      lines << "  decide\n\n"
      lines << "end DeepCrubyCVmExt\n"
      lines
    end

    def stack_overflow_appendix(theorem, sim)
      c0 = sim[:concrete_initial]
      a0 = sim[:abstract_initial]
      c_pre = sim[:concrete_before_trap]
      a_pre = sim[:abstract_before_trap]
      steps = sim[:steps]
      lines = +"namespace DeepCrubyCVmExt\n\n"
      lines << lean_cstate_def("w195C0", c0) << "\n"
      lines << lean_astate_def("w195A0", a0) << "\n"
      lines << lean_cstate_def("w195CPreTrap", c_pre) << "\n"
      lines << lean_astate_def("w195APreTrap", a_pre) << "\n"
      lines << "theorem #{theorem} :\n"
      lines << "    refines w195C0 w195A0 = true ∧\n"
      lines << "    cRun #{steps} w195C0 = .error .stackLevelTooDeep ∧\n"
      lines << "    aRun #{steps} w195A0 = .error .stackLevelTooDeep ∧\n"
      lines << "    cRun #{steps - 1} w195C0 = .ok w195CPreTrap ∧\n"
      lines << "    aRun #{steps - 1} w195A0 = .ok w195APreTrap ∧\n"
      lines << "    refines w195CPreTrap w195APreTrap = true ∧\n"
      lines << "    w195CPreTrap.cfp.length = #{c_pre['cfp'].length} ∧\n"
      lines << "    w195CPreTrap.cfp.length <= w195CPreTrap.maxCfpDepth ∧\n"
      lines << "    cStep w195CPreTrap = .error .stackLevelTooDeep ∧\n"
      lines << "    aStep w195APreTrap = .error .stackLevelTooDeep := by\n"
      lines << "  decide\n\n"
      lines << "end DeepCrubyCVmExt\n"
      lines
    end

    def unmodeled_appendix(theorem, subsystem, unmodeled)
      first = Array(unmodeled).first || "opt_getconstant_path"
      lines = +"namespace DeepCrubyCVmExt\n\n"
      lines << "def w195UnmodeledSubsystem : String := \"#{lean_string(subsystem)}\"\n\n"
      lines << "def w195UnmodeledInstruction : String := \"#{lean_string(first)}\"\n\n"
      lines << "theorem #{theorem} :\n"
      lines << "    verifySubsystem .fiberCStackSwitch = .unknown ∧\n"
      lines << "    verifySubsystemName w195UnmodeledSubsystem = .unknown ∧\n"
      lines << "    w195UnmodeledInstruction = \"#{lean_string(first)}\" := by\n"
      lines << "  have h := unmodeled_cvm_ext_subsystem_fails_closed\n"
      lines << "  refine ⟨h.2.1, ?_, rfl⟩\n"
      lines << "  rw [w195UnmodeledSubsystem]\n"
      lines << "  exact h.2.2.2.2.2.1\n\n"
      lines << "end DeepCrubyCVmExt\n"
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
      checked["theorem"] = theorem if theorem
      checked["file"] = filename
      checked["sha256"] = digest
      checked
    rescue StandardError => error
      {"status" => "unknown", "reason" => "#{error.class}: #{error.message}", "file" => filename}
    end

    def verify_lean_text(dir, filename, text, theorem: nil)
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
        rows = spec.map { |entry| analyze(entry, output_dir) }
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
      File.write(File.join(output_dir, "deep_cruby_cvm_ext_result.json"), json, encoding: "UTF-8")
      File.write(File.join(output_dir, "result.json"), json, encoding: "UTF-8")
      puts JSON.generate(
        "scenario" => report["scenario"],
        "status" => report["status"],
        "reason" => report["reason"],
        "certificate" => report.dig("certificate", "status"),
        "full_cruby_c_codebase_unmodeled_subsystems" => "unknown",
        "c_compiler_tcb_gcc_clang" => "unknown",
        "native_thread_gvl_and_gc_compaction" => "unknown"
      )

      ok = if report["scenario"]
        report["status"] == "checked" && report.dig("certificate", "status") == "proved"
      else
        report["status"] == "checked"
      end
      ok ? 0 : 1
    rescue StandardError => error
      warn "error: #{error.class}: #{error.message}"
      1
    end
  end
end
