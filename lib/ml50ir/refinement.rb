# frozen_string_literal: true

require_relative "common"

module ML50IR
  # Validates a bounded reverse-conversion artifact: schema, representable
  # types, runtime guards, source hashes, Lean theorem bindings, Lean emission,
  # and execution of the emitted artifact on CRuby or GCC.
  class RefinementValidator
    TARGETS = %w[ruby c].freeze
    REQUIRED_THEOREMS = %w[
      ML50IR.Refinement.readback_compile
      ML50IR.Refinement.compile_sound
    ].freeze

    def initialize(root: ROOT)
      @root = root
    end

    def validate_file(path)
      artifact = ML50IR.read_json(path)
      validate(artifact, source_path: path)
    rescue JSON::ParserError => e
      rejected(File.basename(path), ["artifact:invalid_json: #{e.message}"], [])
    end

    def validate(artifact, source_path: nil)
      id = artifact["id"] || (source_path && File.basename(source_path)) || "unknown"
      reasons = []
      checks = []

      check = lambda do |name, ok, detail = nil|
        checks << { "name" => name, "status" => ok ? "passed" : "failed",
                    "detail" => ok ? nil : detail }.compact
        reasons << detail unless ok
      end

      check.call("schema_version", artifact["schema_version"] == 1,
                 "artifact:schema_version_must_be_1")
      check.call("id", artifact["id"].is_a?(String) && !artifact["id"].empty?,
                 "artifact:id_required")
      target = artifact["target"]
      check.call("target", TARGETS.include?(target), "artifact:unsupported_target:#{target.inspect}")
      return rejected(id, reasons, checks) unless reasons.empty?

      module_name = artifact["lean_module"]
      program = artifact["lean_program"]
      check.call("lean_module", module_name == "ML50IR.Refinement",
                 "artifact:lean_module_must_be_ML50IR.Refinement")
      check.call("lean_program", program.is_a?(String) &&
                 program.match?(/\AML50IR\.Refinement\.[A-Za-z_][A-Za-z0-9_']*\z/),
                 "artifact:invalid_lean_program")
      return rejected(id, reasons, checks) unless reasons.empty?

      arg_types = Array(artifact["arg_types"])
      result_type = artifact["result_type"]
      check.call("arg_types", arg_types.length == Array(artifact["args"]).length,
                 "artifact:arg_types_length_mismatch")
      type_errors = (arg_types + [result_type]).compact.reject { |type| type_supported?(target, type) }
      type_errors.each do |type|
        check.call("representable_type:#{type}", false, "nonrepresentable:#{target}:#{type}")
      end
      check.call("representable_types", type_errors.empty?, nil)
      return rejected(id, reasons, checks) unless reasons.empty?

      preconditions = Array(artifact["preconditions"])
      guards = Array(artifact["guards"])
      missing = preconditions.reject { |pre| guards.any? { |guard| same_guard?(pre, guard) } }
      check.call("runtime_guards", missing.empty?,
                 missing.empty? ? nil : "missing_runtime_guard:#{missing.map { |m| m['var'] }.join(',')}")
      if artifact["prop_erased"] == true || (artifact["erased_prop"].is_a?(String) && !artifact["erased_prop"].empty?)
        check.call("prop_erasure_guard", !guards.empty?,
                   guards.empty? ? "prop_erasure_requires_guard" : nil)
      end
      return rejected(id, reasons, checks) unless reasons.empty?

      hash_reasons = verify_hashes(artifact)
      check.call("source_sha256", hash_reasons.empty?, hash_reasons.empty? ? nil : hash_reasons.join("; ")) if artifact["source_sha256"]
      return rejected(id, reasons, checks) unless reasons.empty?

      theorem_reasons = verify_theorems(Array(artifact["theorems"]))
      check.call("theorem_binding", theorem_reasons.empty?, theorem_reasons.join("; "))
      return rejected(id, reasons, checks) unless reasons.empty?

      emit = lean_emit(artifact)
      check.call("lean_emit", emit["ok"], emit["reason"])
      return rejected(id, reasons, checks) unless reasons.empty?

      runtime = run_artifact(target, emit["source"])
      check.call("runtime_execution", runtime["ok"], runtime["reason"])
      return rejected(id, reasons, checks) unless reasons.empty?

      expected = artifact["expected_stdout"].to_s.strip
      observed = runtime["stdout"].to_s.strip
      check.call("observation_match", observed == expected,
                 observed == expected ? nil : "runtime_observation_mismatch: expected #{expected.inspect}, got #{observed.inspect}")
      return rejected(id, reasons, checks) unless reasons.empty?

      {
        "status" => "accepted",
        "id" => id,
        "target" => target,
        "checks" => checks,
        "emit_sha256" => ML50IR.sha256(emit["source"]),
        "runtime_stdout" => observed,
        "runtime_stdout_sha256" => ML50IR.sha256(observed),
        "runtime_stderr_sha256" => ML50IR.sha256(runtime["stderr"]),
        "commands" => runtime["commands"]
      }
    end

    private

    def rejected(id, reasons, checks)
      { "status" => "rejected", "id" => id, "reasons" => reasons.uniq, "checks" => checks }
    end

    def type_supported?(target, type)
      return false unless type.is_a?(String)

      case target
      when "c"
        type == "int"
      when "ruby"
        return true if %w[int bool string].include?(type)
        return type_supported?("ruby", type.sub(/\Aoption\s+/, "")) if type.start_with?("option ")
        return type_supported?("ruby", type.sub(/\Aarray\s+/, "")) if type.start_with?("array ")

        false
      else
        false
      end
    end

    def same_guard?(pre, guard)
      pre.all? { |key, value| guard[key] == value }
    end

    def verify_hashes(artifact)
      Array(artifact["source_sha256"]).flat_map do |relative, expected|
        path = File.join(@root, relative)
        next ["source_missing:#{relative}"] unless File.file?(path)

        actual = ML50IR.sha256_file(path)
        next [] if expected == actual || expected == "auto"

        ["source_hash_mismatch:#{relative}"]
      end
    end

    def verify_theorems(theorems)
      reasons = []
      missing_required = REQUIRED_THEOREMS - theorems
      reasons << "missing_required_theorem:#{missing_required.join(',')}" unless missing_required.empty?
      return reasons unless reasons.empty?

      ML50IR.ensure_lean_built!
      source = +"import ML50IR.Refinement\n"
      theorems.each { |theorem| source << "#check #{theorem}\n" }
      result = with_lean_file("theorems", source) do |path|
        ML50IR.run(["lake", "env", "lean", path], timeout: 120, chdir: @root)
      end
      return [] if result.success?

      first_error = result.stderr.lines.map(&:strip).reject(&:empty?).first
      reasons << "theorem_not_found:#{first_error}"
      reasons
    end

    def lean_emit(artifact)
      ML50IR.ensure_lean_built!
      program = artifact.fetch("lean_program")
      args = Array(artifact["args"]).each_with_index.map do |value, index|
        lean_value(value, Array(artifact["arg_types"])[index])
      end
      emitter = artifact["target"] == "c" ? "emitCProgram" : "emitRubyProgram"
      arg_list = "[#{args.join(', ')}]"
      source = <<~LEAN
        import ML50IR.Refinement
        #eval IO.print (match ML50IR.Refinement.#{emitter} #{program} #{arg_list} with
          | Except.ok s => s
          | Except.error e => "ERROR:" ++ e)
      LEAN

      result = with_lean_file("emit", source) do |path|
        ML50IR.run(["lake", "env", "lean", path], timeout: 120, chdir: @root)
      end
      return { "ok" => false, "reason" => "lean_emit_timeout" } if result.timed_out
      return { "ok" => false, "reason" => "lean_emit_failed:#{result.stderr.strip[0, 500]}" } unless result.success?

      emitted = result.stdout
      return { "ok" => false, "reason" => "emitter_rejected:#{emitted.sub(/\AERROR:/, '').strip}" } if emitted.start_with?("ERROR:")

      { "ok" => true, "source" => emitted, "command" => result.to_h }
    end

    def lean_value(value, type)
      case type
      when "int" then "ML50IR.Refinement.Value.int #{Integer(value)}"
      when "bool" then "ML50IR.Refinement.Value.bool #{value == true ? 'true' : 'false'}"
      when "string" then "ML50IR.Refinement.Value.string #{value.to_s.inspect}"
      else
        raise ArgumentError, "unsupported artifact argument type #{type.inspect}"
      end
    end

    def run_artifact(target, source)
      case target
      when "ruby" then run_ruby(source)
      when "c" then run_c(source)
      else { "ok" => false, "reason" => "artifact:unsupported_target" }
      end
    end

    def run_ruby(source)
      FileUtils.mkdir_p(File.join(@root, "tmp"))
      dir = File.join(@root, "tmp", "ml50ir-refine-#{Process.pid}-#{rand(1_000_000)}")
      FileUtils.mkdir_p(dir)
      script = File.join(dir, "artifact.rb")
      File.write(script, source)
      result = ML50IR.run([RbConfig.ruby, script], timeout: 30, chdir: dir)
      {
        "ok" => result.success?,
        "reason" => result.success? ? nil : "runtime_error:#{result.stderr.strip[0, 500]}",
        "stdout" => result.stdout,
        "stderr" => result.stderr,
        "commands" => [result.to_h]
      }
    ensure
      FileUtils.rm_rf(dir) if dir
    end

    def run_c(source)
      return { "ok" => false, "reason" => "runtime_unavailable:wsl" } unless ML50IR.wsl_available?

      dir = File.join(@root, "tmp", "ml50ir-refine-c-#{Process.pid}-#{rand(1_000_000)}")
      FileUtils.mkdir_p(dir)
      File.write(File.join(dir, "artifact.c"), source)
      wsl_dir = ML50IR.wsl_path(dir)
      compile = ML50IR.wsl_bash(
        "cd #{wsl_dir} && gcc -fsanitize=address,undefined -fno-omit-frame-pointer -g -O0 artifact.c -o artifact",
        timeout: 120
      )
      commands = [compile.to_h]
      unless compile.success?
        return { "ok" => false, "reason" => "compile_error:#{compile.stderr.strip[0, 500]}",
                 "stdout" => "", "stderr" => compile.stderr, "commands" => commands }
      end

      run = ML50IR.wsl_bash(
        "cd #{wsl_dir} && ASAN_OPTIONS=detect_leaks=0:abort_on_error=1 ./artifact",
        timeout: 30
      )
      commands << run.to_h
      sanitizer = run.stderr.match?(/AddressSanitizer|runtime error:/)
      {
        "ok" => run.success? && !sanitizer,
        "reason" => if sanitizer
                      "runtime_ub:#{run.stderr.lines.grep(/AddressSanitizer|runtime error/).first&.strip}"
                    elsif !run.success?
                      "runtime_error:#{run.stderr.strip[0, 500]}"
                    end,
        "stdout" => run.stdout,
        "stderr" => run.stderr,
        "commands" => commands
      }
    ensure
      FileUtils.rm_rf(dir) if dir
    end

    def with_lean_file(prefix, source)
      dir = File.join(@root, "tmp", "ml50ir-lean-#{prefix}-#{Process.pid}-#{rand(1_000_000)}")
      FileUtils.mkdir_p(dir)
      path = File.join(dir, "#{prefix}.lean")
      File.write(path, source)
      yield path
    ensure
      FileUtils.rm_rf(dir) if dir
    end
  end
end
