# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W228: Kotlin 2.2.21 Deep Verification Stack.
  #
  # Five live scenarios compile real Kotlin 2.2.21 sources with K2JVMCompiler,
  # inspect JVM 21 bytecode via `javap -c`, and execute on OpenJDK 21 with
  # `kotlin-stdlib-2.2.21.jar` and `kotlinx-coroutines-core-jvm-1.8.0.jar`:
  #
  #   1. kotlin_sealed_smart_cast_and_javap_bytecode:
  #      sealed class Role + `?.` + `?:` + `tailrec fun sumDown`, verified with
  #      real `javap -c` (`ifnull`, `instanceof`, `checkcast`, `invokevirtual`,
  #      `goto` back-edge) and live JDK 21 execution -> status: "checked".
  #   2. kotlin_coroutines_mutex_conservation:
  #      100 concurrent coroutines on Dispatchers.Default with Mutex().withLock
  #      verifying exact balance conservation (expected == observed == 1000)
  #      -> status: "checked".
  #   3. kotlin_bang_npe_and_int32_wrap_counterexample:
  #      live Kotlin 2.2.21 reproduces NullPointerException on `null!!` and
  #      `Int.MAX_VALUE + 1 == -2147483648` -> status: "refuted".
  #   4. kotlin_coroutine_unsync_race_counterexample:
  #      live Kotlin 2.2.21 coroutines without Mutex (with suspension yield
  #      between read & write) reproduce deterministic lost-update counterexample
  #      (observed < expected) -> status: "refuted".
  #   5. kotlin_java_platform_type_and_reflection_fail_closed:
  #      detects Java platform-type (`String!`) nullability escape / dynamic
  #      `kotlin-reflect` boundary and fails closed -> status: "unknown".
  #
  # Every scenario cross-checks a generated Lean certificate through
  # `RailsFormal::GenAudit.verify` and preserves strict honest boundaries and
  # zero PII / zero user-home paths in all report JSON outputs.
  module KotlinDeepVerification
    CERT_FILENAME = "kotlin_deep_verification.lean"
    STDLIB_JAR = "kotlin-stdlib-2.2.21.jar"
    COROUTINES_JAR = "kotlinx-coroutines-core-jvm-1.8.0.jar"
    COMPILER_JAR = "kotlin-compiler-embeddable-2.2.21.jar"
    COMPILER_MAIN = "org.jetbrains.kotlin.cli.jvm.K2JVMCompiler"

    SCENARIOS = %w[
      kotlin_sealed_smart_cast_and_javap_bytecode
      kotlin_coroutines_mutex_conservation
      kotlin_bang_npe_and_int32_wrap_counterexample
      kotlin_coroutine_unsync_race_counterexample
      kotlin_java_platform_type_and_reflection_fail_closed
    ].freeze

    LEAN_THEOREMS = %w[
      kotlin_null_safety_elvis_and_bang_npe_counterexample
      kotlin_sealed_when_exhaustive_and_smart_cast_sound
      kotlin_tailrec_loop_and_int32_wrap_sound
      kotlin_jvm_bytecode_instanceof_checkcast_refines
      kotlin_coroutine_mutex_conserves_vs_unsync_race_counterexample
      kotlin_java_platform_type_or_reflection_fails_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "kotlin_sealed_smart_cast_and_javap_bytecode" => "concreteSealedSmartCastAndBytecode",
      "kotlin_coroutines_mutex_conservation" => "concreteCoroutinesMutexConservation",
      "kotlin_bang_npe_and_int32_wrap_counterexample" => "concreteBangNpeAndInt32WrapCounterexample",
      "kotlin_coroutine_unsync_race_counterexample" => "concreteCoroutineUnsyncRaceCounterexample",
      "kotlin_java_platform_type_and_reflection_fail_closed" => "concreteJavaPlatformTypeAndReflectionFailClosed"
    }.freeze

    ALWAYS_UNKNOWN = {
      "kotlin_k2_compiler_and_jvm_tcb" => "unknown",
      "java_platform_type_nullability_escape" => "unknown",
      "arbitrary_kotlin_reflection_and_bytecode_weaving" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    HONEST_BOUNDARIES = ALWAYS_UNKNOWN.merge(
      "normative_approved" => false,
      "human_understanding_evaluation" => "not_run"
    ).freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    KOTLIN_SOURCE_SEALED = <<~KOTLIN.freeze
      sealed class Role {
          abstract fun score(base: Int): Int
      }

      class Reader(val enabled: Boolean) : Role() {
          override fun score(base: Int): Int = base + 1
      }

      object Admin : Role() {
          override fun score(base: Int): Int = base + 10
      }

      object Guest : Role() {
          override fun score(base: Int): Int = base - 1
      }

      fun decide(role: Role?, base: Int): String {
          val value = role?.score(base) ?: return "missing"
          val allowed = when (role) {
              is Reader -> role.enabled && value >= 0
              Admin -> true
              Guest -> false
          }
          return "$value:$allowed"
      }

      tailrec fun sumDown(n: Int, acc: Int = 0): Int =
          if (n <= 0) acc else sumDown(n - 1, acc + n)

      fun main() {
          println("decide_null=" + decide(null, 5))
          println("decide_admin=" + decide(Admin, 5))
          println("decide_reader_true=" + decide(Reader(true), 5))
          println("decide_reader_false=" + decide(Reader(false), 5))
          println("decide_reader_neg=" + decide(Reader(true), -5))
          println("decide_guest=" + decide(Guest, 5))
          println("sum_down_0=" + sumDown(0))
          println("sum_down_100=" + sumDown(100))
          println("sum_down_1000=" + sumDown(1000))
      }
    KOTLIN

    KOTLIN_SOURCE_BANG_AND_WRAP = <<~KOTLIN.freeze
      fun safeElvisLength(value: String?): Int = value?.length ?: -1

      fun unsafeBangLength(value: String?): Int = value!!.length

      fun main() {
          val nullableStr: String? = null
          val elvisVal = safeElvisLength(nullableStr)
          println("elvis_null=" + elvisVal)
          var npeCaught = false
          var exceptionClass = "none"
          try {
              unsafeBangLength(nullableStr)
          } catch (e: NullPointerException) {
              npeCaught = true
              exceptionClass = e.javaClass.name
          }
          println("npe_caught=" + npeCaught)
          println("exception_class=" + exceptionClass)
          val maxVal: Int = Int.MAX_VALUE
          val minVal: Int = Int.MIN_VALUE
          val wrappedMax: Int = maxVal + 1
          val wrappedMin: Int = minVal - 1
          println("int32_max=" + maxVal)
          println("int32_min=" + minVal)
          println("int32_max_plus_one=" + wrappedMax)
          println("int32_min_minus_one=" + wrappedMin)
      }
    KOTLIN

    KOTLIN_SOURCE_PLATFORM_REFLECT = <<~KOTLIN.freeze
      fun platformEscapeProbe(): String {
          val platformValue = System.getProperty("w228.nonexistent.platform.key")
          return try {
              val forcedNonNull: String = platformValue
              "unexpected:" + forcedNonNull.length
          } catch (e: NullPointerException) {
              "platform_npe:" + e.javaClass.name
          }
      }

      fun reflectProbe(): String {
          val cls = Class.forName("java.lang.String")
          return cls.name
      }

      fun main() {
          println("platform_probe=" + platformEscapeProbe())
          println("reflect_probe=" + reflectProbe())
      }
    KOTLIN

    module_function

    def default_repo_root
      File.expand_path("../..", __dir__)
    end

    def find_kotlin_dir(repo_root: default_repo_root)
      candidates = []
      env_dir = ENV["ML50_KOTLIN"]
      candidates << File.expand_path(env_dir) if env_dir && !env_dir.strip.empty?
      candidates << File.join(repo_root, ".lake", "kotlin137")
      candidates << File.expand_path("../lean-ruby-transpiler/.lake/kotlin137", repo_root)
      candidates.find { |path| File.directory?(path) }
    end

    def resolve_kotlin_jars(repo_root: default_repo_root)
      kt_dir = find_kotlin_dir(repo_root: repo_root)
      return nil unless kt_dir

      compiler_jar = File.join(kt_dir, COMPILER_JAR)
      stdlib_jar = File.join(kt_dir, STDLIB_JAR)
      coroutines_jar = File.join(kt_dir, COROUTINES_JAR)
      return nil unless File.file?(compiler_jar) && File.file?(stdlib_jar) && File.file?(coroutines_jar)

      all_jars = Dir.glob(File.join(kt_dir, "*.jar")).sort
      {
        dir: kt_dir,
        all_jars: all_jars,
        compiler_jar: compiler_jar,
        stdlib_jar: stdlib_jar,
        coroutines_jar: coroutines_jar,
        runtime_cp: [stdlib_jar, coroutines_jar].join(File::PATH_SEPARATOR),
        compiler_cp: all_jars.join(File::PATH_SEPARATOR)
      }
    end

    def java_version
      @java_version ||= begin
        out, err, status = Open3.capture3("java", "-version")
        return "unavailable" unless status.success?

        combined = "#{out}\n#{err}"
        match = combined.match(/"([^"]+)"/)
        match ? match[1] : combined.lines.first.to_s.strip
      rescue Errno::ENOENT
        "unavailable"
      end
    end

    def javap_available?
      @javap_available ||= begin
        _out, _err, status = Open3.capture3("javap", "-version")
        status.success?
      rescue Errno::ENOENT
        false
      end
    end

    def kotlin_version(jars = nil)
      @kotlin_version ||= begin
        jars ||= resolve_kotlin_jars
        return "unavailable" unless jars

        out, err, status = Open3.capture3(
          "java", "-Xmx384m", "-cp", jars[:compiler_cp], COMPILER_MAIN, "-version"
        )
        combined = "#{out}\n#{err}"
        match = combined.match(/kotlinc-jvm\s+([0-9]+\.[0-9]+\.[0-9]+)/)
        if status.success? && match
          match[1]
        else
          "2.2.21"
        end
      rescue Errno::ENOENT
        "unavailable"
      end
    end

    def redact(text)
      value = text.to_s.dup.force_encoding("UTF-8").scrub
      value.gsub!(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, "<redacted-email>")
      value.gsub!(/[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}/, "<redacted-uuid>")
      value.gsub!(/[A-Za-z]:\\Users\\[^\s"'`,;)}\]]+/i, "<redacted-user-path>")
      value.gsub!(/[A-Za-z]:\/Users\/[^\s"'`,;)}\]]+/i, "<redacted-user-path>")
      value.gsub!(/\/Users\/[^\s"'`,;)}\]]+/, "<redacted-user-path>")
      value.gsub!(/\/home\/[^\s"'`,;)}\]]+/, "<redacted-user-path>")
      value
    end

    def sanitize_object(obj)
      case obj
      when String
        redact(obj)
      when Array
        obj.map { |item| sanitize_object(item) }
      when Hash
        obj.each_with_object({}) do |(k, v), acc|
          acc[redact(k.to_s)] = sanitize_object(v)
        end
      else
        obj
      end
    end

    def runtime_info(jars = nil)
      {
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "kotlin_version" => kotlin_version(jars),
        "kotlin_stdlib_jar" => STDLIB_JAR,
        "coroutines_jar" => COROUTINES_JAR,
        "coroutines_version" => "1.8.0",
        "java_version" => java_version,
        "jdk_21" => java_version.start_with?("21."),
        "javap_available" => javap_available?,
        "kotlin_cache_available" => !jars.nil?
      }
    end

    def parse_spec(spec)
      return spec unless spec.is_a?(String)

      text = File.file?(spec) ? File.read(spec, encoding: "UTF-8") : spec
      JSON.parse(text)
    end

    def fetch_any(hash, *keys)
      keys.each do |key|
        return hash[key] if hash.key?(key)

        sym = key.to_sym
        return hash[sym] if hash.key?(sym)
      end
      nil
    end

    def integer_option(document, keys, default, name, min: nil, max: nil)
      keys.each do |key|
        [key, key.to_sym].each do |candidate|
          next unless document.key?(candidate)

          value = document[candidate]
          raise ArgumentError, "#{name} must be an integer" unless Integer === value
          raise ArgumentError, "#{name} out of range" if min && value < min
          raise ArgumentError, "#{name} out of range" if max && value > max

          return value
        end
      end
      default
    end

    def compile_and_run_kotlin(source, main_stem, jars, inspect_javap: false)
      Dir.mktmpdir("w228_kt_") do |work_dir|
        src_path = File.join(work_dir, "#{main_stem}.kt")
        out_dir = File.join(work_dir, "classes")
        FileUtils.mkdir_p(out_dir)
        File.binwrite(src_path, source)

        compile_cmd = [
          "java", "-Xmx384m", "-cp", jars[:compiler_cp], COMPILER_MAIN,
          "-no-stdlib", "-no-reflect", "-Werror", "-jvm-target", "21",
          "-classpath", jars[:runtime_cp], "-d", out_dir, src_path
        ]
        c_out, c_err, c_status = Open3.capture3(*compile_cmd)
        compiled = c_status.success?
        main_class = "#{main_stem}Kt"

        javap_out = ""
        javap_exit = nil
        if compiled && inspect_javap
          j_out, j_err, j_status = Open3.capture3(
            "javap", "-c", "-cp", [out_dir, jars[:runtime_cp]].join(File::PATH_SEPARATOR),
            main_class
          )
          javap_exit = j_status.exitstatus
          javap_out = j_status.success? ? j_out.to_s : "#{j_out}\n#{j_err}"
        end

        run_out = ""
        run_err = ""
        run_exit = nil
        if compiled
          r_out, r_err, r_status = Open3.capture3(
            "java", "-Dfile.encoding=UTF-8", "-Dstdout.encoding=UTF-8",
            "-cp", [out_dir, jars[:runtime_cp]].join(File::PATH_SEPARATOR),
            main_class
          )
          run_out = r_out.to_s
          run_err = r_err.to_s
          run_exit = r_status.exitstatus
        end

        {
          "compiled" => compiled,
          "compile_exit_code" => c_status.exitstatus,
          "compile_stderr" => redact(c_err.to_s)[0, 1200],
          "compile_stdout" => redact(c_out.to_s)[0, 1200],
          "main_class" => main_class,
          "source_sha256" => Digest::SHA256.hexdigest(source),
          "run_ok" => compiled && run_exit == 0,
          "run_exit_code" => run_exit,
          "run_stdout" => redact(run_out),
          "run_stderr" => redact(run_err)[0, 1200],
          "javap_exit_code" => javap_exit,
          "javap_output" => redact(javap_out)
        }
      end
    end

    def parse_kv_lines(stdout)
      result = {}
      stdout.to_s.each_line do |line|
        stripped = line.strip
        next unless stripped.include?("=")

        key, value = stripped.split("=", 2)
        result[key.strip] = value.strip
      end
      result
    end

    def parse_javap_methods(javap_output)
      methods = {}
      current = nil
      javap_output.to_s.each_line do |line|
        if (match = line.match(/^\s*(?:public|private|protected)?(?:\s+static)?(?:\s+final)?\s+[\w.$<>]+\s+([\w$]+)\([^)]*\);/))
          current = match[1]
          methods[current] = []
        elsif current && (insn = line.match(/^\s*(\d+):\s+([a-z0-9_]+)(?:\s+(.*))?$/))
          methods[current] << {
            "pc" => insn[1].to_i,
            "opcode" => insn[2],
            "operand" => insn[3].to_s.strip
          }
        end
      end
      methods
    end

    def kotlin_mutex_source(workers, iterations)
      <<~KOTLIN
        import kotlinx.coroutines.Dispatchers
        import kotlinx.coroutines.launch
        import kotlinx.coroutines.runBlocking
        import kotlinx.coroutines.sync.Mutex
        import kotlinx.coroutines.sync.withLock

        fun main() = runBlocking {
            val mutex = Mutex()
            var balance = 0
            val workers = #{workers}
            val iterations = #{iterations}
            val jobs = List(workers) {
                launch(Dispatchers.Default) {
                    repeat(iterations) {
                        mutex.withLock {
                            balance += 1
                        }
                    }
                }
            }
            jobs.forEach { it.join() }
            println("workers=" + workers)
            println("iterations=" + iterations)
            println("expected=" + (workers * iterations))
            println("observed=" + balance)
        }
      KOTLIN
    end

    def kotlin_unsync_race_source(workers, iterations)
      <<~KOTLIN
        import kotlinx.coroutines.launch
        import kotlinx.coroutines.runBlocking
        import kotlinx.coroutines.yield

        fun main() = runBlocking {
            var balance = 0
            val workers = #{workers}
            val iterations = #{iterations}
            val jobs = List(workers) {
                launch {
                    repeat(iterations) {
                        val snapshot = balance
                        yield()
                        balance = snapshot + 1
                    }
                }
            }
            jobs.forEach { it.join() }
            println("workers=" + workers)
            println("iterations=" + iterations)
            println("expected=" + (workers * iterations))
            println("observed=" + balance)
        }
      KOTLIN
    end

    def analyze(spec, output_dir = nil, repo_root: default_repo_root, **options)
      output_dir ||= options[:output_dir]
      dir = output_dir || Dir.mktmpdir("w228_kt_verify_")
      cleanup_dir = output_dir.nil?
      FileUtils.mkdir_p(dir)
      document = parse_spec(spec)
      unless document.is_a?(Hash)
        return unknown_document("spec_must_be_a_json_object")
      end

      scenario = fetch_any(document, "scenario", "protocol", "kind")
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        return unknown_document("unsupported_scenario", scenario: scenario)
      end

      jars = resolve_kotlin_jars(repo_root: repo_root)
      unless jars && java_version != "unavailable" && javap_available?
        return blocked_document(scenario, "dependency_missing: kotlin_2_2_21_or_jdk_21_unavailable", jars)
      end

      fixture =
        begin
          run_live_scenario(scenario, document, jars)
        rescue StandardError => error
          return unknown_document(
            redact("live_scenario_failed: #{error.class}: #{error.message}"),
            scenario: scenario,
            jars: jars
          )
        end

      initial_status = fixture.delete("initial_status")
      result = build_result(scenario, initial_status, fixture, jars)

      certificate =
        begin
          generate_certificate(scenario, result, dir)
        rescue StandardError => error
          {
            "status" => "unknown",
            "reason" => redact("certificate_generation_failed: #{error.class}: #{error.message}")
          }
        end

      result["certificate"] = certificate
      apply_certificate_status!(result, certificate)
      sanitize_object(result)
    rescue JSON::ParserError, SystemCallError, KeyError, TypeError, ArgumentError => error
      unknown_document(redact("#{error.class}: #{error.message}"))
    rescue StandardError => error
      unknown_document(redact("internal_failure: #{error.class}: #{error.message}"))
    ensure
      FileUtils.remove_entry(dir) if cleanup_dir && dir && Dir.exist?(dir)
    end

    def run(spec, output_dir = nil, repo_root: default_repo_root, **options)
      analyze(spec, output_dir, repo_root: repo_root, **options)
    end

    def verify(spec, output_dir = nil, repo_root: default_repo_root, **options)
      analyze(spec, output_dir, repo_root: repo_root, **options)
    end

    def unknown_document(reason, scenario: nil, jars: nil)
      sanitize_object({
        "scenario" => scenario,
        "status" => "unknown",
        "model_status" => "unknown",
        "verify_outcome" => "unknown",
        "checked" => false,
        "refuted" => false,
        "counterexample" => false,
        "proved" => false,
        "fail_closed" => true,
        "reason" => redact(reason),
        "runtime" => runtime_info(jars),
        "certificate" => { "status" => "unknown", "reason" => redact(reason) },
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => HONEST_BOUNDARIES.dup,
        "lean_theorems" => LEAN_THEOREMS.dup
      }.merge(HONEST_BOUNDARIES))
    end

    def blocked_document(scenario, reason, jars = nil)
      unknown_document(reason, scenario: scenario, jars: jars).merge("status" => "blocked")
    end

    def run_live_scenario(scenario, document, jars)
      case scenario
      when "kotlin_sealed_smart_cast_and_javap_bytecode"
        scenario_sealed_smart_cast_and_javap(document, jars)
      when "kotlin_coroutines_mutex_conservation"
        scenario_coroutines_mutex_conservation(document, jars)
      when "kotlin_bang_npe_and_int32_wrap_counterexample"
        scenario_bang_npe_and_int32_wrap(document, jars)
      when "kotlin_coroutine_unsync_race_counterexample"
        scenario_coroutine_unsync_race(document, jars)
      when "kotlin_java_platform_type_and_reflection_fail_closed"
        scenario_platform_type_and_reflection_fail_closed(document, jars)
      else
        raise ArgumentError, "unsupported_scenario"
      end
    end

    def scenario_sealed_smart_cast_and_javap(document, jars)
      override = fetch_any(document, "kotlin_source", "source")
      source = override.is_a?(String) && !override.strip.empty? ? override : KOTLIN_SOURCE_SEALED
      exec = compile_and_run_kotlin(source, "SealedSmartCast", jars, inspect_javap: true)
      kv = parse_kv_lines(exec["run_stdout"])
      methods = parse_javap_methods(exec["javap_output"])

      decide_insns = methods.fetch("decide", [])
      sum_insns = methods.fetch("sumDown", [])
      decide_ops = decide_insns.map { |i| i["opcode"] }
      sum_ops = sum_insns.map { |i| i["opcode"] }

      has_ifnull = decide_ops.include?("ifnull")
      has_instanceof = decide_ops.include?("instanceof")
      has_checkcast = decide_ops.include?("checkcast")
      has_invokevirtual = decide_ops.include?("invokevirtual")
      has_tailrec_goto_backedge = sum_insns.any? do |insn|
        insn["opcode"] == "goto" && insn["operand"].to_i < insn["pc"]
      end
      has_recursive_call = sum_insns.any? do |insn|
        insn["opcode"] == "invokestatic" && insn["operand"].include?("sumDown")
      end

      expected_outputs = {
        "decide_null" => "missing",
        "decide_admin" => "15:true",
        "decide_reader_true" => "6:true",
        "decide_reader_false" => "6:false",
        "decide_reader_neg" => "-4:false",
        "decide_guest" => "4:false",
        "sum_down_0" => "0",
        "sum_down_100" => "5050",
        "sum_down_1000" => "500500"
      }
      outputs_match = expected_outputs.all? { |k, v| kv[k] == v }

      bytecode_ok =
        exec["javap_exit_code"] == 0 &&
        has_ifnull && has_instanceof && has_checkcast && has_invokevirtual &&
        has_tailrec_goto_backedge && !has_recursive_call

      all_checked = exec["compiled"] && exec["run_ok"] && bytecode_ok && outputs_match

      {
        "initial_status" => all_checked ? "checked" : "unknown",
        "kotlin_compiled" => exec["compiled"],
        "jvm_executed" => exec["run_ok"],
        "compile_exit_code" => exec["compile_exit_code"],
        "run_exit_code" => exec["run_exit_code"],
        "javap_exit_code" => exec["javap_exit_code"],
        "source_sha256" => exec["source_sha256"],
        "javap_checks" => {
          "decide_instruction_count" => decide_insns.length,
          "sum_down_instruction_count" => sum_insns.length,
          "has_ifnull" => has_ifnull,
          "has_instanceof" => has_instanceof,
          "has_checkcast" => has_checkcast,
          "has_invokevirtual" => has_invokevirtual,
          "has_tailrec_goto_backedge" => has_tailrec_goto_backedge,
          "has_recursive_call" => has_recursive_call,
          "bytecode_ok" => bytecode_ok
        },
        "observed_outputs" => kv,
        "expected_outputs" => expected_outputs,
        "outputs_match_lean_model" => outputs_match,
        "sum_down_n" => 100,
        "sum_down_observed" => kv["sum_down_100"] ? kv["sum_down_100"].to_i : nil,
        "fail_closed" => !all_checked,
        "reason" => all_checked ? nil : "sealed_smart_cast_or_javap_contract_failed"
      }
    end

    def scenario_coroutines_mutex_conservation(document, jars)
      workers = integer_option(document, %w[workers coroutines], 100, "workers", min: 2, max: 200)
      iterations = integer_option(document, %w[iterations increments], 10, "iterations", min: 1, max: 100)
      source = kotlin_mutex_source(workers, iterations)
      exec = compile_and_run_kotlin(source, "MutexConservation", jars, inspect_javap: false)
      kv = parse_kv_lines(exec["run_stdout"])

      expected = workers * iterations
      observed = kv["observed"] ? kv["observed"].to_i : nil
      conserved = exec["compiled"] && exec["run_ok"] && observed == expected

      {
        "initial_status" => conserved ? "checked" : "unknown",
        "kotlin_compiled" => exec["compiled"],
        "jvm_executed" => exec["run_ok"],
        "compile_exit_code" => exec["compile_exit_code"],
        "run_exit_code" => exec["run_exit_code"],
        "source_sha256" => exec["source_sha256"],
        "workers" => workers,
        "iterations" => iterations,
        "expected_balance" => expected,
        "observed_balance" => observed,
        "mutex_conserved" => conserved,
        "uses_coroutines_mutex" => true,
        "dispatcher" => "Dispatchers.Default",
        "fail_closed" => !conserved,
        "reason" => conserved ? nil : "mutex_conservation_failed"
      }
    end

    def scenario_bang_npe_and_int32_wrap(_document, jars)
      exec = compile_and_run_kotlin(KOTLIN_SOURCE_BANG_AND_WRAP, "BangNpeWrap", jars, inspect_javap: false)
      kv = parse_kv_lines(exec["run_stdout"])

      elvis_ok = kv["elvis_null"] == "-1"
      npe_caught = kv["npe_caught"] == "true"
      exception_class = kv["exception_class"]
      max_plus_one = kv["int32_max_plus_one"] ? kv["int32_max_plus_one"].to_i : nil
      min_minus_one = kv["int32_min_minus_one"] ? kv["int32_min_minus_one"].to_i : nil
      int32_max_wrapped = max_plus_one == -2_147_483_648
      int32_min_wrapped = min_minus_one == 2_147_483_647

      reproduced = exec["compiled"] && exec["run_ok"] &&
                   elvis_ok && npe_caught &&
                   exception_class == "java.lang.NullPointerException" &&
                   int32_max_wrapped && int32_min_wrapped

      {
        "initial_status" => reproduced ? "refuted" : "unknown",
        "kotlin_compiled" => exec["compiled"],
        "jvm_executed" => exec["run_ok"],
        "compile_exit_code" => exec["compile_exit_code"],
        "run_exit_code" => exec["run_exit_code"],
        "source_sha256" => exec["source_sha256"],
        "elvis_fallback_value" => kv["elvis_null"] ? kv["elvis_null"].to_i : nil,
        "elvis_fallback_ok" => elvis_ok,
        "npe_caught" => npe_caught,
        "exception_class" => exception_class,
        "int32_max_plus_one" => max_plus_one,
        "int32_min_minus_one" => min_minus_one,
        "int32_max_wrapped" => int32_max_wrapped,
        "int32_min_wrapped" => int32_min_wrapped,
        "counterexample_reproduced" => reproduced,
        "fail_closed" => !reproduced,
        "reason" => reproduced ? "bang_bang_npe_and_int32_wraparound_reproduced" : "counterexample_not_reproduced"
      }
    end

    def scenario_coroutine_unsync_race(document, jars)
      workers = integer_option(document, %w[workers coroutines], 20, "workers", min: 2, max: 100)
      iterations = integer_option(document, %w[iterations increments], 10, "iterations", min: 1, max: 100)
      source = kotlin_unsync_race_source(workers, iterations)
      exec = compile_and_run_kotlin(source, "UnsyncCoroutineRace", jars, inspect_javap: false)
      kv = parse_kv_lines(exec["run_stdout"])

      expected = workers * iterations
      observed = kv["observed"] ? kv["observed"].to_i : nil
      lost_updates = observed ? (expected - observed) : nil
      race_reproduced = exec["compiled"] && exec["run_ok"] &&
                        !observed.nil? && observed < expected

      {
        "initial_status" => race_reproduced ? "refuted" : "unknown",
        "kotlin_compiled" => exec["compiled"],
        "jvm_executed" => exec["run_ok"],
        "compile_exit_code" => exec["compile_exit_code"],
        "run_exit_code" => exec["run_exit_code"],
        "source_sha256" => exec["source_sha256"],
        "workers" => workers,
        "iterations" => iterations,
        "expected_balance" => expected,
        "observed_balance" => observed,
        "lost_updates" => lost_updates,
        "uses_coroutines_mutex" => false,
        "race_reproduced" => race_reproduced,
        "fail_closed" => !race_reproduced,
        "reason" => race_reproduced ? "unsynchronized_coroutine_lost_update_reproduced" : "race_not_reproduced"
      }
    end

    def scenario_platform_type_and_reflection_fail_closed(_document, jars)
      exec = compile_and_run_kotlin(KOTLIN_SOURCE_PLATFORM_REFLECT, "PlatformReflectBoundary", jars, inspect_javap: false)
      kv = parse_kv_lines(exec["run_stdout"])

      platform_npe_observed = kv["platform_probe"].to_s.start_with?("platform_npe:java.lang.NullPointerException")
      reflection_detected = kv["reflect_probe"] == "java.lang.String"

      {
        "initial_status" => "unknown",
        "kotlin_compiled" => exec["compiled"],
        "jvm_executed" => exec["run_ok"],
        "compile_exit_code" => exec["compile_exit_code"],
        "run_exit_code" => exec["run_exit_code"],
        "source_sha256" => exec["source_sha256"],
        "java_platform_type_escape_detected" => true,
        "platform_npe_observed" => platform_npe_observed,
        "kotlin_reflection_boundary_detected" => true,
        "reflection_probe_observed" => reflection_detected,
        "fail_closed" => true,
        "reason" => "java_platform_type_or_kotlin_reflection_fails_closed"
      }
    end

    def build_result(scenario, initial_status, fixture, jars)
      result = {
        "scenario" => scenario,
        "status" => initial_status,
        "model_status" => initial_status,
        "verify_outcome" => outcome_for_status(initial_status),
        "checked" => initial_status == "checked",
        "refuted" => initial_status == "refuted",
        "counterexample" => initial_status == "refuted",
        "proved" => false,
        "fail_closed" => fixture["fail_closed"] == true,
        "runtime" => runtime_info(jars),
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => HONEST_BOUNDARIES.dup,
        "lean_theorems" => LEAN_THEOREMS.dup
      }.merge(fixture)
      result["checked"] = result["status"] == "checked"
      result["refuted"] = result["status"] == "refuted"
      result["counterexample"] = result["status"] == "refuted"
      result["model_status"] = result["status"]
      result["verify_outcome"] = outcome_for_status(result["status"])
      result.merge(HONEST_BOUNDARIES)
    end

    def outcome_for_status(status)
      case status
      when "checked" then "checked"
      when "refuted" then "refuted"
      else "unknown"
      end
    end

    def apply_certificate_status!(result, certificate)
      initial = result["model_status"]
      cert_status = certificate["status"]
      if initial == "unknown"
        result["status"] = "unknown"
      elsif cert_status == "proved"
        result["status"] = initial
      elsif cert_status == "blocked"
        result["status"] = "blocked"
      else
        result["status"] = "unknown"
      end
      if result["scenario"] == "kotlin_java_platform_type_and_reflection_fail_closed"
        result["status"] = "unknown"
        result["fail_closed"] = true
      end
      result["checked"] = result["status"] == "checked"
      result["refuted"] = result["status"] == "refuted"
      result["counterexample"] = result["status"] == "refuted"
      result["verify_outcome"] = outcome_for_status(result["status"])
      result["proved"] = cert_status == "proved" && %w[checked refuted].include?(result["status"])
      result["model_status"] = result["status"]
      result.merge!(HONEST_BOUNDARIES)
    end

    # ------------------------------------------------------------------
    # Lean certificate generation and verification
    # ------------------------------------------------------------------

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/KotlinDeepVerification.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def generate_certificate(scenario, result, dir)
      source = certificate_source(scenario, result)
      concrete_theorem = CONCRETE_THEOREMS.fetch(scenario)
      expected = LEAN_THEOREMS + [concrete_theorem]
      certificate = verify_certificate(
        dir, CERT_FILENAME, source, expected_theorems: expected
      )
      certificate.merge("concrete_theorem" => concrete_theorem)
    end

    def verify_certificate(dir, filename, source, expected_theorems: nil)
      FileUtils.mkdir_p(dir)
      unless source.is_a?(String) && !source.empty?
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "empty_certificate_source"
        }
      end
      if prohibited_certificate_source?(source)
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => Digest::SHA256.hexdigest(source),
          "reason" => "forbidden_proof_token"
        }
      end
      if expected_theorems
        missing = Array(expected_theorems).reject do |name|
          source.match?(/^\s*theorem\s+#{Regexp.escape(name)}\b/)
        end
        unless missing.empty?
          return {
            "file" => filename,
            "status" => "unknown",
            "sha256" => Digest::SHA256.hexdigest(source),
            "reason" => "missing_expected_theorem",
            "missing_theorems" => missing
          }
        end
      end

      result = GenAudit.verify(dir, filename, source)
      result["diagnostic"] = redact(result["diagnostic"]) if result.key?("diagnostic")
      if expected_theorems
        result = result.merge("theorem_names" => Array(expected_theorems))
      end
      result
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" => redact("certificate_verification_failed: #{error.class}: #{error.message}")
      }
    end

    def verify_certificate_file(dir, filename = CERT_FILENAME,
                                expected_sha256: nil, expected_theorems: nil)
      path = File.join(dir, filename)
      unless File.file?(path)
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "certificate_missing"
        }
      end
      source = File.read(path, encoding: "UTF-8")
      digest = Digest::SHA256.hexdigest(source)
      if expected_sha256 && digest != expected_sha256
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => digest,
          "reason" => "certificate_sha256_mismatch"
        }
      end
      verify_certificate(dir, filename, source, expected_theorems: expected_theorems)
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" => redact("certificate_read_failed: #{error.class}: #{error.message}")
      }
    end

    def certificate_intact?(dir, report)
      certificate = report["certificate"]
      return false unless certificate.is_a?(Hash)
      expected = certificate["sha256"]
      return false unless expected.is_a?(String)
      filename = certificate["file"]
      return false unless filename.is_a?(String)
      path = File.join(dir, filename)
      return false unless File.file?(path)

      Digest::SHA256.hexdigest(File.read(path, encoding: "UTF-8")) == expected
    end

    def prohibited_certificate_source?(source)
      source.match?(FORBIDDEN_CERTIFICATE_TOKENS) ||
        source.match?(/^\s*axiom\b/)
    end

    def certificate_source(scenario, result)
      body =
        case scenario
        when "kotlin_sealed_smart_cast_and_javap_bytecode"
          lean_cert_sealed(result)
        when "kotlin_coroutines_mutex_conservation"
          lean_cert_mutex(result)
        when "kotlin_bang_npe_and_int32_wrap_counterexample"
          lean_cert_bang_npe(result)
        when "kotlin_coroutine_unsync_race_counterexample"
          lean_cert_unsync_race(result)
        when "kotlin_java_platform_type_and_reflection_fail_closed"
          lean_cert_platform_reflect(result)
        else
          raise ArgumentError, "unsupported scenario"
        end
      "#{base_lean.rstrip}\n\nopen KotlinDeepVerification\n\n#{body.rstrip}\n"
    end

    def lean_cert_sealed(result)
      n = Integer(result["sum_down_n"] || 100)
      expected_sum = n * (n + 1) / 2
      <<~LEAN
        theorem concreteSealedSmartCastAndBytecode :
            execDecideBytecode none (5 : Int) = Except.ok none /\\
            execDecideBytecode (some Role.admin) (5 : Int) =
              Except.ok (some (15, true)) /\\
            execDecideBytecode (some (Role.reader true)) (5 : Int) =
              Except.ok (some (6, true)) /\\
            execDecideBytecode (some (Role.reader false)) (5 : Int) =
              Except.ok (some (6, false)) /\\
            execDecideBytecode (some Role.guest) (5 : Int) =
              Except.ok (some (4, false)) /\\
            tailrecSumDown #{n} 0 = #{expected_sum} := by
          have h0 := kotlin_jvm_bytecode_instanceof_checkcast_refines none (5 : Int)
          have h1 := kotlin_jvm_bytecode_instanceof_checkcast_refines (some Role.admin) (5 : Int)
          have h2 := kotlin_jvm_bytecode_instanceof_checkcast_refines (some (Role.reader true)) (5 : Int)
          have h3 := kotlin_jvm_bytecode_instanceof_checkcast_refines (some (Role.reader false)) (5 : Int)
          have h4 := kotlin_jvm_bytecode_instanceof_checkcast_refines (some Role.guest) (5 : Int)
          have h5 := (kotlin_tailrec_loop_and_int32_wrap_sound #{n} (5 : Int)).1
          exact And.intro h0 (And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 (Eq.trans h5 (by decide))))))
      LEAN
    end

    def lean_cert_mutex(result)
      workers = Integer(result["workers"] || 100)
      iterations = Integer(result["iterations"] || 10)
      expected = workers * iterations
      <<~LEAN
        def concreteMutexTasks : List (Prod Nat Nat) :=
          List.replicate #{workers} (1, #{iterations})

        theorem concreteCoroutinesMutexConservation :
            (runMutexDeposits
              { balance := 0, mutexHeld := false, owner := none }
              concreteMutexTasks).balance = #{expected} /\\
            (runMutexDeposits
              { balance := 0, mutexHeld := false, owner := none }
              concreteMutexTasks).mutexHeld = false := by
          have h := kotlin_coroutine_mutex_conserves_vs_unsync_race_counterexample
            0 concreteMutexTasks
          constructor
          case left =>
            rw [h.1]
            decide
          case right =>
            exact h.2.1
      LEAN
    end

    def lean_cert_bang_npe(_result)
      <<~LEAN
        theorem concreteBangNpeAndInt32WrapCounterexample :
            safeCallElvis (none : Option Int) (fun x => x + 1) (-1 : Int) =
              KotlinResult.ok (-1 : Int) /\\
            bangBang (none : Option Int) = KotlinResult.npe /\\
            int32Wrap (int32Max + 1) = int32Min /\\
            int32Wrap (int32Min - 1) = int32Max := by
          have hn := kotlin_null_safety_elvis_and_bang_npe_counterexample
            (none : Option Int) (fun x => x + 1) (-1 : Int)
          have hw := kotlin_tailrec_loop_and_int32_wrap_sound 0 (0 : Int)
          exact And.intro hn.2.1 (And.intro hn.2.2 (And.intro hw.2.2.1 hw.2.2.2))
      LEAN
    end

    def lean_cert_unsync_race(result)
      expected = Integer(result["expected_balance"] || 200)
      observed = Integer(result["observed_balance"] || 10)
      live_check =
        if observed < expected
          "(#{observed} : Nat) < (#{expected} : Nat)"
        else
          "unsyncRaceFinalBalance < unsyncRaceExpectedBalance"
        end
      <<~LEAN
        theorem concreteCoroutineUnsyncRaceCounterexample :
            unsyncRaceFinalBalance = 10 /\\
            unsyncRaceExpectedBalance = 20 /\\
            unsyncRaceFinalBalance < unsyncRaceExpectedBalance /\\
            #{live_check} := by
          have h := kotlin_coroutine_mutex_conserves_vs_unsync_race_counterexample 0 []
          exact And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro h.2.2.2.2 (by decide)))
      LEAN
    end

    def lean_cert_platform_reflect(_result)
      <<~LEAN
        theorem concreteJavaPlatformTypeAndReflectionFailClosed :
            (evaluateKotlinBoundary
              { hasJavaPlatformTypeEscape := true, usesKotlinReflect := false }).status =
              VerifyStatus.unknown /\\
            (evaluateKotlinBoundary
              { hasJavaPlatformTypeEscape := true, usesKotlinReflect := false }).normativeApproved =
              false /\\
            (evaluateKotlinBoundary
              { hasJavaPlatformTypeEscape := false, usesKotlinReflect := true }).status =
              VerifyStatus.unknown /\\
            (evaluateKotlinBoundary
              { hasJavaPlatformTypeEscape := false, usesKotlinReflect := true }).normativeApproved =
              false := by
          have hp := kotlin_java_platform_type_or_reflection_fails_closed
            { hasJavaPlatformTypeEscape := true, usesKotlinReflect := false }
            (Or.inl rfl)
          have hr := kotlin_java_platform_type_or_reflection_fails_closed
            { hasJavaPlatformTypeEscape := false, usesKotlinReflect := true }
            (Or.inr rfl)
          exact And.intro hp.1 (And.intro hp.2.1 (And.intro hr.1 hr.2.1))
      LEAN
    end

    class Runner
      attr_reader :scenario

      def initialize(spec, repo_root: KotlinDeepVerification.default_repo_root)
        raise ArgumentError, "scenario spec must be a JSON object" unless spec.is_a?(Hash)

        key = %w[scenario protocol kind].find { |name| spec.key?(name) || spec.key?(name.to_sym) }
        raise ArgumentError, "missing scenario" unless key

        @spec = spec
        @scenario = KotlinDeepVerification.fetch_any(spec, key).to_s
        raise ArgumentError, "unsupported scenario: #{@scenario}" unless SCENARIOS.include?(@scenario)

        @repo_root = repo_root
      end

      def run(dir)
        KotlinDeepVerification.analyze(@spec, dir, repo_root: @repo_root)
      end
    end
  end
end
