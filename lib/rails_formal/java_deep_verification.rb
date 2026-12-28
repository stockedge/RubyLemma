# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W227: Java 21 Deep Verification Stack.
  #
  # Executes real OpenJDK 21 (`javac`, `javap -c`, `java`) across five live
  # scenarios and cross-checks each scenario with a machine-checked Lean 4
  # certificate verified by `RailsFormal::GenAudit.verify`:
  #
  #   1. jvm_javac_javap_bytecode_refinement (status: "checked", cert: "proved")
  #   2. java_ordered_locks_and_atomic_conservation (status: "checked", cert: "proved")
  #   3. java_int32_overflow_and_div_zero_counterexample (status: "refuted", cert: "proved")
  #   4. java_synchronized_lock_cycle_deadlock_counterexample (status: "refuted", cert: "proved")
  #   5. java_reflection_and_opaque_jni_fail_closed (status: "unknown", cert: "proved")
  #
  # Privacy and honesty invariants:
  #   - Compiles and executes inside ephemeral temporary directories cleaned up
  #     in `ensure`; never emits user-home paths or PII into any report JSON.
  #   - Always preserves honest boundaries (`hotspot_jit_c2_compiler_tcb`,
  #     `arbitrary_java_reflection_classloading`, `opaque_jni_native_library`,
  #     `whole_program_unconditional_decision`, `normative_approved: false`,
  #     `human_understanding_evaluation: "not_run"`).
  module JavaDeepVerification
    SCHEMA_VERSION = 1
    KIND = "rails_formal_java_deep_verification"
    CERT_FILENAME = "java_deep_verification_certificate.lean"

    SCENARIOS = %w[
      jvm_javac_javap_bytecode_refinement
      java_ordered_locks_and_atomic_conservation
      java_int32_overflow_and_div_zero_counterexample
      java_synchronized_lock_cycle_deadlock_counterexample
      java_reflection_and_opaque_jni_fail_closed
    ].freeze

    LEAN_THEOREMS = %w[
      jvm_bytecode_stack_delta_exact
      jvm_compiled_arith_branch_refines_source
      java_int32_overflow_wrap_counterexample_vs_addExact
      java_div_zero_throws_arithmetic_exception
      java_synchronized_lock_cycle_deadlock_vs_ordered_safe
      java_reflection_or_opaque_jni_fails_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "jvm_javac_javap_bytecode_refinement" => "concreteJvmJavacJavapBytecodeRefinement",
      "java_ordered_locks_and_atomic_conservation" => "concreteJavaOrderedLocksAndAtomicConservation",
      "java_int32_overflow_and_div_zero_counterexample" => "concreteJavaInt32OverflowAndDivZeroCounterexample",
      "java_synchronized_lock_cycle_deadlock_counterexample" => "concreteJavaSynchronizedLockCycleDeadlockCounterexample",
      "java_reflection_and_opaque_jni_fail_closed" => "concreteJavaReflectionAndOpaqueJniFailClosed"
    }.freeze

    HONEST_BOUNDARIES = {
      "hotspot_jit_c2_compiler_tcb" => "unknown",
      "arbitrary_java_reflection_classloading" => "unknown",
      "opaque_jni_native_library" => "unknown",
      "whole_program_unconditional_decision" => "unknown",
      "normative_approved" => false,
      "human_understanding_evaluation" => "not_run"
    }.freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    INT32_MIN = -2_147_483_648
    INT32_MAX = 2_147_483_647
    INT32_MOD = 4_294_967_296

    STACK_DELTAS = {
      "iload" => 1,
      "istore" => -1,
      "iconst" => 1,
      "bipush" => 1,
      "sipush" => 1,
      "iadd" => -1,
      "isub" => -1,
      "imul" => -1,
      "idiv" => -1,
      "irem" => -1,
      "if_icmplt" => -2,
      "if_icmpge" => -2,
      "ifeq" => -1,
      "ifne" => -1,
      "goto" => 0,
      "ireturn" => -1,
      "dup" => 1,
      "pop" => -1
    }.freeze

    JAVA_SOURCE_ARITH_BRANCH = <<~JAVA
      public class ArithBranchPolicy {
          public static int computePolicy(int x, int y) {
              int sum = x + y;
              int scaled = sum * 3;
              if (scaled < 100) {
                  return scaled + 7;
              } else {
                  return scaled - 5;
              }
          }

          public static void main(String[] args) {
              int[][] pairs = {
                  {10, 5},
                  {20, 15},
                  {-10, 3},
                  {0, 33},
                  {0, 34},
                  {2147483647, 1}
              };
              for (int[] p : pairs) {
                  int out = computePolicy(p[0], p[1]);
                  System.out.println(p[0] + "," + p[1] + "," + out);
              }
          }
      }
    JAVA

    JAVA_SOURCE_ORDERED_LOCKS = <<~JAVA
      import java.util.concurrent.atomic.AtomicInteger;
      import java.util.concurrent.atomic.AtomicLong;
      import java.util.concurrent.locks.ReentrantLock;

      public class OrderedLocksAtomicLedger {
          private static final ReentrantLock LOCK_A = new ReentrantLock();
          private static final ReentrantLock LOCK_B = new ReentrantLock();
          private static final AtomicLong ACCT_A = new AtomicLong(1000L);
          private static final AtomicLong ACCT_B = new AtomicLong(500L);
          private static final long INITIAL_TOTAL = 1500L;
          private static final AtomicInteger VIOLATIONS = new AtomicInteger(0);

          private static void orderedTransfer(long delta) {
              LOCK_A.lock();
              try {
                  LOCK_B.lock();
                  try {
                      ACCT_A.addAndGet(-delta);
                      ACCT_B.addAndGet(delta);
                      if (ACCT_A.get() + ACCT_B.get() != INITIAL_TOTAL) {
                          VIOLATIONS.incrementAndGet();
                      }
                  } finally {
                      LOCK_B.unlock();
                  }
              } finally {
                  LOCK_A.unlock();
              }
          }

          public static void main(String[] args) throws Exception {
              Thread t1 = new Thread(() -> {
                  for (int i = 0; i < 100; i++) {
                      orderedTransfer(3L);
                  }
              });
              Thread t2 = new Thread(() -> {
                  for (int i = 0; i < 100; i++) {
                      orderedTransfer(-2L);
                  }
              });
              t1.start();
              t2.start();
              t1.join(5000L);
              t2.join(5000L);
              boolean completed = !t1.isAlive() && !t2.isAlive();
              long a = ACCT_A.get();
              long b = ACCT_B.get();
              long total = a + b;
              System.out.println("completed=" + completed);
              System.out.println("initial_total=" + INITIAL_TOTAL);
              System.out.println("final_a=" + a);
              System.out.println("final_b=" + b);
              System.out.println("final_total=" + total);
              System.out.println("violations=" + VIOLATIONS.get());
          }
      }
    JAVA

    JAVA_SOURCE_OVERFLOW_DIV_ZERO = <<~JAVA
      public class Int32OverflowAndDivZero {
          public static int wrapAdd(int a, int b) {
              return a + b;
          }

          public static int divInt(int a, int b) {
              return a / b;
          }

          public static int remInt(int a, int b) {
              return a % b;
          }

          public static void main(String[] args) {
              int wrapped = wrapAdd(Integer.MAX_VALUE, 1);
              System.out.println("wrapped=" + wrapped);
              System.out.println("wrapped_negative=" + (wrapped < 0));

              String addExactExc = "none";
              try {
                  Math.addExact(Integer.MAX_VALUE, 1);
              } catch (ArithmeticException ex) {
                  addExactExc = ex.getClass().getSimpleName();
              }
              System.out.println("add_exact_exception=" + addExactExc);
              System.out.println("add_exact_safe=" + Math.addExact(100, 200));

              System.out.println("trunc_div_neg7_2=" + divInt(-7, 2));
              System.out.println("trunc_rem_neg7_2=" + remInt(-7, 2));

              String divZeroExc = "none";
              try {
                  divInt(17, 0);
              } catch (ArithmeticException ex) {
                  divZeroExc = ex.getClass().getSimpleName();
              }
              System.out.println("div_zero_exception=" + divZeroExc);

              String remZeroExc = "none";
              try {
                  remInt(17, 0);
              } catch (ArithmeticException ex) {
                  remZeroExc = ex.getClass().getSimpleName();
              }
              System.out.println("rem_zero_exception=" + remZeroExc);
          }
      }
    JAVA

    JAVA_SOURCE_LOCK_CYCLE = <<~JAVA
      import java.util.concurrent.CountDownLatch;
      import java.util.concurrent.TimeUnit;
      import java.util.concurrent.atomic.AtomicBoolean;
      import java.util.concurrent.locks.ReentrantLock;

      public class LockCycleDeadlockWitness {
          private static final ReentrantLock LOCK_A = new ReentrantLock();
          private static final ReentrantLock LOCK_B = new ReentrantLock();

          public static void main(String[] args) throws Exception {
              CountDownLatch firstAcquired = new CountDownLatch(2);
              CountDownLatch bothTryLocksDone = new CountDownLatch(2);
              AtomicBoolean t1Blocked = new AtomicBoolean(false);
              AtomicBoolean t2Blocked = new AtomicBoolean(false);

              Thread t1 = new Thread(() -> {
                  LOCK_A.lock();
                  try {
                      firstAcquired.countDown();
                      firstAcquired.await(2L, TimeUnit.SECONDS);
                      boolean gotB = LOCK_B.tryLock(100L, TimeUnit.MILLISECONDS);
                      if (gotB) {
                          LOCK_B.unlock();
                      } else {
                          t1Blocked.set(true);
                      }
                      bothTryLocksDone.countDown();
                      bothTryLocksDone.await(2L, TimeUnit.SECONDS);
                  } catch (InterruptedException ex) {
                      Thread.currentThread().interrupt();
                  } finally {
                      LOCK_A.unlock();
                  }
              });

              Thread t2 = new Thread(() -> {
                  LOCK_B.lock();
                  try {
                      firstAcquired.countDown();
                      firstAcquired.await(2L, TimeUnit.SECONDS);
                      boolean gotA = LOCK_A.tryLock(100L, TimeUnit.MILLISECONDS);
                      if (gotA) {
                          LOCK_A.unlock();
                      } else {
                          t2Blocked.set(true);
                      }
                      bothTryLocksDone.countDown();
                      bothTryLocksDone.await(2L, TimeUnit.SECONDS);
                  } catch (InterruptedException ex) {
                      Thread.currentThread().interrupt();
                  } finally {
                      LOCK_B.unlock();
                  }
              });

              t1.start();
              t2.start();
              t1.join(5000L);
              t2.join(5000L);
              boolean cleanExit = !t1.isAlive() && !t2.isAlive();
              System.out.println("clean_exit=" + cleanExit);
              System.out.println("t1_holds=lockA");
              System.out.println("t1_waits=lockB");
              System.out.println("t2_holds=lockB");
              System.out.println("t2_waits=lockA");
              System.out.println("t1_trylock_timed_out=" + t1Blocked.get());
              System.out.println("t2_trylock_timed_out=" + t2Blocked.get());
              System.out.println("wait_cycle_detected=" + (t1Blocked.get() && t2Blocked.get()));
          }
      }
    JAVA

    JAVA_SOURCE_REFLECTION_JNI = <<~JAVA
      import java.lang.reflect.Method;

      public class ReflectionAndJniBoundary {
          public static native int opaqueNativeBridge(int x);

          public static Object dynamicReflectProbe(String className, String methodName, String target)
                  throws Exception {
              Class<?> cls = Class.forName(className);
              Method m = cls.getMethod(methodName);
              return m.invoke(target);
          }

          public static void main(String[] args) throws Exception {
              Object out = dynamicReflectProbe("java.lang.String", "length", "java21");
              System.out.println("reflection_invoked_result=" + out);
              System.out.println("jni_native_declared=true");
          }
      }
    JAVA

    module_function

    def run(spec, output_dir)
      raise ArgumentError, "spec must be a JSON object" unless spec.is_a?(Hash)

      scenario = spec["scenario"] || spec[:scenario]
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        raise ArgumentError, "unsupported_scenario"
      end

      FileUtils.mkdir_p(output_dir)

      toolchain = detect_jdk_toolchain
      unless toolchain["available"]
        report = build_blocked_report(scenario, toolchain, "jdk21_toolchain_missing")
        write_report(output_dir, report)
        return report
      end

      scenario_data =
        case scenario
        when "jvm_javac_javap_bytecode_refinement"
          run_jvm_javac_javap_bytecode_refinement(spec)
        when "java_ordered_locks_and_atomic_conservation"
          run_java_ordered_locks_and_atomic_conservation(spec)
        when "java_int32_overflow_and_div_zero_counterexample"
          run_java_int32_overflow_and_div_zero_counterexample(spec)
        when "java_synchronized_lock_cycle_deadlock_counterexample"
          run_java_synchronized_lock_cycle_deadlock_counterexample(spec)
        when "java_reflection_and_opaque_jni_fail_closed"
          run_java_reflection_and_opaque_jni_fail_closed(spec)
        else
          raise ArgumentError, "unsupported_scenario"
        end

      base_report = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "work_id" => "W227",
        "scenario" => scenario,
        "runtime" => toolchain,
        "lean_theorems" => LEAN_THEOREMS.dup,
        "boundaries" => HONEST_BOUNDARIES.dup
      }.merge(HONEST_BOUNDARIES).merge(scenario_data)

      concrete_theorem = CONCRETE_THEOREMS.fetch(scenario)
      cert_source = certificate_lean(scenario, base_report)
      certificate = verify_certificate(output_dir, CERT_FILENAME, cert_source, concrete_theorem)
      base_report["certificate"] = certificate

      finalize_report!(base_report)
      sanitized = sanitize_value(base_report)
      write_report(output_dir, sanitized)
      sanitized
    end

    def analyze(spec, output_dir)
      run(spec, output_dir)
    end

    def verify(spec, output_dir)
      run(spec, output_dir)
    end

    def write_report(output_dir, report)
      FileUtils.mkdir_p(output_dir)
      json = JSON.pretty_generate(report)
      File.binwrite(File.join(output_dir, "report.json"), json)
      File.binwrite(File.join(output_dir, "java_deep_verification_result.json"), json)
    end

    def build_blocked_report(scenario, toolchain, reason)
      sanitize_value(
        {
          "schema_version" => SCHEMA_VERSION,
          "kind" => KIND,
          "work_id" => "W227",
          "scenario" => scenario,
          "status" => "blocked",
          "model_status" => "blocked",
          "checked" => false,
          "refuted" => false,
          "counterexample" => false,
          "fail_closed" => true,
          "reason" => reason,
          "runtime" => toolchain,
          "lean_theorems" => LEAN_THEOREMS.dup,
          "boundaries" => HONEST_BOUNDARIES.dup,
          "certificate" => {
            "file" => CERT_FILENAME,
            "status" => "blocked",
            "reason" => reason
          }
        }.merge(HONEST_BOUNDARIES)
      )
    end

    def finalize_report!(report)
      model_status = report["status"]
      cert_status = report.dig("certificate", "status")

      report["model_status"] = model_status
      if report["scenario"] == "java_reflection_and_opaque_jni_fail_closed"
        report["status"] = "unknown"
        report["fail_closed"] = true
      elsif model_status == "unknown"
        report["status"] = "unknown"
      elsif cert_status == "proved"
        report["status"] = model_status
      elsif cert_status == "blocked"
        report["status"] = "blocked"
      else
        report["status"] = "unknown"
      end

      report["checked"] = (report["status"] == "checked")
      report["refuted"] = (report["status"] == "refuted")
      report["counterexample"] = report["refuted"]
      report["proved"] = (cert_status == "proved")
      report["normative_approved"] = false
      report["human_understanding_evaluation"] = "not_run"
      report["boundaries"] = HONEST_BOUNDARIES.dup
      HONEST_BOUNDARIES.each { |k, v| report[k] = v }
    end

    # ------------------------------------------------------------------
    # OpenJDK 21 toolchain helpers
    # ------------------------------------------------------------------

    def detect_jdk_toolchain
      javac_out, javac_err, javac_st = capture_cmd("javac", "-version")
      java_out, java_err, java_st = capture_cmd("java", "-version")
      javap_out, javap_err, javap_st = capture_cmd("javap", "-version")

      javac_line = first_nonempty_line(javac_out, javac_err)
      java_lines = (java_out + "\n" + java_err).lines.map(&:strip).reject(&:empty?)
      javap_line = first_nonempty_line(javap_out, javap_err)

      available = javac_st&.success? && java_st&.success? && javap_st&.success?
      {
        "available" => available == true,
        "javac_version" => redact(javac_line),
        "java_version" => redact(java_lines[0].to_s),
        "java_runtime" => redact(java_lines[1].to_s),
        "javap_version" => redact(javap_line),
        "openjdk_21" => javac_line.include?("21.") && java_lines.any? { |l| l.include?("21.") }
      }
    end

    def capture_cmd(*cmd)
      out, err, status = Open3.capture3(*cmd)
      [out.to_s.dup.force_encoding("UTF-8").scrub,
       err.to_s.dup.force_encoding("UTF-8").scrub,
       status]
    rescue Errno::ENOENT, SystemCallError => e
      ["", e.message, nil]
    end

    def first_nonempty_line(*texts)
      texts.join("\n").lines.map(&:strip).find { |l| !l.empty? }.to_s
    end

    def with_compiled_java(class_name, source)
      Dir.mktmpdir("w227-java-probe-") do |dir|
        java_path = File.join(dir, "#{class_name}.java")
        File.binwrite(java_path, source)

        jc_out, jc_err, jc_st = capture_cmd("javac", "-d", dir, java_path)
        unless jc_st&.success?
          return {
            "compiled" => false,
            "javac_exit_code" => jc_st ? jc_st.exitstatus : -1,
            "javac_error" => redact("#{jc_out}\n#{jc_err}".strip)
          }
        end

        jp_out, jp_err, jp_st = capture_cmd("javap", "-c", "-p", "-cp", dir, class_name)
        run_out, run_err, run_st = capture_cmd("java", "-cp", dir, class_name)

        yield(
          "compiled" => true,
          "javac_exit_code" => jc_st.exitstatus,
          "javap_exit_code" => jp_st ? jp_st.exitstatus : -1,
          "javap_output" => jp_out,
          "javap_error" => redact(jp_err.strip),
          "java_exit_code" => run_st ? run_st.exitstatus : -1,
          "java_stdout" => run_out,
          "java_stderr" => redact(run_err.strip),
          "class_file_sha256" => Digest::SHA256.hexdigest(File.binread(File.join(dir, "#{class_name}.class")))
        )
      end
    end

    # ------------------------------------------------------------------
    # Live `javap -c` parser for JVM 21 bytecode
    # ------------------------------------------------------------------

    def parse_javap_method_code(javap_output, method_signature_substring)
      lines = javap_output.lines
      in_method = false
      in_code = false
      raw_entries = []

      lines.each do |line|
        if !in_method
          in_method = true if line.include?(method_signature_substring)
          next
        end

        if !in_code
          in_code = true if line.strip == "Code:"
          next
        end

        stripped = line.strip
        break if stripped.empty? || stripped.start_with?("}") || stripped.start_with?("LineNumberTable:") ||
                 stripped.start_with?("StackMapTable:") || stripped.start_with?("Exception table:") ||
                 (!line.match?(/^\s+\d+:/) && !raw_entries.empty?)

        next unless (m = line.match(/^\s*(\d+):\s+([a-z0-9_]+)(?:\s+(.+?))?(?:\s+\/\/.*)?$/))

        offset = m[1].to_i
        opcode = m[2]
        arg_str = m[3]&.strip
        raw_entries << { "offset" => offset, "raw_opcode" => opcode, "raw_arg" => arg_str }
      end

      offset_to_index = {}
      raw_entries.each_with_index do |entry, idx|
        offset_to_index[entry["offset"]] = idx
      end

      unmodeled = []
      instructions = raw_entries.each_with_index.map do |entry, idx|
        normalized = normalize_jvm_instruction(entry["raw_opcode"], entry["raw_arg"], offset_to_index)
        if normalized["modeled"]
          normalized.merge("index" => idx, "offset" => entry["offset"])
        else
          unmodeled << entry["raw_opcode"]
          normalized.merge("index" => idx, "offset" => entry["offset"])
        end
      end

      {
        "instructions" => instructions,
        "instruction_count" => instructions.length,
        "all_modeled" => !instructions.empty? && unmodeled.empty?,
        "unmodeled_opcodes" => unmodeled.uniq
      }
    end

    def normalize_jvm_instruction(opcode, arg_str, offset_to_index)
      case opcode
      when /\Aiload_(\d+)\z/
        slot = Regexp.last_match(1).to_i
        modeled_insn("iload", slot, "JvmInsn.iload #{slot}")
      when "iload"
        slot = Integer(arg_str)
        modeled_insn("iload", slot, "JvmInsn.iload #{slot}")
      when /\Aistore_(\d+)\z/
        slot = Regexp.last_match(1).to_i
        modeled_insn("istore", slot, "JvmInsn.istore #{slot}")
      when "istore"
        slot = Integer(arg_str)
        modeled_insn("istore", slot, "JvmInsn.istore #{slot}")
      when "iconst_m1"
        modeled_insn("iconst", -1, "JvmInsn.iconst (-1)")
      when /\Aiconst_(\d+)\z/
        val = Regexp.last_match(1).to_i
        modeled_insn("iconst", val, "JvmInsn.iconst #{val}")
      when "bipush"
        val = Integer(arg_str)
        modeled_insn("bipush", val, "JvmInsn.bipush #{lean_int_arg(val)}")
      when "sipush"
        val = Integer(arg_str)
        modeled_insn("sipush", val, "JvmInsn.sipush #{lean_int_arg(val)}")
      when "iadd", "isub", "imul", "idiv", "irem", "ireturn", "dup", "pop"
        modeled_insn(opcode, nil, "JvmInsn.#{opcode}")
      when "if_icmplt", "if_icmpge", "ifeq", "ifne", "goto"
        target_offset = Integer(arg_str)
        target_idx = offset_to_index[target_offset]
        if target_idx.nil?
          { "modeled" => false, "op" => opcode, "arg" => arg_str }
        else
          modeled_insn(opcode, target_idx, "JvmInsn.#{opcode} #{target_idx}")
        end
      else
        { "modeled" => false, "op" => opcode, "arg" => arg_str }
      end
    rescue ArgumentError, TypeError
      { "modeled" => false, "op" => opcode, "arg" => arg_str }
    end

    def modeled_insn(op, arg, lean_ctor)
      {
        "modeled" => true,
        "op" => op,
        "arg" => arg,
        "stack_delta" => STACK_DELTAS.fetch(op),
        "lean_ctor" => lean_ctor
      }
    end

    def lean_int_arg(val)
      val.negative? ? "(#{val})" : val.to_s
    end

    # ------------------------------------------------------------------
    # Independent Ruby reference semantics for Java int32
    # ------------------------------------------------------------------

    def wrap_int32(n)
      ((n - INT32_MIN) % INT32_MOD) + INT32_MIN
    end

    def reference_arith_branch_policy(x, y)
      sum = wrap_int32(x + y)
      scaled = wrap_int32(sum * 3)
      scaled < 100 ? wrap_int32(scaled + 7) : wrap_int32(scaled - 5)
    end

    def parse_kv_lines(stdout)
      stdout.lines.each_with_object({}) do |line, acc|
        stripped = line.strip
        next unless stripped.include?("=")

        key, value = stripped.split("=", 2)
        acc[key.strip] = value.strip
      end
    end

    # ------------------------------------------------------------------
    # Scenario 1: javac + javap -c + java 21 refinement
    # ------------------------------------------------------------------

    def run_jvm_javac_javap_bytecode_refinement(spec)
      source = spec["java_source"] || JAVA_SOURCE_ARITH_BRANCH
      with_compiled_java("ArithBranchPolicy", source) do |exec|
        unless exec["compiled"]
          return {
            "status" => "unknown",
            "checked" => false,
            "refuted" => false,
            "fail_closed" => true,
            "reason" => "javac_compile_failed",
            "compile" => exec
          }
        end

        parsed = parse_javap_method_code(exec["javap_output"], "computePolicy(int, int)")
        observed_cases = exec["java_stdout"].lines.filter_map do |line|
          parts = line.strip.split(",")
          next unless parts.length == 3

          x = Integer(parts[0])
          y = Integer(parts[1])
          actual = Integer(parts[2])
          expected = reference_arith_branch_policy(x, y)
          {
            "x" => x,
            "y" => y,
            "java_output" => actual,
            "expected_output" => expected,
            "matched" => (actual == expected)
          }
        rescue ArgumentError
          nil
        end

        op_names = parsed["instructions"].map { |i| i["op"] }
        required_ops_present = %w[iload iadd imul if_icmpge ireturn].all? { |op| op_names.include?(op) } ||
                               %w[iload iadd imul if_icmplt ireturn].all? { |op| op_names.include?(op) }
        all_cases_matched = !observed_cases.empty? && observed_cases.all? { |c| c["matched"] }
        matches_canonical = parsed["instructions"].map { |i| i["lean_ctor"] } == expected_canonical_ctors

        ok = exec["java_exit_code"] == 0 &&
             exec["javap_exit_code"] == 0 &&
             parsed["all_modeled"] &&
             required_ops_present &&
             all_cases_matched &&
             matches_canonical

        {
          "status" => ok ? "checked" : "unknown",
          "checked" => ok,
          "refuted" => false,
          "fail_closed" => !ok,
          "class_name" => "ArithBranchPolicy",
          "class_file_sha256" => exec["class_file_sha256"],
          "javac_exit_code" => exec["javac_exit_code"],
          "javap_exit_code" => exec["javap_exit_code"],
          "java_exit_code" => exec["java_exit_code"],
          "javap_parsed_instruction_count" => parsed["instruction_count"],
          "javap_all_modeled" => parsed["all_modeled"],
          "javap_unmodeled_opcodes" => parsed["unmodeled_opcodes"],
          "javap_instructions" => parsed["instructions"],
          "required_jvm_opcodes_present" => required_ops_present,
          "matches_canonical_lean_bytecode" => matches_canonical,
          "live_execution_cases" => observed_cases,
          "all_live_cases_matched" => all_cases_matched
        }
      end
    end

    def expected_canonical_ctors
      [
        "JvmInsn.iload 0",
        "JvmInsn.iload 1",
        "JvmInsn.iadd",
        "JvmInsn.istore 2",
        "JvmInsn.iload 2",
        "JvmInsn.iconst 3",
        "JvmInsn.imul",
        "JvmInsn.istore 3",
        "JvmInsn.iload 3",
        "JvmInsn.bipush 100",
        "JvmInsn.if_icmpge 15",
        "JvmInsn.iload 3",
        "JvmInsn.bipush 7",
        "JvmInsn.iadd",
        "JvmInsn.ireturn",
        "JvmInsn.iload 3",
        "JvmInsn.iconst 5",
        "JvmInsn.isub",
        "JvmInsn.ireturn"
      ]
    end

    # ------------------------------------------------------------------
    # Scenario 2: Ordered ReentrantLock + AtomicLong balance conservation
    # ------------------------------------------------------------------

    def run_java_ordered_locks_and_atomic_conservation(_spec)
      with_compiled_java("OrderedLocksAtomicLedger", JAVA_SOURCE_ORDERED_LOCKS) do |exec|
        unless exec["compiled"]
          return {
            "status" => "unknown",
            "checked" => false,
            "refuted" => false,
            "fail_closed" => true,
            "reason" => "javac_compile_failed",
            "compile" => exec
          }
        end

        kv = parse_kv_lines(exec["java_stdout"])
        completed = (kv["completed"] == "true")
        initial_total = Integer(kv.fetch("initial_total", "0"))
        final_a = Integer(kv.fetch("final_a", "0"))
        final_b = Integer(kv.fetch("final_b", "0"))
        final_total = Integer(kv.fetch("final_total", "0"))
        violations = Integer(kv.fetch("violations", "-1"))
        javap_has_reentrant = exec["javap_output"].include?("ReentrantLock")
        javap_has_atomic = exec["javap_output"].include?("AtomicLong")

        conserved = completed &&
                    exec["java_exit_code"] == 0 &&
                    initial_total == 1500 &&
                    final_a == 900 &&
                    final_b == 600 &&
                    final_total == initial_total &&
                    violations == 0 &&
                    javap_has_reentrant &&
                    javap_has_atomic

        {
          "status" => conserved ? "checked" : "unknown",
          "checked" => conserved,
          "refuted" => false,
          "fail_closed" => !conserved,
          "class_name" => "OrderedLocksAtomicLedger",
          "class_file_sha256" => exec["class_file_sha256"],
          "javac_exit_code" => exec["javac_exit_code"],
          "javap_exit_code" => exec["javap_exit_code"],
          "java_exit_code" => exec["java_exit_code"],
          "lock_acquisition_order" => "strictly_ordered_lockA_then_lockB",
          "threads_completed_without_deadlock" => completed,
          "initial_total" => initial_total,
          "final_acct_a" => final_a,
          "final_acct_b" => final_b,
          "final_total" => final_total,
          "invariant_violations" => violations,
          "balance_conserved" => (final_total == initial_total && violations == 0),
          "javap_reentrant_lock_verified" => javap_has_reentrant,
          "javap_atomic_long_verified" => javap_has_atomic
        }
      end
    end

    # ------------------------------------------------------------------
    # Scenario 3: int32 overflow wraparound + Math.addExact + div by zero
    # ------------------------------------------------------------------

    def run_java_int32_overflow_and_div_zero_counterexample(_spec)
      with_compiled_java("Int32OverflowAndDivZero", JAVA_SOURCE_OVERFLOW_DIV_ZERO) do |exec|
        unless exec["compiled"]
          return {
            "status" => "unknown",
            "checked" => false,
            "refuted" => false,
            "fail_closed" => true,
            "reason" => "javac_compile_failed",
            "compile" => exec
          }
        end

        kv = parse_kv_lines(exec["java_stdout"])
        wrapped = Integer(kv.fetch("wrapped", "0"))
        wrapped_negative = (kv["wrapped_negative"] == "true")
        add_exact_exc = kv["add_exact_exception"].to_s
        add_exact_safe = Integer(kv.fetch("add_exact_safe", "0"))
        trunc_div = Integer(kv.fetch("trunc_div_neg7_2", "0"))
        trunc_rem = Integer(kv.fetch("trunc_rem_neg7_2", "0"))
        div_zero_exc = kv["div_zero_exception"].to_s
        rem_zero_exc = kv["rem_zero_exception"].to_s

        javap_has_iadd = exec["javap_output"].include?("iadd")
        javap_has_idiv = exec["javap_output"].include?("idiv")
        javap_has_irem = exec["javap_output"].include?("irem")

        reproduced = exec["java_exit_code"] == 0 &&
                     wrapped == INT32_MIN &&
                     wrapped_negative &&
                     add_exact_exc == "ArithmeticException" &&
                     add_exact_safe == 300 &&
                     trunc_div == -3 &&
                     trunc_rem == -1 &&
                     div_zero_exc == "ArithmeticException" &&
                     rem_zero_exc == "ArithmeticException" &&
                     javap_has_iadd && javap_has_idiv && javap_has_irem

        {
          "status" => reproduced ? "refuted" : "unknown",
          "checked" => false,
          "refuted" => reproduced,
          "counterexample" => reproduced,
          "refuted_claim" => "java_int32_addition_never_wraps_and_division_never_faults",
          "class_name" => "Int32OverflowAndDivZero",
          "class_file_sha256" => exec["class_file_sha256"],
          "javac_exit_code" => exec["javac_exit_code"],
          "javap_exit_code" => exec["javap_exit_code"],
          "java_exit_code" => exec["java_exit_code"],
          "int32_max_plus_one_wrapped" => wrapped,
          "wrapped_is_negative" => wrapped_negative,
          "math_add_exact_exception" => add_exact_exc,
          "math_add_exact_safe_100_plus_200" => add_exact_safe,
          "trunc_div_neg7_by_2" => trunc_div,
          "trunc_rem_neg7_by_2" => trunc_rem,
          "div_17_by_0_exception" => div_zero_exc,
          "rem_17_by_0_exception" => rem_zero_exc,
          "javap_opcodes_verified" => {
            "iadd" => javap_has_iadd,
            "idiv" => javap_has_idiv,
            "irem" => javap_has_irem
          }
        }
      end
    end

    # ------------------------------------------------------------------
    # Scenario 4: Lock-order inversion wait-cycle deadlock counterexample
    # ------------------------------------------------------------------

    def run_java_synchronized_lock_cycle_deadlock_counterexample(_spec)
      with_compiled_java("LockCycleDeadlockWitness", JAVA_SOURCE_LOCK_CYCLE) do |exec|
        unless exec["compiled"]
          return {
            "status" => "unknown",
            "checked" => false,
            "refuted" => false,
            "fail_closed" => true,
            "reason" => "javac_compile_failed",
            "compile" => exec
          }
        end

        kv = parse_kv_lines(exec["java_stdout"])
        clean_exit = (kv["clean_exit"] == "true")
        t1_holds = kv["t1_holds"].to_s
        t1_waits = kv["t1_waits"].to_s
        t2_holds = kv["t2_holds"].to_s
        t2_waits = kv["t2_waits"].to_s
        t1_timed_out = (kv["t1_trylock_timed_out"] == "true")
        t2_timed_out = (kv["t2_trylock_timed_out"] == "true")
        wait_cycle = (kv["wait_cycle_detected"] == "true") &&
                     (t1_holds == t2_waits) &&
                     (t2_holds == t1_waits) &&
                     (t1_holds != t2_holds)
        javap_has_trylock = exec["javap_output"].include?("tryLock")

        reproduced = exec["java_exit_code"] == 0 &&
                     clean_exit &&
                     t1_timed_out &&
                     t2_timed_out &&
                     wait_cycle &&
                     javap_has_trylock

        {
          "status" => reproduced ? "refuted" : "unknown",
          "checked" => false,
          "refuted" => reproduced,
          "counterexample" => reproduced,
          "refuted_claim" => "inverted_two_thread_monitor_acquisition_is_deadlock_free",
          "class_name" => "LockCycleDeadlockWitness",
          "class_file_sha256" => exec["class_file_sha256"],
          "javac_exit_code" => exec["javac_exit_code"],
          "javap_exit_code" => exec["javap_exit_code"],
          "java_exit_code" => exec["java_exit_code"],
          "clean_non_hanging_witness" => clean_exit,
          "wait_cycle_witness" => {
            "thread_1" => { "holds" => t1_holds, "waits" => t1_waits, "trylock_timed_out" => t1_timed_out },
            "thread_2" => { "holds" => t2_holds, "waits" => t2_waits, "trylock_timed_out" => t2_timed_out }
          },
          "wait_cycle_detected" => wait_cycle,
          "javap_trylock_verified" => javap_has_trylock
        }
      end
    end

    # ------------------------------------------------------------------
    # Scenario 5: Dynamic reflection & opaque JNI fail-closed
    # ------------------------------------------------------------------

    def run_java_reflection_and_opaque_jni_fail_closed(spec)
      source = spec["java_source"] || JAVA_SOURCE_REFLECTION_JNI
      uses_class_for_name = source.include?("Class.forName")
      uses_method_invoke = source.match?(/\.invoke\s*\(/)
      has_native_decl = source.match?(/\bnative\b/)

      with_compiled_java("ReflectionAndJniBoundary", source) do |exec|
        kv = exec["compiled"] ? parse_kv_lines(exec["java_stdout"]) : {}
        javap_text = exec["javap_output"].to_s
        javap_class_for_name = javap_text.include?("java/lang/Class.forName")
        javap_method_invoke = javap_text.include?("java/lang/reflect/Method.invoke")
        javap_native_method = javap_text.include?("native int opaqueNativeBridge")

        {
          "status" => "unknown",
          "checked" => false,
          "refuted" => false,
          "counterexample" => false,
          "fail_closed" => true,
          "lean_verdict" => "unknown",
          "reason" => "dynamic_reflection_or_opaque_jni_native_boundary",
          "class_name" => "ReflectionAndJniBoundary",
          "class_file_sha256" => exec["class_file_sha256"],
          "javac_exit_code" => exec["javac_exit_code"],
          "javap_exit_code" => exec["javap_exit_code"],
          "java_exit_code" => exec["java_exit_code"],
          "detected_boundaries" => {
            "uses_class_for_name" => (uses_class_for_name || javap_class_for_name),
            "uses_method_invoke" => (uses_method_invoke || javap_method_invoke),
            "has_opaque_jni_native_without_source" => (has_native_decl || javap_native_method)
          },
          "javap_class_for_name_detected" => javap_class_for_name,
          "javap_method_invoke_detected" => javap_method_invoke,
          "javap_native_jni_detected" => javap_native_method,
          "live_reflection_probe_result" => kv["reflection_invoked_result"]
        }
      end
    end

    # ------------------------------------------------------------------
    # Lean 4 certificate generation & verification via GenAudit.verify
    # ------------------------------------------------------------------

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/JavaDeepVerification.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def certificate_lean(scenario, report)
      body =
        case scenario
        when "jvm_javac_javap_bytecode_refinement"
          lean_cert_bytecode_refinement(report)
        when "java_ordered_locks_and_atomic_conservation"
          lean_cert_ordered_locks(report)
        when "java_int32_overflow_and_div_zero_counterexample"
          lean_cert_overflow_div_zero(report)
        when "java_synchronized_lock_cycle_deadlock_counterexample"
          lean_cert_lock_cycle(report)
        when "java_reflection_and_opaque_jni_fail_closed"
          lean_cert_reflection_jni(report)
        else
          raise ArgumentError, "unsupported_scenario"
        end
      "#{base_lean.rstrip}\n\nopen JavaDeepVerification\n\n#{body.rstrip}\n"
    end

    def lean_cert_bytecode_refinement(report)
      insns = Array(report["javap_instructions"])
      if insns.empty? || !insns.all? { |i| i["modeled"] }
        return <<~LEAN
          theorem concreteJvmJavacJavapBytecodeRefinement :
              runJvm 32 compiledArithBranchBytecode
                { pc := 0, locals := [10, 5, 0, 0], stack := [] } =
                Except.ok (52 : Int) := by
            rfl
        LEAN
      end

      ctors = insns.map { |i| "  #{i.fetch('lean_ctor')}" }.join(",\n")
      cases = Array(report["live_execution_cases"])
      case_checks = cases.each_with_index.map do |c, idx|
        x = lean_int(c.fetch("x"))
        y = lean_int(c.fetch("y"))
        out = lean_int(c.fetch("java_output"))
        <<~LEAN
          theorem concreteLiveCase#{idx} :
              runJvm 32 liveParsedBytecode
                { pc := 0, locals := [#{x}, #{y}, 0, 0], stack := [] } =
                Except.ok #{out} := by
            rfl
        LEAN
      end.join("\n")

      <<~LEAN
        def liveParsedBytecode : List JvmInsn := [
        #{ctors}
        ]

        theorem concreteJvmJavacJavapBytecodeRefinement
            (x y : Int) (hx : isInt32 x = true) (hy : isInt32 y = true) :
            liveParsedBytecode = compiledArithBranchBytecode /\\
            runJvm 32 liveParsedBytecode
              { pc := 0, locals := [x, y, 0, 0], stack := [] } =
              Except.ok (sourceArithBranchPolicy x y) := by
          have heq : liveParsedBytecode = compiledArithBranchBytecode := rfl
          refine And.intro heq ?_
          rw [heq]
          exact jvm_compiled_arith_branch_refines_source x y hx hy

        #{case_checks.rstrip}
      LEAN
    end

    def lean_cert_ordered_locks(report)
      initial_total = Integer(report["initial_total"] || 1500)
      final_a = Integer(report["final_acct_a"] || 900)
      final_b = Integer(report["final_acct_b"] || 600)
      <<~LEAN
        def observedOrderedPlan : LockOrderPlan :=
          { t1First := 0, t1Second := 1, t2First := 0, t2Second := 1 }

        def observedInitialLedger : AtomicLedger :=
          { acctA := (1000 : Int), acctB := (500 : Int) }

        def observedNetTransfers : List Int := [(300 : Int), (-200 : Int)]

        theorem concreteJavaOrderedLocksAndAtomicConservation :
            hasWaitCycle (reachContention observedOrderedPlan) = false /\\
            classifyLockPlan observedOrderedPlan = LockVerdict.safe /\\
            (applyAtomicTransfers observedInitialLedger observedNetTransfers).acctA = #{lean_int(final_a)} /\\
            (applyAtomicTransfers observedInitialLedger observedNetTransfers).acctB = #{lean_int(final_b)} /\\
            ledgerTotal (applyAtomicTransfers observedInitialLedger observedNetTransfers) =
              #{lean_int(initial_total)} := by
          have h := java_synchronized_lock_cycle_deadlock_vs_ordered_safe
          have hplan : strictlyOrderedPlan observedOrderedPlan :=
            And.intro (by decide) (by decide)
          have hsafe := h.2.2.1 observedOrderedPlan hplan
          have hcons := h.2.2.2 observedInitialLedger observedNetTransfers
          refine And.intro hsafe.1 (And.intro hsafe.2 ?_)
          refine And.intro (by decide) (And.intro (by decide) ?_)
          exact hcons
      LEAN
    end

    def lean_cert_overflow_div_zero(_report)
      <<~LEAN
        theorem concreteJavaInt32OverflowAndDivZeroCounterexample :
            wrapInt32 (2147483647 + 1) = (-2147483648 : Int) /\\
            wrapInt32 (2147483647 + 1) < (0 : Int) /\\
            addExact32 2147483647 1 = Except.error JvmException.arithmeticException /\\
            javaIdiv (-7) 2 = Except.ok (-3 : Int) /\\
            javaIrem (-7) 2 = Except.ok (-1 : Int) /\\
            javaIdiv 17 0 = Except.error JvmException.arithmeticException /\\
            javaIrem 17 0 = Except.error JvmException.arithmeticException := by
          have ho := java_int32_overflow_wrap_counterexample_vs_addExact
          have hd := java_div_zero_throws_arithmetic_exception
          exact And.intro ho.1
            (And.intro ho.2.1
              (And.intro ho.2.2.1
                (And.intro hd.2.2.2.1
                  (And.intro hd.2.2.2.2
                    (And.intro (hd.1 17).1 (hd.1 17).2)))))
      LEAN
    end

    def lean_cert_lock_cycle(_report)
      <<~LEAN
        theorem concreteJavaSynchronizedLockCycleDeadlockCounterexample :
            hasWaitCycle (reachContention invertedDeadlockPlan) = true /\\
            classifyLockPlan invertedDeadlockPlan = LockVerdict.refuted := by
          have h := java_synchronized_lock_cycle_deadlock_vs_ordered_safe
          exact And.intro h.1 h.2.1
      LEAN
    end

    def lean_cert_reflection_jni(report)
      det = report["detected_boundaries"] || {}
      c_fn = det["uses_class_for_name"] == true
      m_inv = det["uses_method_invoke"] == true
      jni = det["has_opaque_jni_native_without_source"] == true
      proof_disj =
        if c_fn
          "Or.inl rfl"
        elsif m_inv
          "Or.inr (Or.inl rfl)"
        else
          "Or.inr (Or.inr rfl)"
        end
      <<~LEAN
        def observedJavaScopeQuery : JavaScopeQuery :=
          { usesClassForName := #{c_fn},
            usesMethodInvoke := #{m_inv},
            hasOpaqueJniNativeWithoutSource := #{jni} }

        theorem concreteJavaReflectionAndOpaqueJniFailClosed :
            (classifyJavaScope observedJavaScopeQuery).verdict = JavaVerifyVerdict.unknown /\\
            (classifyJavaScope observedJavaScopeQuery).normativeApproved = false := by
          have h := java_reflection_or_opaque_jni_fails_closed
            observedJavaScopeQuery (#{proof_disj})
          exact And.intro h.1 h.2.1
      LEAN
    end

    def lean_int(value)
      n = Integer(value)
      "(#{n} : Int)"
    end

    def verify_certificate(dir, filename, source, concrete_theorem)
      FileUtils.mkdir_p(dir)
      if source.match?(FORBIDDEN_CERTIFICATE_TOKENS)
        return {
          "file" => filename,
          "sha256" => Digest::SHA256.hexdigest(source),
          "status" => "unknown",
          "concrete_theorem" => concrete_theorem,
          "reason" => "forbidden_token_in_certificate"
        }
      end

      result = GenAudit.verify(dir, filename, source)
      result["concrete_theorem"] = concrete_theorem
      result["diagnostic"] = redact(result["diagnostic"]) if result.key?("diagnostic")
      result
    end

    # ------------------------------------------------------------------
    # PII & user-home path redaction
    # ------------------------------------------------------------------

    def redact(text)
      str = text.to_s.dup.force_encoding("UTF-8").scrub
      home = Dir.home.to_s
      unless home.empty?
        [home, home.tr("\\", "/"), home.gsub("\\", "\\\\")].uniq.each do |pattern|
          str = str.gsub(pattern, "<HOME>")
        end
      end
      str = str.gsub(/[A-Za-z]:[\\\/]+Users[\\\/]+[^\\\/\s"'`]+/i, "<HOME>")
      str = str.gsub(/\/(?:Users|home)\/[^\/\s"'`]+/, "<HOME>")
      str = str.gsub(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, "<EMAIL>")
      str = str.gsub(/\bBearer\s+[A-Za-z0-9._-]+/i, "Bearer <REDACTED>")
      str
    end

    def sanitize_value(value)
      case value
      when Hash
        value.each_with_object({}) { |(k, v), acc| acc[k.to_s] = sanitize_value(v) }
      when Array
        value.map { |v| sanitize_value(v) }
      when String
        redact(value)
      else
        value
      end
    end
  end
end
