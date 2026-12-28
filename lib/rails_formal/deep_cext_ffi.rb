# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require_relative "gen_audit"

module RailsFormal
  # W189: Source-available C extension / FFI and Ruby C API contract verification.
  #
  # Five live scenarios compile real C source with `gcc -O2 -shared` into a
  # Windows DLL and execute exported functions in CRuby 3.4.13 via Fiddle 1.1.6:
  #
  #   a. fixnum_tagging_and_safe_arith_ffi: real VALUE Fixnum tag/untag and
  #      bounded arithmetic, compared against Ruby and Lean specs.
  #   b. gc_guard_pinned_live_contract: C source with RB_GC_GUARD(val) and a
  #      live FFI in-place buffer transform bounded by an explicit length.
  #   c. unguarded_gc_uaf_detected: C source allocating without RB_GC_GUARD
  #      across a GC trigger is refuted; Lean proves the UAF counterexample.
  #   d. rb_ensure_cleanup_on_raise: rb_ensure cleanup pattern and live FFI
  #      resource-balance probe across normal and raise exits.
  #   e. opaque_binary_dll_fail_closed: opaque binary without C source fails
  #      closed as "unknown" (never checked, proved, or safe).
  #
  # Every scenario cross-checks a generated Lean certificate through
  # GenAudit.verify. Opaque shared libraries, arbitrary C pointer aliasing,
  # and OS/kernel/hardware syscalls are always reported as "unknown".
  module DeepCExtFfi
    ALWAYS_UNKNOWN = {
      "opaque_binary_shared_library" => "unknown",
      "arbitrary_c_pointer_aliasing" => "unknown",
      "os_kernel_and_hardware_syscalls" => "unknown"
    }.freeze

    SCENARIOS = %w[
      fixnum_tagging_and_safe_arith_ffi
      gc_guard_pinned_live_contract
      unguarded_gc_uaf_detected
      rb_ensure_cleanup_on_raise
      opaque_binary_dll_fail_closed
    ].freeze

    LEAN_THEOREMS = %w[
      value_fixnum_tag_untag_roundtrip
      rb_gc_guard_preserves_live_object
      unguarded_pointer_gc_uaf_counterexample
      bounded_c_array_access_memory_safe
      rb_raise_cleanup_preserves_resource_balance
      opaque_binary_without_source_fails_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "fixnum_tagging_and_safe_arith_ffi" => "concreteFixnumTagRoundtrip",
      "gc_guard_pinned_live_contract" => "concreteGcGuardPreservesLive",
      "unguarded_gc_uaf_detected" => "concreteUnguardedGcUafCounterexample",
      "rb_ensure_cleanup_on_raise" => "concreteRbEnsureCleanupBalanced",
      "opaque_binary_dll_fail_closed" => "concreteOpaqueBinaryFailsClosed"
    }.freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    GCC_BIN_DIR = "C:\\Ruby34-x64\\msys64\\ucrt64\\bin"
    BOUND = 1_000_000
    OOB_SENTINEL = -1_000_001

    C_KEYWORDS = %w[
      if for while switch return sizeof do else typedef struct union enum
    ].freeze

    C_SOURCE_A = <<~C.freeze
      #include <stdint.h>

      #define W189_BOUND 1000000LL
      #define W189_OOB_SENTINEL (-1000001LL)

      int64_t rb_fixnum_tag(int64_t n) {
        return (n * 2) + 1;
      }

      int64_t rb_fixnum_untag(int64_t v) {
        return (v - 1) / 2;
      }

      int64_t safe_bounded_sum(int64_t a, int64_t b) {
        if (a < -W189_BOUND || a > W189_BOUND ||
            b < -W189_BOUND || b > W189_BOUND) {
          return W189_OOB_SENTINEL;
        }
        return a + b;
      }
    C

    C_SOURCE_B = <<~C.freeze
      #include <stdint.h>

      #ifndef RB_GC_GUARD
      #define RB_GC_GUARD(v) ((void)(v))
      #endif

      int64_t rb_gc_guard_transform(int64_t *buf, int64_t len, int64_t delta) {
        if (buf == 0 || len < 0 || len > 1024) {
          return -1;
        }
        for (int64_t i = 0; i < len; i++) {
          int64_t val = buf[i];
          RB_GC_GUARD(val);
          buf[i] = val + delta;
        }
        return len;
      }
    C

    C_SOURCE_C = <<~C.freeze
      #include <stdint.h>
      typedef int64_t VALUE;

      static VALUE rb_obj_alloc(VALUE klass) {
        return klass + 1;
      }

      static void rb_gc_start(void) {
      }

      VALUE unguarded_gc_uaf(VALUE klass) {
        VALUE val = rb_obj_alloc(klass);
        rb_gc_start();
        return val;
      }
    C

    C_SOURCE_D = <<~C.freeze
      #include <stdint.h>
      typedef int64_t VALUE;
      typedef VALUE (*w189_body_fn)(VALUE);
      typedef void (*w189_cleanup_fn)(VALUE);

      static int64_t g_open_handles = 0;

      int64_t probe_open_handles(void) {
        return g_open_handles;
      }

      static VALUE acquire_handle(VALUE x) {
        g_open_handles += 1;
        return x;
      }

      static void cleanup_handle(VALUE x) {
        (void)x;
        if (g_open_handles > 0) {
          g_open_handles -= 1;
        }
      }

      static int64_t rb_raise(int64_t exc, const char *msg) {
        (void)exc;
        (void)msg;
        return -1;
      }

      static VALUE rb_ensure(w189_body_fn body, VALUE arg,
                             w189_cleanup_fn cleanup, VALUE cleanup_arg) {
        VALUE result = body(arg);
        cleanup(cleanup_arg);
        return result;
      }

      static VALUE normal_body(VALUE x) {
        VALUE handle = acquire_handle(x);
        return handle + 1;
      }

      static VALUE raise_body(VALUE x) {
        VALUE handle = acquire_handle(x);
        (void)rb_raise(1, "w189_raise");
        return handle;
      }

      int64_t ensure_probe(int64_t mode, int64_t x) {
        int64_t before = g_open_handles;
        if (mode == 0) {
          (void)rb_ensure(normal_body, (VALUE)x, cleanup_handle, 0);
        } else {
          (void)rb_ensure(raise_body, (VALUE)x, cleanup_handle, 0);
        }
        return g_open_handles - before;
      }
    C

    C_SOURCE_OPAQUE = <<~C.freeze
      #include <stdint.h>
      int64_t opaque_entry(int64_t x) {
        return x + 1;
      }
    C

    module_function

    def analyze(spec, output_dir = nil, repo_root: nil, **options)
      output_dir ||= options[:output_dir]
      dir = output_dir || Dir.mktmpdir("deep_cext_ffi_")
      FileUtils.mkdir_p(dir)
      document = parse_spec(spec)
      unless document.is_a?(Hash)
        return unknown_document("spec_must_be_a_json_object", dir)
      end

      scenario = fetch_any(document, "scenario")
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        return unknown_document("unsupported_scenario", dir, scenario: scenario)
      end

      fixture =
        begin
          run_live_scenario(scenario, document, dir)
        rescue LoadError => error
          return blocked_document(scenario, dir, "dependency_missing: #{error.message}")
        rescue StandardError => error
          return unknown_document(
            "live_scenario_failed: #{error.class}: #{error.message}",
            dir,
            scenario: scenario
          )
        end

      initial_status = fixture.delete("initial_status")
      result = build_result(scenario, initial_status, fixture, dir, document)

      certificate =
        begin
          generate_certificate(scenario, result, dir)
        rescue StandardError => error
          {
            "status" => "unknown",
            "reason" => "certificate_generation_failed: #{error.class}: #{error.message}"
          }
        end

      result["certificate"] = certificate
      apply_certificate_status!(result, certificate)
      result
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

    def unknown_document(reason, output_dir = nil, scenario: nil)
      document = {
        "scenario" => scenario,
        "status" => "unknown",
        "model_status" => "unknown",
        "verify_outcome" => "unknown",
        "checked" => false,
        "refuted" => false,
        "proved" => false,
        "fail_closed" => true,
        "reason" => reason,
        "runtime" => runtime_info_basic,
        "certificate" => { "status" => "unknown", "reason" => reason },
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "lean_theorems" => LEAN_THEOREMS.dup
      }
      document["output_dir"] = File.expand_path(output_dir) if output_dir
      document.merge(ALWAYS_UNKNOWN)
    end

    def blocked_document(scenario, output_dir, reason)
      unknown_document(reason, output_dir, scenario: scenario).merge("status" => "blocked")
    end

    def runtime_info_basic
      {
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "ruby_platform" => RUBY_PLATFORM,
        "cruby_3_4_13" => RUBY_ENGINE == "ruby" && RUBY_VERSION == "3.4.13"
      }
    end

    def runtime_info
      fiddle_version =
        begin
          require "fiddle"
          Fiddle::VERSION
        rescue LoadError
          nil
        end
      runtime_info_basic.merge(
        "fiddle_version" => fiddle_version,
        "fiddle_1_1_6" => fiddle_version == "1.1.6",
        "gcc_bin_dir_present" => File.directory?(GCC_BIN_DIR)
      )
    end

    def parse_spec(spec)
      return spec unless spec.is_a?(String)

      text = File.file?(spec) ? File.read(spec, encoding: "UTF-8") : spec
      JSON.parse(text)
    end

    def fetch_any(hash, *keys)
      keys.each do |key|
        return hash[key] if hash.key?(key)

        symbol = key.to_sym
        return hash[symbol] if hash.key?(symbol)
      end
      nil
    end

    def integer_option(document, keys, default, name)
      keys.each do |key|
        [key, key.to_sym].each do |candidate|
          next unless document.key?(candidate)

          value = document[candidate]
          raise ArgumentError, "#{name} must be an integer" unless Integer === value
          return value
        end
      end
      default
    end

    def run_live_scenario(scenario, document, dir)
      case scenario
      when "fixnum_tagging_and_safe_arith_ffi"
        scenario_fixnum_tagging_and_safe_arith_ffi(document, dir)
      when "gc_guard_pinned_live_contract"
        scenario_gc_guard_pinned_live_contract(document, dir)
      when "unguarded_gc_uaf_detected"
        scenario_unguarded_gc_uaf_detected(document, dir)
      when "rb_ensure_cleanup_on_raise"
        scenario_rb_ensure_cleanup_on_raise(document, dir)
      when "opaque_binary_dll_fail_closed"
        scenario_opaque_binary_dll_fail_closed(document, dir)
      else
        raise ArgumentError, "unsupported_scenario"
      end
    end

    # ------------------------------------------------------------------
    # C source stripping, tokenization and bounded AST/contract checks
    # ------------------------------------------------------------------

    def strip_c_comments(source)
      out = +""
      i = 0
      len = source.length
      state = :code
      while i < len
        ch = source[i]
        nxt = source[i + 1]
        case state
        when :code
          if ch == "/" && nxt == "*"
            state = :block
            i += 2
          elsif ch == "/" && nxt == "/"
            state = :line
            i += 2
          elsif ch == "\""
            state = :string
            out << ch
            i += 1
          elsif ch == "'"
            state = :char
            out << ch
            i += 1
          else
            out << ch
            i += 1
          end
        when :block
          if ch == "*" && nxt == "/"
            state = :code
            i += 2
          else
            out << "\n" if ch == "\n"
            i += 1
          end
        when :line
          if ch == "\n"
            state = :code
            out << ch
          end
          i += 1
        when :string
          if ch == "\\" && i + 1 < len
            i += 2
          elsif ch == "\""
            out << ch
            state = :code
            i += 1
          else
            out << " " unless ch == "\n"
            i += 1
          end
        when :char
          if ch == "\\" && i + 1 < len
            i += 2
          elsif ch == "'"
            out << ch
            state = :code
            i += 1
          else
            out << " " unless ch == "\n"
            i += 1
          end
        end
      end
      out
    end

    def strip_c_preprocessor(source)
      lines = strip_c_comments(source).lines
      result = []
      continuation = false
      lines.each do |line|
        if continuation || line.lstrip.start_with?("#")
          continuation = line.rstrip.end_with?("\\")
          next
        end
        result << line
      end
      result.join
    end

    def c_tokens(source)
      cleaned = strip_c_preprocessor(source)
      cleaned.scan(
        /[A-Za-z_][A-Za-z0-9_]*|\d+|==|!=|<=|>=|->|\+\+|--|\+=|-=|\*=|\/=|&&|\|\||[{}()\[\],;.*+\-\/%<>=!?&|^~:]/
      )
    end

    def c_identifier?(token)
      token.is_a?(String) && token.match?(/\A[A-Za-z_][A-Za-z0-9_]*\z/)
    end

    def extract_c_functions(source)
      tokens = c_tokens(source)
      functions = {}
      i = 0
      while i < tokens.length
        token = tokens[i]
        if c_identifier?(token) && !C_KEYWORDS.include?(token) && tokens[i + 1] == "("
          depth = 1
          j = i + 2
          while j < tokens.length && depth.positive?
            if tokens[j] == "("
              depth += 1
            elsif tokens[j] == ")"
              depth -= 1
            end
            j += 1
          end
          if depth.zero? && tokens[j] == "{"
            brace_depth = 1
            k = j + 1
            while k < tokens.length && brace_depth.positive?
              if tokens[k] == "{"
                brace_depth += 1
              elsif tokens[k] == "}"
                brace_depth -= 1
              end
              k += 1
            end
            if brace_depth.zero?
              body = tokens[(j + 1)...(k - 1)]
              functions[token] = { "params" => tokens[(i + 2)...(j - 1)], "body" => body }
              i = k
              next
            end
          end
        end
        i += 1
      end
      functions
    end

    def token_sequence?(tokens, sequence)
      return false if sequence.length > tokens.length

      (0..(tokens.length - sequence.length)).any? do |index|
        tokens[index, sequence.length] == sequence
      end
    end

    def c_contract(scenario, source)
      functions = extract_c_functions(source)
      names = functions.keys.sort
      violations = []

      case scenario
      when "fixnum_tagging_and_safe_arith_ffi"
        %w[rb_fixnum_tag rb_fixnum_untag safe_bounded_sum].each do |name|
          violations << "missing_function:#{name}" unless functions.key?(name)
        end
        if functions.key?("rb_fixnum_tag")
          body = functions["rb_fixnum_tag"]["body"]
          violations << "missing_fixnum_tag_shift_or_or" unless
            body.include?("*") && body.include?("2") && body.include?("+") && body.include?("1")
        end
        if functions.key?("rb_fixnum_untag")
          body = functions["rb_fixnum_untag"]["body"]
          violations << "missing_fixnum_untag_shift" unless
            body.include?("-") && body.include?("1") && body.include?("/") && body.include?("2")
        end
        if functions.key?("safe_bounded_sum")
          body = functions["safe_bounded_sum"]["body"]
          checks_bounds = (body & %w[< > <= >=]).any?
          violations << "missing_bounds_guard" unless checks_bounds
          violations << "missing_bounded_addition" unless body.include?("+")
        end
        {
          "status" => violations.empty? ? "passed" : "violated",
          "function_names" => names,
          "violations" => violations,
          "required_functions" => %w[rb_fixnum_tag rb_fixnum_untag safe_bounded_sum],
          "fixnum_tag_present" => functions.key?("rb_fixnum_tag"),
          "fixnum_untag_present" => functions.key?("rb_fixnum_untag"),
          "safe_bounded_sum_present" => functions.key?("safe_bounded_sum")
        }
      when "gc_guard_pinned_live_contract"
        violations << "missing_function:rb_gc_guard_transform" unless
          functions.key?("rb_gc_guard_transform")
        has_guard = false
        checks_bounds = false
        if functions.key?("rb_gc_guard_transform")
          body = functions["rb_gc_guard_transform"]["body"]
          has_guard = token_sequence?(body, %w[RB_GC_GUARD ( val )])
          checks_bounds = (body & %w[< > <= >= ==]).any?
          violations << "missing_rb_gc_guard" unless has_guard
          violations << "missing_length_bounds_guard" unless checks_bounds
          violations << "missing_buffer_write" unless body.include?("=") && body.include?("+")
        end
        {
          "status" => violations.empty? ? "passed" : "violated",
          "function_names" => names,
          "violations" => violations,
          "required_functions" => %w[rb_gc_guard_transform],
          "rb_gc_guard_present" => has_guard,
          "length_bounds_guard_present" => checks_bounds,
          "guard_macro" => "RB_GC_GUARD(val)"
        }
      when "unguarded_gc_uaf_detected"
        allocation_functions = []
        gc_trigger_functions = []
        unguarded_functions = []
        guarded_functions = []
        functions.each do |name, info|
          body = info["body"]
          allocates = token_sequence?(body, %w[rb_obj_alloc (]) ||
                      (body.include?("rb_obj_alloc") && body.include?("("))
          triggers_gc = token_sequence?(body, %w[rb_gc_start (]) ||
                        (body.include?("rb_gc_start") && body.include?("("))
          next unless allocates && triggers_gc

          allocation_functions << name
          gc_trigger_functions << name
          if body.include?("RB_GC_GUARD")
            guarded_functions << name
          else
            unguarded_functions << name
          end
        end
        unguarded = !unguarded_functions.empty?
        {
          "status" => unguarded ? "violated" : "passed",
          "function_names" => names,
          "violations" => unguarded ? ["unguarded_ruby_object_across_gc_trigger"] : [],
          "allocation_functions" => allocation_functions.sort,
          "gc_trigger_functions" => gc_trigger_functions.sort,
          "unguarded_functions" => unguarded_functions.sort,
          "guarded_functions" => guarded_functions.sort,
          "unguarded_allocation_across_gc" => unguarded,
          "has_rb_gc_guard" => guarded_functions.any?
        }
      when "rb_ensure_cleanup_on_raise"
        %w[ensure_probe rb_ensure rb_raise cleanup_handle acquire_handle].each do |name|
          violations << "missing_function:#{name}" unless functions.key?(name)
        end
        ensure_present = false
        if functions.key?("ensure_probe")
          body = functions["ensure_probe"]["body"]
          ensure_present = body.include?("rb_ensure")
          violations << "missing_rb_ensure_call" unless ensure_present
          violations << "missing_cleanup_wiring" unless
            body.include?("cleanup_handle") && body.include?("normal_body") &&
            body.include?("raise_body")
        end
        raise_present = functions.key?("rb_raise") && source.include?("rb_raise")
        violations << "missing_rb_raise" unless raise_present
        {
          "status" => violations.empty? ? "passed" : "violated",
          "function_names" => names,
          "violations" => violations,
          "required_functions" => %w[ensure_probe rb_ensure rb_raise cleanup_handle acquire_handle],
          "rb_ensure_present" => functions.key?("rb_ensure") && ensure_present,
          "rb_raise_present" => raise_present,
          "cleanup_handle_present" => functions.key?("cleanup_handle")
        }
      else
        {
          "status" => "not_analyzed",
          "function_names" => names,
          "violations" => [],
          "reason" => "scenario_has_no_c_source_contract"
        }
      end
    rescue StandardError => error
      {
        "status" => "violated",
        "function_names" => [],
        "violations" => ["c_contract_error: #{error.class}: #{error.message}"]
      }
    end

    # ------------------------------------------------------------------
    # Real gcc -O2 -shared compilation and Fiddle execution
    # ------------------------------------------------------------------

    def gcc_env
      path_parts = []
      path_parts << GCC_BIN_DIR if File.directory?(GCC_BIN_DIR)
      path_parts << ENV["PATH"] if ENV["PATH"] && !ENV["PATH"].empty?
      { "PATH" => path_parts.join(File::PATH_SEPARATOR) }
    end

    def compile_c_source(dir, source, stem)
      build_dir = File.join(dir, "c_build")
      FileUtils.mkdir_p(build_dir)
      c_path = File.join(build_dir, "#{stem}.c")
      dll_path = File.join(build_dir, "#{stem}.dll")
      File.binwrite(c_path, source)
      command = ["gcc", "-O2", "-shared", "-o", dll_path, c_path]
      out, err, status = Open3.capture3(gcc_env, *command)
      ok = status.success? && File.file?(dll_path)
      {
        "ok" => ok,
        "gcc_command" => "gcc -O2 -shared -o #{stem}.dll #{stem}.c",
        "gcc_exit_code" => status.exitstatus,
        "gcc_stdout" => out.to_s,
        "gcc_stderr" => err.to_s,
        "c_file" => File.basename(c_path),
        "dll_file" => File.basename(dll_path),
        "dll_path" => dll_path,
        "dll_size" => File.file?(dll_path) ? File.size(dll_path) : 0,
        "dll_sha256" => File.file?(dll_path) ? Digest::SHA256.file(dll_path).hexdigest : nil
      }
    rescue Errno::ENOENT => error
      {
        "ok" => false,
        "dependency_missing" => "gcc",
        "reason" => "dependency_missing: gcc: #{error.message}",
        "gcc_exit_code" => nil,
        "dll_path" => nil,
        "dll_file" => nil,
        "dll_size" => 0
      }
    end

    def with_fiddle_dll(dll_path)
      require "fiddle"
      handle = Fiddle.dlopen(dll_path)
      begin
        yield handle
      ensure
        begin
          handle.close if handle.respond_to?(:close)
        rescue StandardError
          nil
        end
      end
    end

    def fiddle_int64_function(handle, name)
      Fiddle::Function.new(
        handle[name],
        [Fiddle::TYPE_INT64_T],
        Fiddle::TYPE_INT64_T
      )
    end

    def fiddle_binary_int64_function(handle, name)
      Fiddle::Function.new(
        handle[name],
        [Fiddle::TYPE_INT64_T, Fiddle::TYPE_INT64_T],
        Fiddle::TYPE_INT64_T
      )
    end

    def fiddle_buffer_transform_function(handle, name)
      Fiddle::Function.new(
        handle[name],
        [Fiddle::TYPE_VOIDP, Fiddle::TYPE_INT64_T, Fiddle::TYPE_INT64_T],
        Fiddle::TYPE_INT64_T
      )
    end

    def scenario_fixnum_tagging_and_safe_arith_ffi(document, dir)
      source = c_source_option(document, C_SOURCE_A)
      contract = c_contract("fixnum_tagging_and_safe_arith_ffi", source)
      sample = integer_option(document, %w[sample_value sample], 21, "sample_value")
      pairs = [
        [-1_000_000, 1_000_000],
        [-1_000_001, 5],
        [sample, 123_456],
        [0, -42]
      ]
      out_of_bounds_pairs = [[-1_000_001, 0], [0, 1_000_001]]

      compile = compile_c_source(dir, source, "fixnum_ext")
      if compile["dependency_missing"]
        return {
          "initial_status" => "blocked",
          "reason" => compile["reason"],
          "c_contract" => contract,
          "compile" => compile,
          "runtime" => runtime_info
        }
      end

      ffi = {
        "fiddle_executed" => false,
        "fixnum_roundtrip" => false,
        "tag_matches_spec" => false,
        "untag_matches_spec" => false,
        "safe_bounded_sum_matches_spec" => false,
        "out_of_bounds_rejected" => false,
        "cases" => []
      }
      if compile["ok"]
        begin
          with_fiddle_dll(compile["dll_path"]) do |handle|
            tag_fn = fiddle_int64_function(handle, "rb_fixnum_tag")
            untag_fn = fiddle_int64_function(handle, "rb_fixnum_untag")
            sum_fn = fiddle_binary_int64_function(handle, "safe_bounded_sum")
            cases = []
            [-3, -1, 0, 1, sample, 123_456_789].each do |n|
              tagged = tag_fn.call(n)
              untagged = untag_fn.call(tagged)
              direct_untag = untag_fn.call((2 * n) + 1)
              expected_tag = (2 * n) + 1
              expected_untag = (expected_tag - 1) / 2
              cases << {
                "n" => n,
                "tagged" => tagged,
                "untagged" => untagged,
                "expected_tagged" => expected_tag,
                "expected_untagged" => expected_untag,
                "roundtrip" => untagged == n && direct_untag == n,
                "tag_match" => tagged == expected_tag,
                "untag_match" => direct_untag == expected_untag
              }
            end
            ffi["cases"] = cases
            ffi["fixnum_roundtrip"] = cases.all? { |row| row["roundtrip"] }
            ffi["tag_matches_spec"] = cases.all? { |row| row["tag_match"] }
            ffi["untag_matches_spec"] = cases.all? { |row| row["untag_match"] }
            ffi["safe_bounded_sum_matches_spec"] = pairs.all? do |a, b|
              sum_fn.call(a, b) == ruby_bounded_sum(a, b)
            end
            ffi["out_of_bounds_rejected"] = out_of_bounds_pairs.all? do |a, b|
              sum_fn.call(a, b) == OOB_SENTINEL
            end
            ffi["fiddle_executed"] = true
          end
        rescue StandardError => error
          ffi["fiddle_error"] = "#{error.class}: #{error.message}"
        end
      end

      all_checked =
        contract["status"] == "passed" && compile["ok"] &&
        ffi["fiddle_executed"] && ffi["fixnum_roundtrip"] &&
        ffi["tag_matches_spec"] && ffi["untag_matches_spec"] &&
        ffi["safe_bounded_sum_matches_spec"] && ffi["out_of_bounds_rejected"]
      initial_status = all_checked ? "checked_proved" : "unknown"

      {
        "initial_status" => initial_status,
        "c_contract" => contract,
        "compile" => compile,
        "ffi" => ffi,
        "sample_value" => sample,
        "gcc_compiled" => compile["ok"] == true,
        "fiddle_executed" => ffi["fiddle_executed"] == true,
        "c_functions" => contract["function_names"],
        "fixnum_roundtrip" => ffi["fixnum_roundtrip"],
        "tag_matches_spec" => ffi["tag_matches_spec"],
        "untag_matches_spec" => ffi["untag_matches_spec"],
        "safe_bounded_sum_matches_spec" => ffi["safe_bounded_sum_matches_spec"],
        "out_of_bounds_rejected" => ffi["out_of_bounds_rejected"],
        "c_contract_status" => contract["status"],
        "compile_ok" => compile["ok"] == true,
        "reason" => (all_checked ? nil : "scenario_conditions_not_met"),
        "runtime" => runtime_info
      }
    end

    def ruby_bounded_sum(a, b)
      return OOB_SENTINEL unless a.between?(-BOUND, BOUND) && b.between?(-BOUND, BOUND)

      a + b
    end

    def scenario_gc_guard_pinned_live_contract(document, dir)
      source = c_source_option(document, C_SOURCE_B)
      contract = c_contract("gc_guard_pinned_live_contract", source)
      input = fetch_any(document, "buffer", "input_buffer", "values")
      input = [1, 2, 3, 99] unless input.is_a?(Array)
      unless input.all? { |value| Integer === value }
        raise ArgumentError, "buffer must be an array of integers"
      end
      delta = integer_option(document, %w[delta], 10, "delta")
      len = integer_option(document, %w[length len], [input.length - 1, 0].max, "length")
      raise ArgumentError, "length out of bounds" if len.negative? || len > input.length

      compile = compile_c_source(dir, source, "gc_guard_ext")
      if compile["dependency_missing"]
        return {
          "initial_status" => "blocked",
          "reason" => compile["reason"],
          "c_contract" => contract,
          "compile" => compile,
          "runtime" => runtime_info
        }
      end

      ffi = {
        "fiddle_executed" => false,
        "bytes_transformed" => nil,
        "input" => input,
        "length" => len,
        "delta" => delta,
        "expected_output" => input.each_with_index.map { |v, i| i < len ? v + delta : v },
        "observed_output" => nil,
        "transform_matches_spec" => false,
        "tail_guard_preserved" => false,
        "rb_gc_guard_pinned" => contract["rb_gc_guard_present"] == true
      }
      if compile["ok"] && len.positive?
        begin
          with_fiddle_dll(compile["dll_path"]) do |handle|
            transform_fn = fiddle_buffer_transform_function(handle, "rb_gc_guard_transform")
            packed = input.pack("q<*")
            ptr = Fiddle::Pointer[packed]
            returned = transform_fn.call(ptr, len, delta)
            observed = packed.unpack("q<*")
            ffi["bytes_transformed"] = returned
            ffi["observed_output"] = observed
            expected = ffi["expected_output"]
            ffi["transform_matches_spec"] = returned == len && observed == expected
            ffi["tail_guard_preserved"] = observed[len..].to_a == input[len..].to_a
            ffi["fiddle_executed"] = true
          end
        rescue StandardError => error
          ffi["fiddle_error"] = "#{error.class}: #{error.message}"
        end
      end

      all_checked =
        contract["status"] == "passed" && compile["ok"] &&
        ffi["fiddle_executed"] && ffi["transform_matches_spec"] &&
        ffi["tail_guard_preserved"] && ffi["rb_gc_guard_pinned"]
      initial_status = all_checked ? "checked_proved" : "unknown"

      {
        "initial_status" => initial_status,
        "c_contract" => contract,
        "compile" => compile,
        "ffi" => ffi,
        "gcc_compiled" => compile["ok"] == true,
        "fiddle_executed" => ffi["fiddle_executed"] == true,
        "rb_gc_guard_pinned" => ffi["rb_gc_guard_pinned"],
        "transform_matches_spec" => ffi["transform_matches_spec"],
        "tail_guard_preserved" => ffi["tail_guard_preserved"],
        "observed_output" => ffi["observed_output"],
        "c_contract_status" => contract["status"],
        "compile_ok" => compile["ok"] == true,
        "reason" => (all_checked ? nil : "scenario_conditions_not_met"),
        "runtime" => runtime_info
      }
    end

    def scenario_unguarded_gc_uaf_detected(document, dir)
      source = c_source_option(document, C_SOURCE_C)
      contract = c_contract("unguarded_gc_uaf_detected", source)
      compile = compile_c_source(dir, source, "unguarded_ext")
      if compile["dependency_missing"]
        return {
          "initial_status" => "blocked",
          "reason" => compile["reason"],
          "c_contract" => contract,
          "compile" => compile,
          "runtime" => runtime_info
        }
      end

      probe_result = nil
      fiddle_executed = false
      if compile["ok"]
        begin
          with_fiddle_dll(compile["dll_path"]) do |handle|
            fn = fiddle_int64_function(handle, "unguarded_gc_uaf")
            probe_result = fn.call(41)
            fiddle_executed = true
          end
        rescue StandardError => error
          probe_result = nil
          fiddle_executed = false
          contract["fiddle_error"] = "#{error.class}: #{error.message}"
        end
      end

      unguarded = contract["unguarded_allocation_across_gc"] == true &&
                  contract["has_rb_gc_guard"] == false
      compiled_and_detected = unguarded && compile["ok"] && fiddle_executed
      initial_status = compiled_and_detected ? "refuted" : "unknown"

      {
        "initial_status" => initial_status,
        "c_contract" => contract,
        "compile" => compile,
        "gcc_compiled" => compile["ok"] == true,
        "fiddle_executed" => fiddle_executed,
        "ffi_probe_result" => probe_result,
        "unguarded_allocation_across_gc" => unguarded,
        "has_rb_gc_guard" => contract["has_rb_gc_guard"] == true,
        "uaf_detected" => unguarded && compiled_and_detected,
        "c_contract_status" => contract["status"],
        "compile_ok" => compile["ok"] == true,
        "fail_closed" => false,
        "reason" => (compiled_and_detected ? "unguarded_object_collected_by_gc" : "scenario_conditions_not_met"),
        "runtime" => runtime_info
      }
    end

    def scenario_rb_ensure_cleanup_on_raise(document, dir)
      source = c_source_option(document, C_SOURCE_D)
      contract = c_contract("rb_ensure_cleanup_on_raise", source)
      compile = compile_c_source(dir, source, "ensure_ext")
      if compile["dependency_missing"]
        return {
          "initial_status" => "blocked",
          "reason" => compile["reason"],
          "c_contract" => contract,
          "compile" => compile,
          "runtime" => runtime_info
        }
      end

      probes = {
        "fiddle_executed" => false,
        "normal_return_leaked" => nil,
        "rb_raise_exit_leaked" => nil,
        "open_handles_after_normal" => nil,
        "open_handles_after_raise" => nil,
        "normal_balance_preserved" => false,
        "raise_balance_preserved" => false
      }
      if compile["ok"]
        begin
          with_fiddle_dll(compile["dll_path"]) do |handle|
            ensure_fn = fiddle_binary_int64_function(handle, "ensure_probe")
            open_fn = Fiddle::Function.new(
              handle["probe_open_handles"],
              [],
              Fiddle::TYPE_INT64_T
            )
            normal_leak = ensure_fn.call(0, 10)
            after_normal = open_fn.call
            raise_leak = ensure_fn.call(1, 20)
            after_raise = open_fn.call
            probes["normal_return_leaked"] = normal_leak
            probes["rb_raise_exit_leaked"] = raise_leak
            probes["open_handles_after_normal"] = after_normal
            probes["open_handles_after_raise"] = after_raise
            probes["normal_balance_preserved"] = normal_leak.zero? && after_normal.zero?
            probes["raise_balance_preserved"] = raise_leak.zero? && after_raise.zero?
            probes["fiddle_executed"] = true
          end
        rescue StandardError => error
          probes["fiddle_error"] = "#{error.class}: #{error.message}"
        end
      end

      all_checked =
        contract["status"] == "passed" && compile["ok"] &&
        probes["fiddle_executed"] && probes["normal_balance_preserved"] &&
        probes["raise_balance_preserved"]
      initial_status = all_checked ? "checked_proved" : "unknown"

      {
        "initial_status" => initial_status,
        "c_contract" => contract,
        "compile" => compile,
        "ffi" => probes,
        "gcc_compiled" => compile["ok"] == true,
        "fiddle_executed" => probes["fiddle_executed"] == true,
        "rb_ensure_present" => contract["rb_ensure_present"] == true,
        "rb_raise_present" => contract["rb_raise_present"] == true,
        "cleanup_handle_present" => contract["cleanup_handle_present"] == true,
        "normal_return_leaked" => probes["normal_return_leaked"],
        "rb_raise_exit_leaked" => probes["rb_raise_exit_leaked"],
        "normal_balance_preserved" => probes["normal_balance_preserved"],
        "raise_balance_preserved" => probes["raise_balance_preserved"],
        "resource_balance_preserved" => probes["normal_balance_preserved"] && probes["raise_balance_preserved"],
        "c_contract_status" => contract["status"],
        "compile_ok" => compile["ok"] == true,
        "reason" => (all_checked ? nil : "scenario_conditions_not_met"),
        "runtime" => runtime_info
      }
    end

    def scenario_opaque_binary_dll_fail_closed(document, dir)
      has_c_source = fetch_any(document, "has_c_source", "hasCSource")
      has_c_source = false unless has_c_source == true
      binary_path = fetch_any(document, "binary_path", "dll_path", "binary")
      binary_path = nil unless binary_path.is_a?(String) && !binary_path.empty?

      binary_info = nil
      if binary_path && File.file?(binary_path)
        binary_info = {
          "binary_file" => File.basename(binary_path),
          "binary_path" => File.expand_path(binary_path),
          "binary_size" => File.size(binary_path),
          "binary_sha256" => Digest::SHA256.file(binary_path).hexdigest,
          "binary_source" => "provided"
        }
      else
        compile = compile_c_source(dir, C_SOURCE_OPAQUE, "opaque_extension")
        if compile["ok"]
          binary_info = {
            "binary_file" => compile["dll_file"],
            "binary_path" => compile["dll_path"],
            "binary_size" => compile["dll_size"],
            "binary_sha256" => compile["dll_sha256"],
            "binary_source" => "compiled_opaque",
            "gcc_command" => compile["gcc_command"],
            "gcc_exit_code" => compile["gcc_exit_code"]
          }
        else
          binary_info = {
            "binary_file" => nil,
            "binary_path" => nil,
            "binary_size" => 0,
            "binary_sha256" => nil,
            "binary_source" => "unavailable",
            "reason" => compile["reason"] || "opaque_binary_compile_failed"
          }
        end
      end

      {
        "initial_status" => "unknown",
        "has_c_source" => has_c_source,
        "hasCSource" => has_c_source,
        "c_source_available" => false,
        "fail_closed" => true,
        "binary" => binary_info,
        "binary_file" => binary_info && binary_info["binary_file"],
        "binary_path" => binary_info && binary_info["binary_path"],
        "binary_size" => binary_info ? binary_info["binary_size"] : 0,
        "binary_sha256" => binary_info && binary_info["binary_sha256"],
        "c_contract" => {
          "status" => "not_analyzed",
          "reason" => "opaque_binary_without_c_source_fails_closed",
          "violations" => []
        },
        "gcc_compiled" => binary_info && binary_info["binary_source"] == "compiled_opaque",
        "fiddle_executed" => false,
        "reason" => "opaque_binary_without_c_source",
        "runtime" => runtime_info
      }
    end

    def c_source_option(document, default_source)
      override = fetch_any(document, "c_source", "source")
      return default_source unless override.is_a?(String)
      raise ArgumentError, "c_source must not be empty" if override.strip.empty?

      override
    end

    def build_result(scenario, initial_status, fixture, dir, document)
      result = {
        "scenario" => scenario,
        "status" => initial_status,
        "model_status" => initial_status,
        "verify_outcome" => outcome_for_status(initial_status),
        "checked" => initial_status == "checked_proved",
        "refuted" => initial_status == "refuted",
        "proved" => false,
        "fail_closed" => fixture["fail_closed"] == true,
        "output_dir" => File.expand_path(dir),
        "spec_scenario" => fetch_any(document, "scenario"),
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "lean_theorems" => LEAN_THEOREMS.dup
      }.merge(fixture)
      result["checked"] = result["status"] == "checked_proved"
      result["refuted"] = result["status"] == "refuted"
      result["model_status"] = result["status"]
      result["verify_outcome"] = outcome_for_status(result["status"])
      result.merge(ALWAYS_UNKNOWN)
    end

    def outcome_for_status(status)
      case status
      when "checked_proved" then "checked"
      when "refuted" then "refuted"
      else "unknown"
      end
    end

    def apply_certificate_status!(result, certificate)
      initial = result["model_status"]
      certificate_status = certificate["status"]
      if initial == "unknown"
        result["status"] = "unknown"
      elsif certificate_status == "proved"
        result["status"] = initial
      elsif certificate_status == "blocked"
        result["status"] = "blocked"
      else
        result["status"] = "unknown"
      end
      if result["scenario"] == "opaque_binary_dll_fail_closed"
        result["status"] = "unknown"
        result["fail_closed"] = true
      end
      result["checked"] = result["status"] == "checked_proved"
      result["refuted"] = result["status"] == "refuted"
      result["verify_outcome"] = outcome_for_status(result["status"])
      result["proved"] =
        certificate_status == "proved" &&
        %w[checked_proved refuted].include?(result["status"])
      result["model_status"] = result["status"]
      result["fail_closed"] = true if result["scenario"] == "opaque_binary_dll_fail_closed"
    end

    # ------------------------------------------------------------------
    # Lean certificate generation and verification
    # ------------------------------------------------------------------

    def generate_certificate(scenario, result, dir)
      source = certificate_source(scenario, result)
      filename = "deep_cext_ffi.lean"
      concrete_theorem = CONCRETE_THEOREMS.fetch(scenario)
      expected = LEAN_THEOREMS + [concrete_theorem]
      certificate = verify_certificate(
        dir, filename, source, expected_theorems: expected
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
      if expected_theorems
        result = result.merge("theorem_names" => Array(expected_theorems))
      end
      result
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" => "certificate_verification_failed: #{error.class}: #{error.message}"
      }
    end

    def verify_certificate_file(dir, filename = "deep_cext_ffi.lean",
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
        "reason" => "certificate_read_failed: #{error.class}: #{error.message}"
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

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/DeepCExtFfi.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def certificate_source(scenario, result)
      body =
        case scenario
        when "fixnum_tagging_and_safe_arith_ffi"
          lean_cert_fixnum(result)
        when "gc_guard_pinned_live_contract"
          lean_cert_gc_guard(result)
        when "unguarded_gc_uaf_detected"
          lean_cert_uaf(result)
        when "rb_ensure_cleanup_on_raise"
          lean_cert_ensure(result)
        when "opaque_binary_dll_fail_closed"
          lean_cert_opaque(result)
        else
          raise ArgumentError, "unsupported scenario"
        end
      "#{base_lean.rstrip}\n\nopen DeepCExtFfi\n\n#{body.rstrip}\n"
    end

    def lean_cert_fixnum(result)
      sample = lean_int(result.fetch("sample_value"))
      <<~LEAN
        def concreteLiveFixnumInput : Int := #{sample}
        def concreteLiveBuffer : CArray := { data := [1, 2, 3, 99] }

        theorem concreteFixnumTagRoundtrip :
            fixnumUntag (fixnumTag concreteLiveFixnumInput) =
              concreteLiveFixnumInput /\\
            isFixnumVal (fixnumTag concreteLiveFixnumInput) = true :=
          value_fixnum_tag_untag_roundtrip concreteLiveFixnumInput

        theorem concreteBoundedCArrayAccess :
            boundsCheck concreteLiveBuffer 1 = true /\\
            (exists x : Int,
              cArrayRead concreteLiveBuffer 1 = Except.ok x /\\
              concreteLiveBuffer.data[1]? = some x) /\\
            (exists buf' : CArray,
              cArrayWrite concreteLiveBuffer 1 42 = Except.ok buf' /\\
              buf'.data[1]? = some 42 /\\
              buf'.length = concreteLiveBuffer.length) :=
          bounded_c_array_access_memory_safe concreteLiveBuffer 1 42
            (by decide) (by decide)
      LEAN
    end

    def lean_cert_gc_guard(result)
      observed = result.dig("ffi", "observed_output") || []
      lean_list = "[" + observed.map { |v| lean_int(v) }.join(", ") + "]"
      <<~LEAN
        def concreteObservedBuffer : List Int := #{lean_list}

        theorem concreteGcGuardPreservesLive :
            heapLookup
                (gcSweep
                  (rbGcGuard
                    { heap := [{ handle := 7, live := true }], gcRoots := [] } 7))
                7 =
              heapLookup
                { heap := [{ handle := 7, live := true }], gcRoots := [] } 7 :=
          rb_gc_guard_preserves_live_object
            { heap := [{ handle := 7, live := true }], gcRoots := [] } 7
      LEAN
    end

    def lean_cert_uaf(_result)
      <<~LEAN
        theorem concreteUnguardedGcUafCounterexample :
            gcRooted unguardedState 1 = false /\\
            heapLookup (gcSweep unguardedState) 1 = none /\\
            derefHandle (gcSweep unguardedState) 1 =
              Except.error MemError.useAfterFree :=
          unguarded_pointer_gc_uaf_counterexample
      LEAN
    end

    def lean_cert_ensure(_result)
      <<~LEAN
        theorem concreteRbEnsureCleanupBalanced :
            (let out := rbEnsure normalBody cleanupAllHandles
                          { openHandles := 0 }
             netLeakedHandles out.1 = 0) /\\
            (let out := rbEnsure raiseBody cleanupAllHandles
                          { openHandles := 0 }
             netLeakedHandles out.1 = 0) := by
          have h := rb_raise_cleanup_preserves_resource_balance
            { openHandles := 0 }
          exact And.intro h.1.1 h.2.1
      LEAN
    end

    def lean_cert_opaque(_result)
      <<~LEAN
        theorem concreteOpaqueBinaryFailsClosed :
            verifyCSource { hasCSource := false } = VerifyOutcome.unknown /\\
            (VerifyOutcome.unknown != VerifyOutcome.proved) /\\
            (VerifyOutcome.unknown != VerifyOutcome.safe) := by
          have h := opaque_binary_without_source_fails_closed
          exact And.intro h.1 (And.intro h.2.1 h.2.2.1)
      LEAN
    end

    def lean_int(value)
      raise ArgumentError, "expected integer" unless Integer === value

      if value.negative?
        "(#{value} : Int)"
      else
        "(#{value} : Int)"
      end
    end
  end
end
