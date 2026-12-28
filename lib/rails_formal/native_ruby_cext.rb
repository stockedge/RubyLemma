# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W194: Real `ruby.h` native CRuby C extension build, `require` execution,
  # and Ruby C API contract verification.
  #
  # Five scenarios compile real C extensions against the installed Ruby 3.4.13
  # headers with `gcc -O2 -shared`, then load the resulting `.so` through a real
  # `require` inside an isolated child CRuby process:
  #
  #   a. native_init_and_type_checked_arith: Init_native_ext_probe,
  #      rb_define_module, rb_define_singleton_method, NUM2LONG / LONG2NUM
  #      arithmetic and a real TypeError on a non-Integer argument.
  #   b. native_rb_gc_guard_across_gc_start: native Ruby string allocation,
  #      RB_GC_GUARD pinning, forced rb_gc_start(), exact "lean:ruby" result.
  #   c. native_rb_ensure_cleanup_on_rb_raise: native resource counter plus
  #      rb_ensure body calling rb_raise(rb_eRuntimeError, ...) and cleanup
  #      decrementing the counter back to zero.
  #   d. aliased_buffer_corruption_witness: real `.so` demonstrates overlapping
  #      naive forward copy corruption versus disjoint copy and memmove.
  #   e. opaque_so_without_source_fail_closed: opaque `.so` without C source
  #      always fails closed as "unknown".
  #
  # Every scenario cross-checks a generated Lean certificate through
  # GenAudit.verify. Opaque binary `.so` files, arbitrary C pointer aliasing,
  # and OS/kernel/compiler TCB are always reported as "unknown".
  module NativeRubyCExt
    ALWAYS_UNKNOWN = {
      "opaque_binary_so_without_source" => "unknown",
      "arbitrary_c_aliasing_undecidable" => "unknown",
      "os_kernel_and_compiler_tcb" => "unknown"
    }.freeze

    SCENARIOS = %w[
      native_init_and_type_checked_arith
      native_rb_gc_guard_across_gc_start
      native_rb_ensure_cleanup_on_rb_raise
      aliased_buffer_corruption_witness
      opaque_so_without_source_fail_closed
    ].freeze

    LEAN_THEOREMS = %w[
      init_registers_method_with_exact_arity
      num2long_rejects_non_integer_with_type_error
      rb_gc_guard_survives_forced_gc_start
      rb_ensure_releases_native_resource_on_rb_raise
      aliased_buffer_overwrite_counterexample
      opaque_so_binary_without_source_fails_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "native_init_and_type_checked_arith" =>
        "concreteNativeInitAndTypeCheckedArith",
      "native_rb_gc_guard_across_gc_start" =>
        "concreteNativeRbGcGuardAcrossGcStart",
      "native_rb_ensure_cleanup_on_rb_raise" =>
        "concreteNativeRbEnsureCleanupOnRbRaise",
      "aliased_buffer_corruption_witness" =>
        "concreteAliasedBufferCorruptionWitness",
      "opaque_so_without_source_fail_closed" =>
        "concreteOpaqueSoWithoutSourceFailClosed"
    }.freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    GCC_BIN_DIR = "C:\\Ruby34-x64\\msys64\\ucrt64\\bin"
    EXT_NAME = "native_ext_probe"
    PROBE_MODULE = "NativeExtProbe"
    EXPECTED_SAFE_ADD_A = 10
    EXPECTED_SAFE_ADD_B = 32
    EXPECTED_SAFE_ADD_RESULT = 42
    EXPECTED_GC_CONCAT = "lean:ruby"
    EXPECTED_COPY_OUTPUT = [10, 20, 30, 40].freeze
    CORRUPTED_OVERLAP_OUTPUT = [10, 20, 10, 20].freeze

    REGISTERED_RUBY_METHODS = %w[
      safe_add gc_guarded_concat ensure_on_raise open_resources aliasing_probe
    ].freeze

    REGISTERED_C_CALLBACKS = %w[
      rb_safe_add rb_gc_guarded_concat rb_ensure_on_raise
      rb_open_resources rb_aliasing_probe
    ].freeze

    C_KEYWORDS = %w[
      if for while switch return sizeof do else typedef struct union enum
    ].freeze

    C_SOURCE_EXT = <<~C.freeze
      #include <ruby.h>
      #include <string.h>

      static long native_open_resources = 0;

      static VALUE rb_safe_add(VALUE self, VALUE a, VALUE b) {
        (void)self;
        long x = NUM2LONG(a);
        long y = NUM2LONG(b);
        return LONG2NUM(x + y);
      }

      static VALUE rb_gc_guarded_concat(VALUE self, VALUE a, VALUE b) {
        (void)self;
        VALUE left = rb_str_dup(a);
        VALUE right = rb_str_dup(b);
        VALUE sep = rb_str_new_cstr(":");
        RB_GC_GUARD(left);
        RB_GC_GUARD(right);
        RB_GC_GUARD(sep);
        rb_gc_start();
        VALUE out = rb_str_new_cstr("");
        rb_str_concat(out, left);
        rb_str_concat(out, sep);
        rb_str_concat(out, right);
        return out;
      }

      static VALUE ensure_body(VALUE arg) {
        (void)arg;
        native_open_resources += 1;
        rb_raise(rb_eRuntimeError, "w194 native rb_raise inside rb_ensure body");
        return Qnil;
      }

      static VALUE ensure_cleanup(VALUE arg) {
        (void)arg;
        if (native_open_resources > 0) {
          native_open_resources -= 1;
        }
        return Qnil;
      }

      static VALUE rb_ensure_on_raise(VALUE self) {
        (void)self;
        rb_ensure(ensure_body, Qnil, ensure_cleanup, Qnil);
        return Qnil;
      }

      static VALUE rb_open_resources(VALUE self) {
        (void)self;
        return LONG2NUM(native_open_resources);
      }

      static VALUE rb_aliasing_probe(VALUE self) {
        (void)self;
        long overlap[8] = {10, 20, 30, 40, 0, 0, 0, 0};
        long disjoint[8] = {10, 20, 30, 40, 0, 0, 0, 0};
        long moved[8] = {10, 20, 30, 40, 0, 0, 0, 0};
        int i;
        for (i = 0; i < 4; i++) {
          overlap[2 + i] = overlap[i];
        }
        for (i = 0; i < 4; i++) {
          disjoint[4 + i] = disjoint[i];
        }
        memmove(&moved[2], &moved[0], 4 * sizeof(long));
        VALUE out = rb_ary_new_capa(12);
        for (i = 0; i < 4; i++) {
          rb_ary_push(out, LONG2NUM(overlap[2 + i]));
        }
        for (i = 0; i < 4; i++) {
          rb_ary_push(out, LONG2NUM(disjoint[4 + i]));
        }
        for (i = 0; i < 4; i++) {
          rb_ary_push(out, LONG2NUM(moved[2 + i]));
        }
        return out;
      }

      void Init_native_ext_probe(void) {
        VALUE mod = rb_define_module("NativeExtProbe");
        rb_define_singleton_method(mod, "safe_add", rb_safe_add, 2);
        rb_define_singleton_method(mod, "gc_guarded_concat",
                                   rb_gc_guarded_concat, 2);
        rb_define_singleton_method(mod, "ensure_on_raise",
                                   rb_ensure_on_raise, 0);
        rb_define_singleton_method(mod, "open_resources",
                                   rb_open_resources, 0);
        rb_define_singleton_method(mod, "aliasing_probe",
                                   rb_aliasing_probe, 0);
      }
    C

    C_SOURCE_OPAQUE_EXT = <<~C.freeze
      #include <ruby.h>

      static VALUE opaque_entry(VALUE self) {
        (void)self;
        return LONG2NUM(1);
      }

      void Init_native_opaque_ext(void) {
        VALUE mod = rb_define_module("NativeOpaqueExt");
        rb_define_singleton_method(mod, "opaque_entry", opaque_entry, 0);
      }
    C

    CHILD_PROBE_SCRIPT = <<~'RUBY'.freeze
      require "json"
      result = {
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "ruby_platform" => RUBY_PLATFORM
      }
      begin
        require ARGV.fetch(0)
        result["required"] = true
      rescue StandardError, LoadError => error
        result["required"] = false
        result["require_error"] = "#{error.class}: #{error.message}"
        STDOUT.write(JSON.generate(result))
        exit 1
      end

      result["module_defined"] = Object.const_defined?(:NativeExtProbe)

      begin
        result["safe_add_10_32"] = NativeExtProbe.safe_add(10, 32)
      rescue StandardError => error
        result["safe_add_error"] = "#{error.class}: #{error.message}"
      end

      begin
        value = NativeExtProbe.safe_add("bad", 1)
        result["bad_add_returned"] = value.inspect
        result["bad_add_type_error"] = false
      rescue TypeError => error
        result["bad_add_type_error"] = true
        result["bad_add_error_class"] = error.class.name
        result["bad_add_error_message"] = error.message
      rescue StandardError => error
        result["bad_add_type_error"] = false
        result["bad_add_other_error"] = "#{error.class}: #{error.message}"
      end

      begin
        result["gc_guarded_concat"] =
          NativeExtProbe.gc_guarded_concat("lean", "ruby")
      rescue StandardError => error
        result["gc_guarded_concat_error"] = "#{error.class}: #{error.message}"
      end

      begin
        result["open_resources_before"] = NativeExtProbe.open_resources
      rescue StandardError => error
        result["open_resources_before_error"] =
          "#{error.class}: #{error.message}"
      end

      begin
        NativeExtProbe.ensure_on_raise
        result["ensure_raised"] = false
      rescue RuntimeError => error
        result["ensure_raised"] = true
        result["ensure_error_class"] = error.class.name
        result["ensure_error_message"] = error.message
      rescue StandardError => error
        result["ensure_raised"] = false
        result["ensure_other_error"] = "#{error.class}: #{error.message}"
      end

      begin
        result["open_resources_after"] = NativeExtProbe.open_resources
      rescue StandardError => error
        result["open_resources_after_error"] =
          "#{error.class}: #{error.message}"
      end

      begin
        result["aliasing_probe"] = NativeExtProbe.aliasing_probe
      rescue StandardError => error
        result["aliasing_probe_error"] = "#{error.class}: #{error.message}"
      end

      STDOUT.write(JSON.generate(result))
    RUBY

    module_function

    def analyze(spec, output_dir = nil, repo_root: nil, **options)
      output_dir ||= options[:output_dir]
      dir = output_dir || Dir.mktmpdir("native_ruby_cext_")
      FileUtils.mkdir_p(dir)
      document = parse_spec(spec)
      unless document.is_a?(Hash)
        return unknown_document("spec_must_be_a_json_object", dir)
      end

      scenario = fetch_any(document, "scenario")
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        return unknown_document("unsupported_scenario", dir,
                                scenario: scenario)
      end

      fixture =
        begin
          run_live_scenario(scenario, document, dir)
        rescue LoadError => error
          return blocked_document(
            scenario, dir, "dependency_missing: #{error.message}"
          )
        rescue StandardError => error
          return unknown_document(
            "live_scenario_failed: #{error.class}: #{error.message}",
            dir, scenario: scenario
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
            "reason" =>
              "certificate_generation_failed: #{error.class}: #{error.message}"
          }
        end

      result["certificate"] = certificate
      apply_certificate_status!(result, certificate)
      result
    rescue JSON::ParserError, SystemCallError, KeyError, TypeError,
           ArgumentError => error
      unknown_document("#{error.class}: #{error.message}", output_dir)
    rescue StandardError => error
      unknown_document("internal_failure: #{error.class}: #{error.message}",
                       output_dir)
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
      unknown_document(reason, output_dir, scenario: scenario)
        .merge("status" => "blocked")
    end

    def runtime_info_basic
      {
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "ruby_platform" => RUBY_PLATFORM,
        "cruby_3_4_13" =>
          RUBY_ENGINE == "ruby" && RUBY_VERSION == "3.4.13"
      }
    end

    def runtime_info
      config = RbConfig::CONFIG
      rubyhdrdir = config["rubyhdrdir"].to_s
      rubyarchhdrdir = config["rubyarchhdrdir"].to_s
      libdir = config["libdir"].to_s
      librubyarg = config["LIBRUBYARG_SHARED"].to_s
      dlext = config["DLEXT"].to_s
      runtime_info_basic.merge(
        "rubyhdrdir" => rubyhdrdir,
        "rubyarchhdrdir" => rubyarchhdrdir,
        "libdir" => libdir,
        "LIBRUBYARG_SHARED" => librubyarg,
        "librubyarg_shared" => librubyarg,
        "DLEXT" => dlext,
        "dlext" => dlext,
        "ruby_header_present" =>
          File.file?(File.join(rubyhdrdir, "ruby.h")),
        "arch_header_present" =>
          File.file?(File.join(rubyarchhdrdir, "ruby", "config.h")),
        "gcc_bin_dir_present" => File.directory?(GCC_BIN_DIR),
        "gcc_available" => gcc_available?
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
          unless Integer === value
            raise ArgumentError, "#{name} must be an integer"
          end
          return value
        end
      end
      default
    end

    def run_live_scenario(scenario, document, dir)
      case scenario
      when "native_init_and_type_checked_arith"
        scenario_native_init_and_type_checked_arith(document, dir)
      when "native_rb_gc_guard_across_gc_start"
        scenario_native_rb_gc_guard_across_gc_start(document, dir)
      when "native_rb_ensure_cleanup_on_rb_raise"
        scenario_native_rb_ensure_cleanup_on_rb_raise(document, dir)
      when "aliased_buffer_corruption_witness"
        scenario_aliased_buffer_corruption_witness(document, dir)
      when "opaque_so_without_source_fail_closed"
        scenario_opaque_so_without_source_fail_closed(document, dir)
      else
        raise ArgumentError, "unsupported_scenario"
      end
    end

    # ------------------------------------------------------------------
    # C source stripping, tokenization and bounded API contract checks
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
        if c_identifier?(token) && !C_KEYWORDS.include?(token) &&
           tokens[i + 1] == "("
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
              functions[token] = {
                "params" => tokens[(i + 2)...(j - 1)],
                "body" => body
              }
              i = k
              next
            end
          end
        end
        i += 1
      end
      functions
    end

    def function_body(functions, name)
      functions[name] && functions[name]["body"]
    end

    def c_contract(scenario, source)
      functions = extract_c_functions(source)
      names = functions.keys.sort
      violations = []

      include_ruby = source.match?(/^\s*#\s*include\s*[<"]ruby\.h[>"]/)
      violations << "missing_include_ruby_h" unless include_ruby

      init_name = "Init_#{EXT_NAME}"
      init_fn = functions[init_name]
      violations << "missing_function:#{init_name}" unless init_fn

      init_body = init_fn ? init_fn["body"] : []
      module_registered = init_body.include?("rb_define_module")
      violations << "missing_rb_define_module" unless module_registered
      unless source.include?("\"#{PROBE_MODULE}\"")
        violations << "missing_probe_module_name"
      end

      singleton_count = init_body.count("rb_define_singleton_method")
      if singleton_count < REGISTERED_RUBY_METHODS.length
        violations << "missing_rb_define_singleton_method"
      end

      REGISTERED_RUBY_METHODS.each do |name|
        unless source.include?("\"#{name}\"")
          violations << "missing_registration:#{name}"
        end
      end

      REGISTERED_C_CALLBACKS.each do |callback|
        unless init_body.include?(callback)
          violations << "missing_callback:#{callback}"
        end
      end

      extra = {}
      case scenario
      when "native_init_and_type_checked_arith"
        body = function_body(functions, "rb_safe_add")
        if body.nil?
          violations << "missing_function:rb_safe_add"
        else
          num2long_count = body.count("NUM2LONG")
          long2num_count = body.count("LONG2NUM")
          extra["num2long_count"] = num2long_count
          extra["long2num_count"] = long2num_count
          extra["num2long_present"] = num2long_count >= 2
          extra["long2num_present"] = long2num_count >= 1
          if num2long_count < 2
            violations << "missing_num2long_conversion"
          end
          if long2num_count < 1
            violations << "missing_long2num_conversion"
          end
          unless body.include?("+")
            violations << "missing_safe_add_addition"
          end
        end
      when "native_rb_gc_guard_across_gc_start"
        body = function_body(functions, "rb_gc_guarded_concat")
        if body.nil?
          violations << "missing_function:rb_gc_guarded_concat"
        else
          guard_count = body.count("RB_GC_GUARD")
          gc_start = body.include?("rb_gc_start")
          string_alloc = body.include?("rb_str_dup") ||
                         body.include?("rb_str_new_cstr")
          concat = body.include?("rb_str_concat")
          extra["rb_gc_guard_count"] = guard_count
          extra["rb_gc_guard_present"] = guard_count >= 1
          extra["rb_gc_start_present"] = gc_start
          extra["ruby_string_allocation_present"] = string_alloc
          extra["ruby_string_concat_present"] = concat
          if guard_count < 1
            violations << "missing_rb_gc_guard"
          end
          violations << "missing_rb_gc_start" unless gc_start
          unless string_alloc
            violations << "missing_ruby_string_allocation"
          end
          unless concat
            violations << "missing_ruby_string_concat"
          end
        end
      when "native_rb_ensure_cleanup_on_rb_raise"
        body_fn = function_body(functions, "ensure_body")
        cleanup_fn = function_body(functions, "ensure_cleanup")
        wrapper_fn = function_body(functions, "rb_ensure_on_raise")
        getter_fn = function_body(functions, "rb_open_resources")
        if body_fn.nil?
          violations << "missing_function:ensure_body"
        else
          unless body_fn.include?("rb_raise")
            violations << "missing_rb_raise_in_ensure_body"
          end
          unless body_fn.include?("native_open_resources") &&
                 body_fn.include?("+=")
            violations << "missing_native_resource_increment"
          end
        end
        if cleanup_fn.nil?
          violations << "missing_function:ensure_cleanup"
        else
          unless cleanup_fn.include?("native_open_resources") &&
                 cleanup_fn.include?("-=")
            violations << "missing_native_resource_decrement"
          end
        end
        if wrapper_fn.nil?
          violations << "missing_function:rb_ensure_on_raise"
        else
          ensure_call = wrapper_fn.include?("rb_ensure") &&
                        wrapper_fn.include?("ensure_body") &&
                        wrapper_fn.include?("ensure_cleanup")
          violations << "missing_rb_ensure_call" unless ensure_call
          extra["rb_ensure_present"] = ensure_call
          extra["rb_raise_present"] = body_fn && body_fn.include?("rb_raise")
          extra["cleanup_callback_present"] = !cleanup_fn.nil?
        end
        unless getter_fn && getter_fn.include?("LONG2NUM")
          violations << "missing_open_resources_getter"
        end
      when "aliased_buffer_corruption_witness"
        body = function_body(functions, "rb_aliasing_probe")
        if body.nil?
          violations << "missing_function:rb_aliasing_probe"
        else
          memmove_present = body.include?("memmove")
          loop_count = body.count("for")
          ary_output = body.include?("rb_ary_new_capa") &&
                       body.include?("rb_ary_push")
          extra["memmove_present"] = memmove_present
          extra["forward_loop_count"] = loop_count
          violations << "missing_memmove_safe_copy" unless memmove_present
          violations << "missing_forward_copy_loop" if loop_count < 2
          unless ary_output
            violations << "missing_ruby_array_probe_output"
          end
        end
      end

      {
        "status" => violations.empty? ? "passed" : "violated",
        "function_names" => names,
        "violations" => violations,
        "include_ruby_h" => include_ruby,
        "init_extension_present" => !init_fn.nil?,
        "init_extension_name" => init_name,
        "module_registration_present" => module_registered,
        "singleton_method_registration_count" => singleton_count,
        "probe_module_name" => PROBE_MODULE
      }.merge(extra)
    rescue StandardError => error
      {
        "status" => "violated",
        "function_names" => [],
        "violations" => ["c_contract_error: #{error.class}: #{error.message}"],
        "include_ruby_h" => false
      }
    end

    # ------------------------------------------------------------------
    # Real gcc -O2 -shared build and isolated child CRuby require execution
    # ------------------------------------------------------------------

    def gcc_env
      parts = []
      parts << GCC_BIN_DIR if File.directory?(GCC_BIN_DIR)
      if ENV["PATH"] && !ENV["PATH"].empty?
        parts << ENV["PATH"]
      end
      { "PATH" => parts.join(File::PATH_SEPARATOR) }
    end

    def gcc_available?
      candidates = [
        File.join(GCC_BIN_DIR, "gcc.exe"),
        File.join(GCC_BIN_DIR, "gcc")
      ]
      return true if candidates.any? { |path| File.file?(path) }

      ENV["PATH"].to_s.split(File::PATH_SEPARATOR).any? do |dir|
        File.file?(File.join(dir, "gcc.exe")) ||
          File.file?(File.join(dir, "gcc"))
      end
    end

    def compile_native_ext(dir, source, stem)
      build_dir = File.join(dir, "native_build")
      FileUtils.mkdir_p(build_dir)
      c_path = File.join(build_dir, "#{stem}.c")
      dlext = RbConfig::CONFIG["DLEXT"].to_s
      dlext = "so" if dlext.empty?
      so_path = File.join(build_dir, "#{stem}.#{dlext}")
      File.binwrite(c_path, source)

      config = RbConfig::CONFIG
      rubyhdrdir = config["rubyhdrdir"].to_s
      rubyarchhdrdir = config["rubyarchhdrdir"].to_s
      libdir = config["libdir"].to_s
      librubyarg = config["LIBRUBYARG_SHARED"].to_s
      libruby_args = librubyarg.split
      command = [
        "gcc", "-O2", "-shared",
        "-I#{rubyhdrdir}", "-I#{rubyarchhdrdir}",
        c_path, "-o", so_path,
        "-L#{libdir}", *libruby_args
      ]
      out, err, status = Open3.capture3(gcc_env, *command)
      ok = status.success? && File.file?(so_path)
      gcc_command = [
        "gcc", "-O2", "-shared",
        "-I#{rubyhdrdir}", "-I#{rubyarchhdrdir}",
        File.basename(c_path), "-o", File.basename(so_path),
        "-L#{libdir}", librubyarg
      ].join(" ")
      {
        "ok" => ok,
        "gcc_command" => gcc_command,
        "gcc_exit_code" => status.exitstatus,
        "gcc_stdout" => out.to_s,
        "gcc_stderr" => err.to_s,
        "c_file" => File.basename(c_path),
        "c_path" => c_path,
        "so_file" => File.basename(so_path),
        "so_path" => so_path,
        "so_size" => File.file?(so_path) ? File.size(so_path) : 0,
        "so_sha256" =>
          File.file?(so_path) ? Digest::SHA256.file(so_path).hexdigest : nil,
        "rubyhdrdir" => rubyhdrdir,
        "rubyarchhdrdir" => rubyarchhdrdir,
        "libdir" => libdir,
        "LIBRUBYARG_SHARED" => librubyarg,
        "DLEXT" => dlext
      }
    rescue Errno::ENOENT => error
      {
        "ok" => false,
        "dependency_missing" => "gcc",
        "reason" => "dependency_missing: gcc: #{error.message}",
        "gcc_exit_code" => nil,
        "so_path" => nil,
        "so_file" => nil,
        "so_size" => 0,
        "so_sha256" => nil
      }
    end

    def run_child_probe(so_dir, ext_name = EXT_NAME)
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, "-I", so_dir, "-e", CHILD_PROBE_SCRIPT, ext_name
      )
      stdout = stdout.to_s.dup.force_encoding("UTF-8")
      stderr = stderr.to_s.dup.force_encoding("UTF-8")
      parsed =
        begin
          JSON.parse(stdout)
        rescue JSON::ParserError
          nil
        end
      parsed = {} unless parsed.is_a?(Hash)
      {
        "child_executed" =>
          status.success? && parsed["required"] == true,
        "required" => parsed["required"] == true,
        "child_exit_code" => status.exitstatus,
        "child_stdout" => stdout,
        "child_stderr" => stderr,
        "child_data" => parsed,
        "ruby_engine_in_child" => parsed["ruby_engine"],
        "ruby_version_in_child" => parsed["ruby_version"],
        "ruby_platform_in_child" => parsed["ruby_platform"]
      }
    rescue SystemCallError => error
      {
        "child_executed" => false,
        "required" => false,
        "child_exit_code" => nil,
        "child_stderr" => "",
        "child_data" => {},
        "child_error" => "#{error.class}: #{error.message}"
      }
    end

    def c_source_option(document, default_source)
      override = fetch_any(document, "c_source", "source")
      return default_source unless override.is_a?(String)
      if override.strip.empty?
        raise ArgumentError, "c_source must not be empty"
      end

      override
    end

    def compile_dependency_fixture(contract, compile)
      {
        "initial_status" => "blocked",
        "reason" => compile["reason"],
        "c_contract" => contract,
        "c_contract_status" => contract["status"],
        "compile" => compile,
        "gcc_compiled" => false,
        "compile_ok" => false,
        "child_executed" => false,
        "require_executed" => false,
        "fail_closed" => true,
        "runtime" => runtime_info
      }
    end

    # ------------------------------------------------------------------
    # Five live scenarios
    # ------------------------------------------------------------------

    def scenario_native_init_and_type_checked_arith(document, dir)
      source = c_source_option(document, C_SOURCE_EXT)
      contract = c_contract("native_init_and_type_checked_arith", source)
      compile = compile_native_ext(dir, source, EXT_NAME)
      if compile["dependency_missing"]
        return compile_dependency_fixture(contract, compile)
      end

      probe =
        if compile["ok"]
          run_child_probe(File.dirname(compile["so_path"]))
        else
          {
            "child_executed" => false,
            "required" => false,
            "child_data" => {}
          }
        end
      data = probe["child_data"] || {}
      safe_add_value = data["safe_add_10_32"]
      safe_add_matches = safe_add_value == EXPECTED_SAFE_ADD_RESULT
      type_error_raised = data["bad_add_type_error"] == true
      all_checked =
        contract["status"] == "passed" && compile["ok"] == true &&
        probe["child_executed"] == true && safe_add_matches &&
        type_error_raised

      {
        "initial_status" => all_checked ? "checked_proved" : "unknown",
        "c_contract" => contract,
        "c_contract_status" => contract["status"],
        "compile" => compile,
        "gcc_compiled" => compile["ok"] == true,
        "compile_ok" => compile["ok"] == true,
        "so_file" => compile["so_file"],
        "so_path" => compile["so_path"],
        "so_size" => compile["so_size"],
        "so_sha256" => compile["so_sha256"],
        "extension_name" => EXT_NAME,
        "required_extension" => EXT_NAME,
        "probe" => probe,
        "child" => probe,
        "child_data" => data,
        "child_executed" => probe["child_executed"] == true,
        "require_executed" => probe["required"] == true,
        "safe_add" => safe_add_value,
        "safe_add_result" => safe_add_value,
        "safe_add_expected" => EXPECTED_SAFE_ADD_RESULT,
        "safe_add_matches" => safe_add_matches,
        "safe_add_inputs" =>
          [EXPECTED_SAFE_ADD_A, EXPECTED_SAFE_ADD_B],
        "type_error" => type_error_raised,
        "type_error_raised" => type_error_raised,
        "type_error_class" => data["bad_add_error_class"],
        "type_error_message" => data["bad_add_error_message"],
        "num2long_checked" => type_error_raised,
        "fail_closed" => false,
        "reason" =>
          all_checked ? nil : "native_init_and_type_check_not_satisfied",
        "runtime" => runtime_info
      }
    end

    def scenario_native_rb_gc_guard_across_gc_start(document, dir)
      source = c_source_option(document, C_SOURCE_EXT)
      contract = c_contract("native_rb_gc_guard_across_gc_start", source)
      compile = compile_native_ext(dir, source, EXT_NAME)
      if compile["dependency_missing"]
        return compile_dependency_fixture(contract, compile)
      end

      probe =
        if compile["ok"]
          run_child_probe(File.dirname(compile["so_path"]))
        else
          {
            "child_executed" => false,
            "required" => false,
            "child_data" => {}
          }
        end
      data = probe["child_data"] || {}
      observed = data["gc_guarded_concat"]
      observed_matches = observed == EXPECTED_GC_CONCAT
      all_checked =
        contract["status"] == "passed" && compile["ok"] == true &&
        probe["child_executed"] == true && observed_matches

      {
        "initial_status" => all_checked ? "checked_proved" : "unknown",
        "c_contract" => contract,
        "c_contract_status" => contract["status"],
        "compile" => compile,
        "gcc_compiled" => compile["ok"] == true,
        "compile_ok" => compile["ok"] == true,
        "so_file" => compile["so_file"],
        "so_path" => compile["so_path"],
        "so_size" => compile["so_size"],
        "so_sha256" => compile["so_sha256"],
        "extension_name" => EXT_NAME,
        "required_extension" => EXT_NAME,
        "probe" => probe,
        "child" => probe,
        "child_data" => data,
        "child_executed" => probe["child_executed"] == true,
        "require_executed" => probe["required"] == true,
        "gc_guarded_concat" => observed,
        "gc_guard_result" => observed,
        "observed_gc_string" => observed,
        "expected_gc_string" => EXPECTED_GC_CONCAT,
        "gc_guard_matches" => observed_matches,
        "gc_string_matches" => observed_matches,
        "rb_gc_guard_present" =>
          contract["rb_gc_guard_present"] == true,
        "rb_gc_start_present" =>
          contract["rb_gc_start_present"] == true,
        "fail_closed" => false,
        "reason" =>
          all_checked ? nil : "native_gc_guard_contract_not_satisfied",
        "runtime" => runtime_info
      }
    end

    def scenario_native_rb_ensure_cleanup_on_rb_raise(document, dir)
      source = c_source_option(document, C_SOURCE_EXT)
      contract = c_contract("native_rb_ensure_cleanup_on_rb_raise", source)
      compile = compile_native_ext(dir, source, EXT_NAME)
      if compile["dependency_missing"]
        return compile_dependency_fixture(contract, compile)
      end

      probe =
        if compile["ok"]
          run_child_probe(File.dirname(compile["so_path"]))
        else
          {
            "child_executed" => false,
            "required" => false,
            "child_data" => {}
          }
        end
      data = probe["child_data"] || {}
      error_rescued = data["ensure_raised"] == true &&
                      data["ensure_error_class"] == "RuntimeError"
      before = data["open_resources_before"]
      after = data["open_resources_after"]
      balance_preserved =
        Integer === after && after.zero? &&
        (before.nil? || (Integer === before && before.zero?))
      all_checked =
        contract["status"] == "passed" && compile["ok"] == true &&
        probe["child_executed"] == true && error_rescued &&
        balance_preserved

      {
        "initial_status" => all_checked ? "checked_proved" : "unknown",
        "c_contract" => contract,
        "c_contract_status" => contract["status"],
        "compile" => compile,
        "gcc_compiled" => compile["ok"] == true,
        "compile_ok" => compile["ok"] == true,
        "so_file" => compile["so_file"],
        "so_path" => compile["so_path"],
        "so_size" => compile["so_size"],
        "so_sha256" => compile["so_sha256"],
        "extension_name" => EXT_NAME,
        "required_extension" => EXT_NAME,
        "probe" => probe,
        "child" => probe,
        "child_data" => data,
        "child_executed" => probe["child_executed"] == true,
        "require_executed" => probe["required"] == true,
        "runtime_error_rescued" => error_rescued,
        "ensure_raised" => data["ensure_raised"],
        "runtime_error_class" => data["ensure_error_class"],
        "runtime_error_message" => data["ensure_error_message"],
        "open_resources_before" => before,
        "open_resources_after" => after,
        "native_open_resources_after_raise" => after,
        "resource_balance_preserved" => balance_preserved,
        "rb_ensure_present" => contract["rb_ensure_present"] == true,
        "rb_raise_present" => contract["rb_raise_present"] == true,
        "cleanup_callback_present" =>
          contract["cleanup_callback_present"] == true,
        "fail_closed" => false,
        "reason" =>
          all_checked ? nil : "native_rb_ensure_contract_not_satisfied",
        "runtime" => runtime_info
      }
    end

    def scenario_aliased_buffer_corruption_witness(document, dir)
      source = c_source_option(document, C_SOURCE_EXT)
      contract = c_contract("aliased_buffer_corruption_witness", source)
      compile = compile_native_ext(dir, source, EXT_NAME)
      if compile["dependency_missing"]
        return compile_dependency_fixture(contract, compile)
      end

      probe =
        if compile["ok"]
          run_child_probe(File.dirname(compile["so_path"]))
        else
          {
            "child_executed" => false,
            "required" => false,
            "child_data" => {}
          }
        end
      data = probe["child_data"] || {}
      values = data["aliasing_probe"]
      values = [] unless values.is_a?(Array)
      overlap_output = values[0, 4] || []
      disjoint_output = values[4, 4] || []
      memmove_output = values[8, 4] || []
      overlap_corrupted =
        overlap_output == CORRUPTED_OVERLAP_OUTPUT &&
        overlap_output != EXPECTED_COPY_OUTPUT
      disjoint_matches = disjoint_output == EXPECTED_COPY_OUTPUT
      memmove_matches = memmove_output == EXPECTED_COPY_OUTPUT
      all_refuted =
        contract["status"] == "passed" && compile["ok"] == true &&
        probe["child_executed"] == true && overlap_corrupted &&
        disjoint_matches && memmove_matches

      {
        "initial_status" => all_refuted ? "refuted" : "unknown",
        "c_contract" => contract,
        "c_contract_status" => contract["status"],
        "compile" => compile,
        "gcc_compiled" => compile["ok"] == true,
        "compile_ok" => compile["ok"] == true,
        "so_file" => compile["so_file"],
        "so_path" => compile["so_path"],
        "so_size" => compile["so_size"],
        "so_sha256" => compile["so_sha256"],
        "extension_name" => EXT_NAME,
        "required_extension" => EXT_NAME,
        "probe" => probe,
        "child" => probe,
        "child_data" => data,
        "child_executed" => probe["child_executed"] == true,
        "require_executed" => probe["required"] == true,
        "aliasing_probe" => values,
        "overlap_copy_output" => overlap_output,
        "disjoint_copy_output" => disjoint_output,
        "memmove_copy_output" => memmove_output,
        "expected_copy_output" => EXPECTED_COPY_OUTPUT,
        "corrupted_overlap_output" => CORRUPTED_OVERLAP_OUTPUT,
        "overlap_corrupted" => overlap_corrupted,
        "disjoint_copy_matches" => disjoint_matches,
        "memmove_matches" => memmove_matches,
        "fail_closed" => false,
        "reason" =>
          all_refuted ? "aliased_overlap_copy_corrupted_output" :
            "aliasing_probe_conditions_not_met",
        "runtime" => runtime_info
      }
    end

    def scenario_opaque_so_without_source_fail_closed(document, dir)
      has_c_source = fetch_any(document, "has_c_source", "hasCSource") == true
      binary_path =
        fetch_any(document, "binary_path", "so_path", "binary")
      binary_path =
        nil unless binary_path.is_a?(String) && !binary_path.empty?

      binary_info =
        if binary_path && File.file?(binary_path)
          {
            "binary_file" => File.basename(binary_path),
            "binary_path" => File.expand_path(binary_path),
            "binary_size" => File.size(binary_path),
            "binary_sha256" => Digest::SHA256.file(binary_path).hexdigest,
            "binary_source" => "provided"
          }
        else
          compile = compile_native_ext(
            dir, C_SOURCE_OPAQUE_EXT, "native_opaque_ext"
          )
          if compile["ok"]
            {
              "binary_file" => compile["so_file"],
              "binary_path" => compile["so_path"],
              "binary_size" => compile["so_size"],
              "binary_sha256" => compile["so_sha256"],
              "binary_source" => "compiled_opaque",
              "gcc_command" => compile["gcc_command"],
              "gcc_exit_code" => compile["gcc_exit_code"]
            }
          else
            {
              "binary_file" => nil,
              "binary_path" => nil,
              "binary_size" => 0,
              "binary_sha256" => nil,
              "binary_source" => "unavailable",
              "reason" =>
                compile["reason"] || "opaque_so_compile_failed"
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
        "binary_file" => binary_info["binary_file"],
        "binary_path" => binary_info["binary_path"],
        "binary_size" => binary_info["binary_size"],
        "binary_sha256" => binary_info["binary_sha256"],
        "binary_source" => binary_info["binary_source"],
        "so_file" => binary_info["binary_file"],
        "so_path" => binary_info["binary_path"],
        "so_size" => binary_info["binary_size"],
        "so_sha256" => binary_info["binary_sha256"],
        "c_contract" => {
          "status" => "not_analyzed",
          "reason" => "opaque_binary_without_c_source",
          "violations" => []
        },
        "c_contract_status" => "not_analyzed",
        "gcc_compiled" => binary_info["binary_source"] == "compiled_opaque",
        "compile_ok" => binary_info["binary_source"] == "compiled_opaque",
        "child_executed" => false,
        "require_executed" => false,
        "reason" => "opaque_binary_so_without_source",
        "runtime" => runtime_info
      }
    end

    # ------------------------------------------------------------------
    # Result shaping and Lean certificate verification
    # ------------------------------------------------------------------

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

      if result["scenario"] == "opaque_so_without_source_fail_closed"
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
    end

    def generate_certificate(scenario, result, dir)
      source = certificate_source(scenario, result)
      filename = "native_ruby_cext.lean"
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
        "reason" =>
          "certificate_verification_failed: #{error.class}: #{error.message}"
      }
    end

    def verify_certificate_file(dir, filename = "native_ruby_cext.lean",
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
      verify_certificate(
        dir, filename, source, expected_theorems: expected_theorems
      )
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" =>
          "certificate_read_failed: #{error.class}: #{error.message}"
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

      Digest::SHA256.hexdigest(
        File.read(path, encoding: "UTF-8")
      ) == expected
    end

    def prohibited_certificate_source?(source)
      source.match?(FORBIDDEN_CERTIFICATE_TOKENS) ||
        source.match?(/^\s*axiom\b/)
    end

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/NativeRubyCExt.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def certificate_source(scenario, result)
      body =
        case scenario
        when "native_init_and_type_checked_arith"
          lean_cert_init_and_arith(result)
        when "native_rb_gc_guard_across_gc_start"
          lean_cert_gc_guard(result)
        when "native_rb_ensure_cleanup_on_rb_raise"
          lean_cert_ensure(result)
        when "aliased_buffer_corruption_witness"
          lean_cert_aliasing(result)
        when "opaque_so_without_source_fail_closed"
          lean_cert_opaque(result)
        else
          raise ArgumentError, "unsupported scenario"
        end
      "#{base_lean.rstrip}\n\nopen NativeRubyCExt\n\n#{body.rstrip}\n"
    end

    def lean_cert_init_and_arith(_result)
      <<~LEAN
        theorem concreteNativeInitAndTypeCheckedArith :
            dispatch (initExt emptyVM) probeModuleName "safe_add" 2 =
              some ({ modName := probeModuleName,
                      methodName := "safe_add", arity := 2 }, true) /\\
            dispatch (initExt emptyVM) probeModuleName "safe_add" 1 =
              some ({ modName := probeModuleName,
                      methodName := "safe_add", arity := 2 }, false) /\\
            rbNum2Long (RubyVal.fixnum 10) = Except.ok 10 /\\
            rbNum2Long (RubyVal.fixnum 32) = Except.ok 32 /\\
            rbNum2Long (RubyVal.str "bad") =
              Except.error (CErr.typeError num2longTypeErrorMessage) := by
          have h := init_registers_method_with_exact_arity
          have hnum := num2long_rejects_non_integer_with_type_error
          exact And.intro h.2.1 (And.intro h.2.2.1
            (And.intro rfl (And.intro rfl hnum.1)))
      LEAN
    end

    def lean_cert_gc_guard(_result)
      <<~LEAN
        theorem concreteNativeRbGcGuardAcrossGcStart :
            gcGuardedRead sampleGcHeap 7 =
              some (RubyVal.str "lean:ruby") /\\
            (forall (h : GcHeap) (id : Nat),
              gcGuardedRead h id = lookupObject h id) := by
          exact rb_gc_guard_survives_forced_gc_start
      LEAN
    end

    def lean_cert_ensure(_result)
      <<~LEAN
        theorem concreteNativeRbEnsureCleanupOnRbRaise :
            (let out := rbEnsure raiseExtBody releaseNativeResources
                          { openResources := 0 }
             leakedNativeResources out.1 = 0 /\\
             out.2 = NativeExit.rbRaise 1) /\\
            (let out := rbEnsure normalExtBody releaseNativeResources
                          { openResources := 0 }
             leakedNativeResources out.1 = 0 /\\
             out.2 = NativeExit.normalReturn 0) := by
          have h := rb_ensure_releases_native_resource_on_rb_raise
          have hgen := h.2 { openResources := 0 }
          exact And.intro hgen.1 hgen.2
      LEAN
    end

    def lean_cert_aliasing(_result)
      <<~LEAN
        theorem concreteAliasedBufferCorruptionWitness :
            noAlias srcRegion dstOverlapRegion = false /\\
            noAlias srcRegion dstDisjointRegion = true /\\
            (let corrupted := copyForward 0 2 4 initialBuffer
             let disjoint := copyForward 0 4 4 initialBuffer
             sliceOf corrupted.cells 2 4 = [10, 20, 10, 20] /\\
             Not (sliceOf corrupted.cells 2 4 = [10, 20, 30, 40]) /\\
             sliceOf disjoint.cells 4 4 = [10, 20, 30, 40]) := by
          exact aliased_buffer_overwrite_counterexample
      LEAN
    end

    def lean_cert_opaque(_result)
      <<~LEAN
        theorem concreteOpaqueSoWithoutSourceFailClosed :
            verifyNativeExtension { hasCSource := false } =
              NativeExtVerdict.unknown /\\
            (NativeExtVerdict.unknown != NativeExtVerdict.proved) /\\
            (NativeExtVerdict.unknown != NativeExtVerdict.safe) := by
          have h := opaque_so_binary_without_source_fails_closed
          exact And.intro h.1 (And.intro h.2.1 h.2.2.1)
      LEAN
    end
  end
end
