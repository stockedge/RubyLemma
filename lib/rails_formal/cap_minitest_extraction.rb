# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "prism"
require "rbconfig"
require "timeout"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W174 (C3): Prism-based Minitest extraction with a live CRuby Minitest
  # assertion hook and Lean certificate verification via GenAudit.verify.
  module CapMinitestExtraction
    WORK_ID = "W174"
    CAPABILITY = "C3_minitest_extraction"
    SCHEMA_VERSION = 1
    DEFAULT_TIMEOUT_SECONDS = 60.0
    REPORT_FILENAME = "cap_minitest_extraction.json"
    CERTIFICATE_FILENAME = "cap_minitest_extraction.lean"

    THEOREM_NAMES = %w[
      setup_teardown_isolation_sound
      assert_refute_duality_sound
      minitest_subclass_inherits_setup
      minitest_trace_1to1_rebind_sound
      assert_raises_in_delta_includes_sound
      dynamic_minitest_assertion_fails_closed
    ].freeze

    UNKNOWNS = {
      "arbitrary_minitest_metaprogramming" => "unknown",
      "custom_assertion_macros" => "unknown",
      "extraction_faithfulness_all_ruby" => "unknown"
    }.freeze

    BASE_SUPERCLASSES = %w[
      Minitest::Test
      MiniTest::Test
      Minitest::Unit::TestCase
      MiniTest::Unit::TestCase
    ].freeze

    SUPPORTED_ASSERTIONS = {
      assert_equal: { "kind" => "assertEqual", "polarity" => "assert" },
      refute_equal: { "kind" => "refuteEqual", "polarity" => "refute" },
      assert_nil: { "kind" => "assertNil", "polarity" => "assert" },
      refute_nil: { "kind" => "refuteNil", "polarity" => "refute" },
      assert_includes: { "kind" => "assertIncludes", "polarity" => "assert" },
      refute_includes: { "kind" => "refuteIncludes", "polarity" => "refute" },
      assert_in_delta: { "kind" => "assertInDelta", "polarity" => "assert" },
      assert_raises: { "kind" => "assertRaises", "polarity" => "assert" },
      assert_match: { "kind" => "assertMatch", "polarity" => "assert" }
    }.freeze

    KIND_BY_METHOD = SUPPORTED_ASSERTIONS.transform_values { |v| v["kind"] }.freeze

    DYNAMIC_CALLS = {
      send: "dynamic_assertion_send",
      public_send: "dynamic_assertion_send",
      __send__: "dynamic_assertion_send",
      define_method: "dynamic_assertion_define_method",
      define_singleton_method: "dynamic_assertion_define_method",
      instance_eval: "dynamic_eval",
      class_eval: "dynamic_eval",
      module_eval: "dynamic_eval",
      instance_exec: "dynamic_eval",
      class_exec: "dynamic_eval",
      module_exec: "dynamic_eval",
      eval: "dynamic_eval",
      method_missing: "dynamic_metaprogramming",
      alias_method: "dynamic_alias"
    }.freeze

    LIVE_RUNNER = <<~'RUBY'
      require "json"
      require "minitest/autorun"

      module CapMinitestLiveHook
        EVENTS = []
        LIFECYCLE = []
        MUTEX = Mutex.new
        ASSERTIONS = %i[
          assert_equal refute_equal assert_nil refute_nil assert_includes
          refute_includes assert_in_delta assert_raises assert_match
        ].freeze

        def self.serialize(value)
          case value
          when Integer, String, TrueClass, FalseClass, Float then value
          when Symbol then value.to_s
          when Array then value.map { |item| serialize(item) }
          when Hash
            value.each_with_object({}) { |(key, item), out| out[key.to_s] = serialize(item) }
          else
            value.class.name.to_s
          end
        end

        INTERNAL_IVARS = %w[@NAME @assertions @failures].freeze

        def self.snapshot(object)
          out = {}
          object.instance_variables.sort.each do |ivar|
            name = ivar.to_s
            next if INTERNAL_IVARS.include?(name)
            value = object.instance_variable_get(ivar)
            next if value.nil?
            out[name] = serialize(value)
          end
          out
        end

        def self.record_event(object, method_name, passed, thrown_class)
          info = {
            "kind" => method_name.to_s,
            "className" => object.class.name.to_s,
            "testName" => (object.respond_to?(:name) ? object.name.to_s : nil),
            "passed" => passed
          }
          info["thrownClass"] = thrown_class if method_name == :assert_raises && thrown_class
          MUTEX.synchronize { EVENTS << info }
        end

        def self.record_lifecycle(kind, object)
          info = {
            "kind" => kind,
            "className" => object.class.name.to_s,
            "testName" => (object.respond_to?(:name) ? object.name.to_s : nil),
            "ivars" => snapshot(object)
          }
          MUTEX.synchronize { LIFECYCLE << info }
        end

        ASSERTIONS.each do |method_name|
          define_method(method_name) do |*args, **kwargs, &block|
            begin
              result = if kwargs.empty?
                         block ? super(*args, &block) : super(*args)
                       else
                         block ? super(*args, **kwargs, &block) : super(*args, **kwargs)
                       end
              thrown = method_name == :assert_raises ? result.class.name.to_s : nil
              CapMinitestLiveHook.record_event(self, method_name, true, thrown)
              result
            rescue Minitest::Assertion
              CapMinitestLiveHook.record_event(self, method_name, false, nil)
              raise
            end
          end
        end

        def before_setup
          super
          CapMinitestLiveHook.record_lifecycle("before_setup", self)
        end

        def after_setup
          super
          CapMinitestLiveHook.record_lifecycle("after_setup", self)
        end

        def after_teardown
          super
          CapMinitestLiveHook.record_lifecycle("after_teardown", self)
        end
      end

      Minitest::Test.prepend(CapMinitestLiveHook)

      target = ENV.fetch("CAP_MINITEST_TARGET")
      trace_path = ENV.fetch("CAP_MINITEST_TRACE")
      load target

      Minitest.after_run do
        payload = {
          "ruby_version" => RUBY_VERSION,
          "ruby_platform" => RUBY_PLATFORM,
          "minitest_version" => Minitest::VERSION,
          "events" => CapMinitestLiveHook::EVENTS,
          "lifecycle" => CapMinitestLiveHook::LIFECYCLE
        }
        File.write(trace_path, JSON.generate(payload))
      end
    RUBY

    module_function

    def theorem_names
      THEOREM_NAMES.dup
    end

    def unknowns
      UNKNOWNS.dup
    end

    def extract(source, path = "(minitest)")
      Extractor.new(source, path).run
    end

    def analyze(test_file, output_dir, timeout_seconds: DEFAULT_TIMEOUT_SECONDS)
      FileUtils.mkdir_p(output_dir)
      source = File.binread(test_file).force_encoding(Encoding::UTF_8)
      unless source.valid_encoding?
        return write_report(output_dir, unknown_report(test_file, {}, "invalid_source_encoding"))
      end

      extraction = extract(source, test_file)
      report = base_report(test_file, source, extraction)
      if extraction["status"] != "extracted"
        report["reason"] = extraction["reason"] || "extraction_unknown"
        return write_report(output_dir, report)
      end

      runtime = run_live(test_file, timeout_seconds: timeout_seconds)
      report["runtime"] = runtime
      unless runtime["status"] == "executed" && runtime["success"]
        report["reason"] = runtime["reason"] || "minitest_runtime_failed"
        report["binding"]["event_count"] = runtime["events"].size
        return write_report(output_dir, report)
      end

      events = canonicalize_events(runtime["events"])
      runtime["canonical_events"] = events
      binding = verify_binding(extraction["specs"], events)
      report["binding"] = binding
      unless binding["status"] == "verified"
        report["reason"] = binding["reason"] || "trace_binding_mismatch"
        return write_report(output_dir, report)
      end

      lifecycle = verify_lifecycle(extraction, runtime["lifecycle"])
      runtime["lifecycle_verification"] = lifecycle
      unless lifecycle["status"] == "verified"
        report["reason"] = lifecycle["reason"] || "lifecycle_mismatch"
        return write_report(output_dir, report)
      end

      lean_text = certificate_lean(extraction, binding["bindings"], events)
      verification = GenAudit.verify(output_dir, CERTIFICATE_FILENAME, lean_text)
      report["certificate"] = {
        "file" => CERTIFICATE_FILENAME,
        "sha256" => verification["sha256"],
        "status" => verification["status"],
        "theorems" => THEOREM_NAMES.dup
      }
      if verification["diagnostic"]
        report["certificate"]["diagnostic"] = verification["diagnostic"]
      end
      unless verification["status"] == "proved"
        report["reason"] = "lean_certificate_#{verification['status']}"
        return write_report(output_dir, report)
      end
      unless certificate_source_clean?(lean_text)
        report["certificate"]["status"] = "unknown"
        report["reason"] = "certificate_forbidden_token"
        return write_report(output_dir, report)
      end

      report["status"] = "proved"
      report["reason"] = nil
      write_report(output_dir, report)
    rescue LoadError => e
      write_report(output_dir, unknown_report(test_file, {}, "blocked_dependency:#{e.message}")) if output_dir
    rescue StandardError => e
      write_report(output_dir, unknown_report(test_file, {}, "error:#{e.class}: #{e.message}")) if output_dir
    end

    def verify_certificate(report, output_dir)
      return false unless report.is_a?(Hash)
      cert = report["certificate"]
      return false unless cert.is_a?(Hash)
      return false unless cert["status"] == "proved"
      file = cert["file"]
      digest = cert["sha256"]
      return false unless file.is_a?(String) && digest.is_a?(String)
      return false unless file == CERTIFICATE_FILENAME
      path = File.join(output_dir.to_s, file)
      return false unless File.file?(path)
      actual = Digest::SHA256.hexdigest(File.binread(path))
      return false unless actual == digest
      certificate_source_clean?(File.binread(path))
    rescue SystemCallError, IOError
      false
    end

    def certificate_source_clean?(text)
      !text.match?(/\b(?:sorry|admit|axiom|native_decide)\b/)
    end

    def base_report(test_file, source, extraction)
      report = {
        "work_id" => WORK_ID,
        "capability" => CAPABILITY,
        "schema_version" => SCHEMA_VERSION,
        "framework" => "minitest",
        "test_file" => File.expand_path(test_file.to_s),
        "source_sha256" => Digest::SHA256.hexdigest(source.b),
        "status" => "unknown",
        "reason" => nil,
        "extraction" => extraction,
        "runtime" => {
          "status" => "not_executed",
          "events" => [],
          "event_count" => 0,
          "lifecycle" => []
        },
        "binding" => {
          "status" => "unknown",
          "one_to_one" => false,
          "spec_count" => extraction.fetch("specs", []).size,
          "event_count" => 0,
          "bindings" => []
        },
        "certificate" => { "status" => "unknown" },
        "theorems" => THEOREM_NAMES.dup,
        "unknowns" => UNKNOWNS.dup
      }
      report.merge(UNKNOWNS)
    end

    def unknown_report(test_file, extra, reason)
      {
        "work_id" => WORK_ID,
        "capability" => CAPABILITY,
        "schema_version" => SCHEMA_VERSION,
        "framework" => "minitest",
        "test_file" => File.expand_path(test_file.to_s),
        "source_sha256" => nil,
        "status" => reason.to_s.start_with?("blocked_") ? "blocked" : "unknown",
        "reason" => reason,
        "extraction" => { "status" => "unknown", "reason" => reason, "classes" => [], "specs" => [] },
        "runtime" => { "status" => "not_executed", "events" => [], "event_count" => 0, "lifecycle" => [] },
        "binding" => { "status" => "unknown", "one_to_one" => false, "spec_count" => 0, "event_count" => 0, "bindings" => [] },
        "certificate" => { "status" => "unknown" },
        "theorems" => THEOREM_NAMES.dup,
        "unknowns" => UNKNOWNS.dup
      }.merge(extra).merge(UNKNOWNS)
    end

    def write_report(output_dir, report)
      FileUtils.mkdir_p(output_dir)
      File.binwrite(File.join(output_dir, REPORT_FILENAME), JSON.pretty_generate(report))
      report
    end

    def capture_subprocess(env, command, chdir:, timeout_seconds:)
      Open3.popen3(env, *command, chdir: chdir) do |stdin, stdout, stderr, wait_thread|
        stdin.close
        stdout_thread = Thread.new { stdout.read rescue "" }
        stderr_thread = Thread.new { stderr.read rescue "" }
        timed_out = false
        begin
          Timeout.timeout(timeout_seconds) { wait_thread.join }
        rescue Timeout::Error
          timed_out = true
          pid = wait_thread.pid
          if Gem.win_platform?
            system("taskkill", "/PID", pid.to_s, "/T", "/F", out: File::NULL, err: File::NULL)
          else
            begin
              Process.kill("KILL", pid)
            rescue Errno::ESRCH
              nil
            end
          end
          [stdout, stderr].each { |stream| stream.close unless stream.closed? }
        end
        [stdout_thread.value, stderr_thread.value, wait_thread.value, timed_out]
      end
    end

    def run_live(test_file, timeout_seconds: DEFAULT_TIMEOUT_SECONDS)
      absolute = File.expand_path(test_file)
      Dir.mktmpdir("cap_minitest_w174") do |tmp|
        runner = File.join(tmp, "live_minitest_runner.rb")
        trace_path = File.join(tmp, "trace.json")
        File.binwrite(runner, LIVE_RUNNER)
        env = {
          "RUBYOPT" => nil,
          "RUBYLIB" => nil,
          "BUNDLE_GEMFILE" => nil,
          "CAP_MINITEST_TARGET" => absolute,
          "CAP_MINITEST_TRACE" => trace_path
        }
        stdout, stderr, status, timed_out = capture_subprocess(
          env,
          [RbConfig.ruby, runner],
          chdir: File.dirname(absolute),
          timeout_seconds: timeout_seconds
        )
        base = {
          "status" => "unknown",
          "reason" => nil,
          "exit_code" => status&.exitstatus,
          "success" => status&.success? && !timed_out,
          "timed_out" => timed_out,
          "stdout" => stdout.to_s[0, 4000],
          "stderr" => stderr.to_s[0, 4000],
          "events" => [],
          "event_count" => 0,
          "lifecycle" => []
        }
        if timed_out
          return base.merge("reason" => "minitest_runtime_timeout")
        end
        unless File.file?(trace_path)
          return base.merge("reason" => "minitest_trace_missing")
        end
        trace = JSON.parse(File.binread(trace_path))
        unless trace.is_a?(Hash) && trace["events"].is_a?(Array) && trace["lifecycle"].is_a?(Array)
          return base.merge("reason" => "minitest_trace_invalid")
        end
        events = trace["events"]
        lifecycle = trace["lifecycle"]
        {
          "status" => "executed",
          "reason" => status&.success? && !timed_out ? nil : "minitest_process_failed",
          "exit_code" => status&.exitstatus,
          "success" => status&.success? && !timed_out,
          "timed_out" => false,
          "ruby_version" => trace["ruby_version"],
          "ruby_platform" => trace["ruby_platform"],
          "minitest_version" => trace["minitest_version"],
          "events" => events,
          "event_count" => events.size,
          "lifecycle" => lifecycle,
          "stdout" => stdout.to_s[0, 4000],
          "stderr" => stderr.to_s[0, 4000]
        }
      end
    rescue JSON::ParserError => e
      { "status" => "unknown", "reason" => "minitest_trace_json_error:#{e.message}", "success" => false,
        "events" => [], "event_count" => 0, "lifecycle" => [] }
    rescue SystemCallError => e
      { "status" => "unknown", "reason" => "minitest_runtime_unavailable:#{e.message}", "success" => false,
        "events" => [], "event_count" => 0, "lifecycle" => [] }
    end

    def canonicalize_events(raw_events)
      seen_ids = {}
      normalized = raw_events.each_with_index.map do |event, index|
        method_name = event["kind"].to_s
        kind = KIND_BY_METHOD[method_name.to_sym]
        return nil unless kind
        entry = {
          "id" => index,
          "className" => event["className"].to_s,
          "testName" => event["testName"].to_s,
          "kind" => kind,
          "method" => method_name,
          "passed" => event["passed"] == true
        }
        entry["thrownClass"] = event["thrownClass"].to_s if event["thrownClass"]
        entry
      end
      return [] if normalized.any?(&:nil?)
      normalized.group_by { |event| [event["className"], event["testName"]] }
                .sort_by { |key, _| key }
                .flat_map { |_, group| group }
    end

    def verify_binding(specs, events)
      result = {
        "status" => "unknown",
        "one_to_one" => false,
        "spec_count" => specs.size,
        "event_count" => events.size,
        "bindings" => [],
        "reason" => nil
      }
      unless specs.size == events.size
        result["reason"] = "trace_count_mismatch:specs=#{specs.size}:events=#{events.size}"
        return result
      end
      bindings = []
      specs.each_with_index do |spec, index|
        event = events[index]
        unless event
          result["reason"] = "trace_missing_event_at_#{index}"
          return result
        end
        unless event["passed"]
          result["reason"] = "executed_assertion_failed_at_#{index}"
          return result
        end
        unless spec["className"] == event["className"] &&
               spec["testName"] == event["testName"] &&
               spec["kind"] == event["kind"]
          result["reason"] = "trace_binding_mismatch_at_#{index}:#{spec['className']}##{spec['testName']}:#{spec['kind']}!=#{event['className']}##{event['testName']}:#{event['kind']}"
          return result
        end
        bindings << {
          "specId" => spec["id"],
          "eventId" => event["id"],
          "className" => spec["className"],
          "testName" => spec["testName"],
          "kind" => spec["kind"]
        }
      end
      unless bindings.map { |b| b["specId"] }.uniq.size == bindings.size &&
             bindings.map { |b| b["eventId"] }.uniq.size == bindings.size
        result["reason"] = "trace_binding_not_unique"
        return result
      end
      result["status"] = "verified"
      result["one_to_one"] = true
      result["bindings"] = bindings
      result
    end

    def expected_setup_snapshot(extraction, class_name)
      info = extraction["classes"].find { |entry| entry["name"] == class_name }
      return {} unless info
      snapshot = {}
      Array(info.dig("setup", "effective_ops")).each do |op|
        next if op["value"].nil?
        snapshot[op["ivar"].to_s] = op["value"]
      end
      snapshot
    end

    def expected_teardown_snapshot(extraction, class_name)
      info = extraction["classes"].find { |entry| entry["name"] == class_name }
      return {} unless info
      snapshot = expected_setup_snapshot(extraction, class_name)
      Array(info.dig("teardown", "effective_cleared")).each do |key|
        snapshot.delete(key.to_s)
      end
      snapshot
    end

    def verify_lifecycle(extraction, lifecycle_entries)
      expected_tests = Array(extraction["expected_tests"]).map do |row|
        [row["className"], row["testName"]]
      end
      lifecycle_map = {}
      lifecycle_entries.each do |entry|
        key = [entry["className"].to_s, entry["testName"].to_s]
        lifecycle_map[key] ||= {}
        lifecycle_map[key][entry["kind"].to_s] = entry["ivars"]
      end
      result = {
        "status" => "unknown",
        "reason" => nil,
        "fresh_instance_isolated" => true,
        "setup_state_deterministic" => true,
        "teardown_cleanup_matches" => true,
        "checked_tests" => expected_tests.size
      }
      if lifecycle_map.keys.sort != expected_tests.uniq.sort
        result["reason"] = "lifecycle_test_set_mismatch"
        return result
      end
      expected_tests.uniq.each do |class_name, test_name|
        entry = lifecycle_map[[class_name, test_name]]
        unless entry["before_setup"] && entry["after_setup"] && entry["after_teardown"]
          result["reason"] = "lifecycle_missing_hooks:#{class_name}##{test_name}"
          return result
        end
        unless entry["before_setup"] == {}
          result["fresh_instance_isolated"] = false
          result["reason"] = "fresh_instance_not_empty:#{class_name}##{test_name}"
          return result
        end
        expected_setup = expected_setup_snapshot(extraction, class_name)
        unless entry["after_setup"] == expected_setup
          result["setup_state_deterministic"] = false
          result["reason"] = "setup_state_mismatch:#{class_name}##{test_name}"
          return result
        end
        expected_after = expected_teardown_snapshot(extraction, class_name)
        unless entry["after_teardown"] == expected_after
          result["teardown_cleanup_matches"] = false
          result["reason"] = "teardown_state_mismatch:#{class_name}##{test_name}"
          return result
        end
      end
      result["status"] = "verified"
      result
    end

    def lean_string(value)
      JSON.generate(value.to_s, ascii_only: true)
    rescue ArgumentError
      JSON.generate(value.to_s)
    end

    def certificate_lean(extraction, bindings, events)
      base = File.read(
        File.expand_path("../../Rails/CapMinitestExtraction.lean", __dir__),
        encoding: "UTF-8"
      )
      specs = extraction.fetch("specs")
      lines = []
      lines << base.chomp
      lines << ""
      lines << "namespace CapMinitestExtraction"
      lines << ""
      lines << "def observedSpecs : List ExtractedSpec := ["
      lines << specs.map do |spec|
        "  { id := #{spec.fetch('id')}, className := #{lean_string(spec.fetch('className'))}, " \
          "testName := #{lean_string(spec.fetch('testName'))}, " \
          "kind := .#{spec.fetch('kind')}, line := #{spec.fetch('line')} }"
      end.join(",\n")
      lines << "]"
      lines << ""
      lines << "def observedEvents : List TraceEvent := ["
      lines << events.map do |event|
        "  { id := #{event.fetch('id')}, className := #{lean_string(event.fetch('className'))}, " \
          "testName := #{lean_string(event.fetch('testName'))}, " \
          "kind := .#{event.fetch('kind')}, passed := #{event.fetch('passed') ? 'true' : 'false'} }"
      end.join(",\n")
      lines << "]"
      lines << ""
      lines << "def observedBindings : List TraceBinding := ["
      lines << bindings.map do |binding|
        "  { specId := #{binding.fetch('specId')}, eventId := #{binding.fetch('eventId')}, " \
          "className := #{lean_string(binding.fetch('className'))}, " \
          "testName := #{lean_string(binding.fetch('testName'))}, " \
          "kind := .#{binding.fetch('kind')} }"
      end.join(",\n")
      lines << "]"
      lines << ""
      lines << "theorem certificateBinding :"
      lines << "    strictBind observedSpecs observedEvents = some observedBindings := by"
      lines << "  decide +kernel"
      lines << ""
      lines << "theorem certificateAllEventsPassed :"
      lines << "    List.all observedEvents (fun event => event.passed) = true := by"
      lines << "  decide +kernel"
      lines << ""
      lines << "theorem certificateBindingCount :"
      lines << "    observedBindings.length = #{bindings.length} := by"
      lines << "  decide +kernel"
      lines << ""
      lines << "theorem certificateTraceOneToOne :"
      lines << "    observedBindings.length = observedSpecs.length /\\"
      lines << "    observedBindings.length = observedEvents.length /\\"
      lines << "    List.map TraceBinding.specId observedBindings = List.map ExtractedSpec.id observedSpecs /\\"
      lines << "    List.map TraceBinding.eventId observedBindings = List.map TraceEvent.id observedEvents /\\"
      lines << "    nodupNat (List.map TraceBinding.specId observedBindings) = true /\\"
      lines << "    nodupNat (List.map TraceBinding.eventId observedBindings) = true := by"
      lines << "  have hSpecIds : nodupNat (List.map ExtractedSpec.id observedSpecs) = true := by"
      lines << "    decide +kernel"
      lines << "  have hEventIds : nodupNat (List.map TraceEvent.id observedEvents) = true := by"
      lines << "    decide +kernel"
      lines << "  exact minitest_trace_1to1_rebind_sound observedSpecs observedEvents"
      lines << "    observedBindings hSpecIds hEventIds certificateBinding"
      lines << ""
      lines << "end CapMinitestExtraction"
      lines << ""
      lines.join("\n")
    end

    class Extractor
      def initialize(source, path)
        @source = source
        @path = path
        @classes = {}
        @findings = []
      end

      def run
        parsed = Prism.parse(@source)
        return unknown("syntax_error") unless parsed.success?
        root = parsed.value
        scan_dynamic(root)
        return unknown(@findings.first) unless @findings.empty?

        collect_decls(root, [])
        @classes.each_key { |name| resolve_kind(name, []) }
        bad = @classes.values.find { |info| info[:kind] == :bad }
        return unknown(bad[:bad_reason] || "unresolved_class_hierarchy") if bad

        @test_class_paths = @classes.select { |_, info| info[:kind] == :test }.keys.sort
        return unknown("no_minitest_test_classes") if @test_class_paths.empty?

        @test_class_paths.each do |path|
          failure = analyze_class(path)
          return unknown(failure) if failure.is_a?(String)
        end
        specs = build_specs
        expected_tests = build_expected_tests
        classes_report = build_classes_report
        {
          "status" => "extracted",
          "reason" => nil,
          "classes" => classes_report,
          "specs" => specs,
          "expected_tests" => expected_tests,
          "assertion_count" => specs.size
        }
      rescue StandardError => e
        unknown("extraction_error:#{e.class}:#{e.message}")
      end

      private

      def unknown(reason)
        {
          "status" => "unknown",
          "reason" => reason,
          "classes" => [],
          "specs" => [],
          "expected_tests" => [],
          "assertion_count" => 0
        }
      end

      def constant_text(node)
        case node
        when Prism::ConstantReadNode
          node.name.to_s
        when Prism::ConstantPathNode
          node.slice.delete_prefix("::")
        else
          nil
        end
      end

      def body_statements(node)
        return [] if node.nil?
        if Prism::StatementsNode === node
          node.body
        else
          [node]
        end
      end

      def scan_dynamic(node)
        return if node.nil? || !@findings.empty?
        if Prism::CallNode === node
          name = node.name
          if DYNAMIC_CALLS.key?(name)
            @findings << "#{DYNAMIC_CALLS.fetch(name)}:#{name}@L#{node.location.start_line}"
            return
          end
          text = name.to_s
          if (text.start_with?("assert") || text.start_with?("refute")) &&
             !SUPPORTED_ASSERTIONS.key?(name)
            @findings << "custom_or_unsupported_assertion:#{name}@L#{node.location.start_line}"
            return
          end
        elsif Prism::DefNode === node
          text = node.name.to_s
          if (text.start_with?("assert") || text.start_with?("refute")) &&
             !%w[assert refute].include?(text)
            @findings << "custom_assertion_macro_definition:#{text}@L#{node.location.start_line}"
            return
          end
        end
        node.compact_child_nodes.each { |child| scan_dynamic(child) }
      end

      def collect_decls(node, lexical)
        return if node.nil?
        case node
        when Prism::ProgramNode
          collect_decls(node.statements, lexical)
        when Prism::StatementsNode
          node.body.each { |child| collect_decls(child, lexical) }
        when Prism::ModuleNode
          name = constant_text(node.constant_path)
          return unless name
          new_lexical = lexical + [name]
          body_statements(node.body).each { |child| collect_decls(child, new_lexical) }
        when Prism::ClassNode
          name = constant_text(node.constant_path)
          return unless name
          path = (lexical + [name]).join("::")
          info = {
            path: path,
            name: name,
            lexical: lexical.dup,
            node: node,
            superclass_ref: constant_text(node.superclass),
            parent: nil,
            kind: nil,
            methods: {},
            setup: { "defined" => false, "calls_super" => false, "ops" => [] },
            teardown: { "defined" => false, "calls_super" => false, "cleared" => [] },
            test_defs: {},
            effective_setup: nil,
            effective_teardown: nil,
            effective_tests: nil,
            bad_reason: nil
          }
          @classes[path] = info
          new_lexical = lexical + [path]
          body_statements(node.body).each { |child| collect_decls(child, new_lexical) }
        else
          # Ignore top-level require/call statements; only class/module trees matter here.
        end
      end

      def resolve_ref(ref, lexical)
        return nil if ref.nil?
        ref = ref.delete_prefix("::")
        return ref if BASE_SUPERCLASSES.include?(ref)
        return ref if @classes.key?(ref)
        lexical.reverse_each do |prefix|
          candidate = "#{prefix}::#{ref}"
          return candidate if @classes.key?(candidate)
        end
        matches = @classes.keys.select { |key| key.split("::").last == ref }
        matches.size == 1 ? matches.first : nil
      end

      def has_test_or_assertion?(node)
        return false if node.nil?
        return true if Prism::DefNode === node && node.name.to_s.start_with?("test_")
        if Prism::CallNode === node && SUPPORTED_ASSERTIONS.key?(node.name)
          return true
        end
        node.compact_child_nodes.any? { |child| has_test_or_assertion?(child) }
      end

      def resolve_kind(path, visiting)
        info = @classes.fetch(path)
        return info[:kind] if info[:kind]
        if visiting.include?(path)
          info[:kind] = :bad
          info[:bad_reason] = "class_inheritance_cycle:#{path}"
          return :bad
        end
        ref = info[:superclass_ref]
        kind = if ref.nil?
                 has_test_or_assertion?(info[:node]) ? :bad : :non_test
               elsif BASE_SUPERCLASSES.include?(ref.delete_prefix("::"))
                 :test
               else
                 parent = resolve_ref(ref, info[:lexical])
                 if parent.nil?
                   has_test_or_assertion?(info[:node]) ? :bad : :non_test
                 else
                   parent_kind = resolve_kind(parent, visiting + [path])
                   if parent_kind == :test
                     info[:parent] = parent
                     :test
                   elsif parent_kind == :bad
                     :bad
                   else
                     has_test_or_assertion?(info[:node]) ? :bad : :non_test
                   end
                 end
               end
        if kind == :bad && info[:bad_reason].nil?
          info[:bad_reason] = if ref.nil?
                                "missing_minitest_superclass:#{path}"
                              else
                                "unresolved_minitest_superclass:#{ref}@#{path}"
                              end
        end
        info[:kind] = kind
        kind
      end

      def analyze_class(path)
        info = @classes.fetch(path)
        node = info[:node]
        body_statements(node.body).each do |stmt|
          unless Prism::DefNode === stmt
            return fail_class(info, "unsupported_class_statement@L#{stmt.location.start_line}")
          end
          name = stmt.name.to_s
          if %w[setup teardown].include?(name) || name.start_with?("test_")
            if info[:methods].key?(name)
              return fail_class(info, "duplicate_method_definition:#{name}@L#{stmt.location.start_line}")
            end
            info[:methods][name] = stmt
          else
            if contains_supported_assertion?(stmt.body)
              return fail_class(info, "helper_method_assertions:#{name}@L#{stmt.location.start_line}")
            end
          end
        end
        if info[:methods].key?("setup")
          result = parse_setup(info[:methods]["setup"])
          return result if result.is_a?(String)
          info[:setup] = result
        end
        if info[:methods].key?("teardown")
          result = parse_teardown(info[:methods]["teardown"])
          return result if result.is_a?(String)
          info[:teardown] = result
        end
        info[:methods].each do |name, def_node|
          next unless name.start_with?("test_")
          templates = []
          result = parse_test_body(def_node, name, templates)
          return result if result.is_a?(String)
          info[:test_defs][name] = templates
        end
        nil
      end

      def fail_class(info, reason)
        info[:bad_reason] = reason
        reason
      end

      def parse_literal(node)
        case node
        when Prism::IntegerNode
          [true, node.value]
        when Prism::FloatNode
          [true, node.value]
        when Prism::StringNode
          [true, node.unescaped]
        when Prism::SymbolNode
          [true, node.unescaped.to_s]
        when Prism::TrueNode
          [true, true]
        when Prism::FalseNode
          [true, false]
        when Prism::NilNode
          [true, nil]
        when Prism::ArrayNode
          values = []
          node.elements.each do |element|
            ok, value = parse_literal(element)
            return [false, nil] unless ok
            values << value
          end
          [true, values]
        else
          [false, nil]
        end
      end

      def bare_super?(node)
        if Prism::ForwardingSuperNode === node
          return node.block.nil?
        end
        return false unless Prism::SuperNode === node
        return false unless node.block.nil?
        args = node.arguments
        args.nil? || (args.respond_to?(:arguments) && args.arguments.empty?)
      end

      def parse_setup(def_node)
        result = { "defined" => true, "calls_super" => false, "ops" => [] }
        body_statements(def_node.body).each_with_index do |stmt, index|
          if bare_super?(stmt)
            return "multiple_super_in_setup@L#{stmt.location.start_line}" if result["calls_super"]
            return "super_not_first_in_setup@L#{stmt.location.start_line}" unless index.zero?
            result["calls_super"] = true
          elsif Prism::InstanceVariableWriteNode === stmt
            ok, value = parse_literal(stmt.value)
            return "unsupported_setup_expression@L#{stmt.location.start_line}" unless ok
            result["ops"] << { "ivar" => stmt.name.to_s, "value" => value }
          else
            return "unsupported_setup_statement@L#{stmt.location.start_line}"
          end
        end
        result
      end

      def parse_teardown(def_node)
        result = { "defined" => true, "calls_super" => false, "cleared" => [] }
        body_statements(def_node.body).each do |stmt|
          if bare_super?(stmt)
            return "multiple_super_in_teardown@L#{stmt.location.start_line}" if result["calls_super"]
            result["calls_super"] = true
          elsif Prism::InstanceVariableWriteNode === stmt && Prism::NilNode === stmt.value
            result["cleared"] << stmt.name.to_s
          else
            return "unsupported_teardown_statement@L#{stmt.location.start_line}"
          end
        end
        result
      end

      def supported_assertion_call?(node)
        return false unless Prism::CallNode === node
        return false unless SUPPORTED_ASSERTIONS.key?(node.name)
        node.receiver.nil? || Prism::SelfNode === node.receiver
      end

      def contains_supported_assertion?(node)
        return false if node.nil?
        if Prism::CallNode === node && SUPPORTED_ASSERTIONS.key?(node.name)
          return true
        end
        node.compact_child_nodes.any? { |child| contains_supported_assertion?(child) }
      end

      def parse_test_body(def_node, method_name, templates)
        body_statements(def_node.body).each do |stmt|
          if supported_assertion_call?(stmt)
            nested = (stmt.arguments && contains_supported_assertion?(stmt.arguments)) ||
                     (stmt.block && contains_supported_assertion?(stmt.block))
            return "nested_assertion@L#{stmt.location.start_line}" if nested
            if stmt.block && stmt.name != :assert_raises
              return "unexpected_block_on_assertion@L#{stmt.location.start_line}"
            end
            args = stmt.arguments ? stmt.arguments.arguments : []
            if args.any? { |arg| Prism::SplatNode === arg || arg.class.name.include?("Forwarding") }
              return "dynamic_splat_arguments@L#{stmt.location.start_line}"
            end
            mapping = SUPPORTED_ASSERTIONS.fetch(stmt.name)
            templates << {
              "method" => stmt.name.to_s,
              "kind" => mapping.fetch("kind"),
              "polarity" => mapping.fetch("polarity"),
              "line" => stmt.location.start_line
            }
          elsif Prism::LocalVariableWriteNode === stmt
            if contains_supported_assertion?(stmt.value)
              return "nested_assertion@L#{stmt.location.start_line}"
            end
          else
            return "unsupported_test_statement@L#{stmt.location.start_line}"
          end
        end
        nil
      end

      def effective_setup(path, visiting = [])
        info = @classes.fetch(path)
        return info[:effective_setup] if info[:effective_setup]
        parent_ops = info[:parent] ? effective_setup(info[:parent], visiting + [path]) : []
        setup = info[:setup]
        result = if setup["defined"]
                   setup["calls_super"] ? parent_ops + setup["ops"] : setup["ops"].dup
                 else
                   parent_ops.dup
                 end
        info[:effective_setup] = result
        result
      end

      def effective_teardown(path, visiting = [])
        info = @classes.fetch(path)
        return info[:effective_teardown] if info[:effective_teardown]
        parent_keys = info[:parent] ? effective_teardown(info[:parent], visiting + [path]) : []
        teardown = info[:teardown]
        result = if teardown["defined"]
                   teardown["calls_super"] ? teardown["cleared"] + parent_keys : teardown["cleared"].dup
                 else
                   parent_keys.dup
                 end
        result = result.uniq
        info[:effective_teardown] = result
        result
      end

      def effective_tests(path, visiting = [])
        info = @classes.fetch(path)
        return info[:effective_tests] if info[:effective_tests]
        result = info[:parent] ? effective_tests(info[:parent], visiting + [path]).dup : {}
        info[:test_defs].each { |name, templates| result[name] = templates }
        info[:effective_tests] = result
        result
      end

      def build_specs
        spec_id = 0
        specs = []
        @test_class_paths.each do |path|
          effective_tests(path).keys.sort.each do |test_name|
            effective_tests(path).fetch(test_name).each do |template|
              specs << {
                "id" => spec_id,
                "className" => path,
                "testName" => test_name,
                "method" => template.fetch("method"),
                "kind" => template.fetch("kind"),
                "polarity" => template.fetch("polarity"),
                "line" => template.fetch("line")
              }
              spec_id += 1
            end
          end
        end
        specs
      end

      def build_expected_tests
        rows = []
        @test_class_paths.each do |path|
          effective_tests(path).keys.sort.each do |test_name|
            rows << { "className" => path, "testName" => test_name }
          end
        end
        rows
      end

      def build_classes_report
        @test_class_paths.map do |path|
          info = @classes.fetch(path)
          {
            "name" => path,
            "superclass" => info[:superclass_ref],
            "parent" => info[:parent],
            "setup" => info[:setup].merge(
              "effective_ops" => effective_setup(path)
            ),
            "teardown" => info[:teardown].merge(
              "effective_cleared" => effective_teardown(path)
            ),
            "tests" => effective_tests(path).keys.sort
          }
        end
      end
    end
  end
end
