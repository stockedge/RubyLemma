# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cap_minitest_extraction"

class CapMinitestExtractionTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.join(REPO_ROOT, "tools", "cap_minitest_extraction.rb")

  MANDATORY_UNKNOWNS = {
    "arbitrary_minitest_metaprogramming" => "unknown",
    "custom_assertion_macros" => "unknown",
    "extraction_faithfulness_all_ruby" => "unknown"
  }.freeze

  POSITIVE_SOURCE = <<~'RUBY'
    # frozen_string_literal: true
    require "minitest/autorun"

    class BaseCapTest < Minitest::Test
      def setup
        @base = 10
        @shared = 1
      end

      def teardown
        @base = nil
        @shared = nil
      end

      def test_base_assertions
        assert_equal 10, @base
        refute_equal 11, @base
        assert_nil nil
        refute_nil @base
        assert_includes [1, 2, 3], 2
        refute_includes [1, 2, 3], 4
        assert_in_delta 10, 10.5, 0.5
        assert_raises(RuntimeError) { raise RuntimeError, "boom" }
        assert_match(/ab/, "abc")
      end
    end

    class ChildCapTest < BaseCapTest
      def setup
        super
        @child = 20
      end

      def teardown
        @child = nil
        super
      end

      def test_child_assertions
        assert_equal 20, @child
        assert_equal 10, @base
        refute_equal 2, @shared
        assert_nil nil
        refute_nil @child
        assert_includes [4, 5], 5
        refute_includes [4, 5], 6
        assert_in_delta 1, 1.25, 0.5
        assert_raises(ArgumentError) { raise ArgumentError }
        assert_match(/xy/, "xyz")
      end
    end
  RUBY

  SEND_SOURCE = <<~'RUBY'
    require "minitest/autorun"

    class DynamicSendTest < Minitest::Test
      def test_dynamic_send
        send(:assert_equal, 1, 1)
      end
    end
  RUBY

  DEFINE_METHOD_SOURCE = <<~'RUBY'
    require "minitest/autorun"

    class DynamicDefineTest < Minitest::Test
      define_method(:test_dynamic) do
        assert_equal 1, 1
      end
    end
  RUBY

  CUSTOM_MACRO_DEF_SOURCE = <<~'RUBY'
    require "minitest/autorun"

    class CustomMacroTest < Minitest::Test
      def assert_custom(value)
        assert_equal 1, value
      end

      def test_custom
        assert_custom(1)
      end
    end
  RUBY

  CUSTOM_MACRO_CALL_SOURCE = <<~'RUBY'
    require "minitest/autorun"

    class CustomCallTest < Minitest::Test
      def test_custom_call
        assert_custom(1)
      end
    end
  RUBY

  FAILING_RUNTIME_SOURCE = <<~'RUBY'
    require "minitest/autorun"

    class FailingRuntimeTest < Minitest::Test
      def test_fails
        assert_equal 2, 1
      end
    end
  RUBY

  def self.positive_run
    @positive_run ||= begin
      root = Dir.mktmpdir("cap_minitest_w174_positive")
      at_exit { FileUtils.remove_entry(root) if File.directory?(root) }
      test_file = File.join(root, "positive_minitest_test.rb")
      File.write(test_file, POSITIVE_SOURCE)
      out_dir = File.join(root, "out")
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, test_file, out_dir)
      report_path = File.join(out_dir, RailsFormal::CapMinitestExtraction::REPORT_FILENAME)
      report = File.file?(report_path) ? JSON.parse(File.binread(report_path)) : nil
      {
        root: root,
        test_file: test_file,
        out_dir: out_dir,
        stdout: stdout,
        stderr: stderr,
        status: status,
        report: report
      }
    end
  end

  def analyze_source(source, filename = "negative_minitest_test.rb")
    Dir.mktmpdir("cap_minitest_w174_negative") do |dir|
      path = File.join(dir, filename)
      File.write(path, source)
      return RailsFormal::CapMinitestExtraction.analyze(path, File.join(dir, "out"))
    end
  end

  def test_mandatory_unknown_boundaries_and_theorems_are_declared
    assert_equal MANDATORY_UNKNOWNS, RailsFormal::CapMinitestExtraction::UNKNOWNS
    assert_equal MANDATORY_UNKNOWNS, RailsFormal::CapMinitestExtraction.unknowns
    assert_equal %w[
      setup_teardown_isolation_sound
      assert_refute_duality_sound
      minitest_subclass_inherits_setup
      minitest_trace_1to1_rebind_sound
      assert_raises_in_delta_includes_sound
      dynamic_minitest_assertion_fails_closed
    ], RailsFormal::CapMinitestExtraction.theorem_names
  end

  def test_positive_extraction_and_live_hook_one_to_one_trace
    run = self.class.positive_run
    report = run[:report]
    refute_nil report, "CLI failed: #{run[:stderr]}"
    assert_equal "proved", report["status"], report["reason"].inspect
    assert_nil report["reason"]

    extraction = report.fetch("extraction")
    assert_equal "extracted", extraction["status"]
    assert_equal 28, extraction["assertion_count"]
    specs = extraction.fetch("specs")
    assert_equal 28, specs.size

    expected_methods = %w[
      assert_equal refute_equal assert_nil refute_nil assert_includes
      refute_includes assert_in_delta assert_raises assert_match
    ]
    expected_kinds = %w[
      assertEqual refuteEqual assertNil refuteNil assertIncludes
      refuteIncludes assertInDelta assertRaises assertMatch
    ]
    assert_equal expected_methods.sort, specs.map { |spec| spec["method"] }.uniq.sort
    assert_equal expected_kinds.sort, specs.map { |spec| spec["kind"] }.uniq.sort

    classes = extraction.fetch("classes").to_h { |entry| [entry["name"], entry] }
    base = classes.fetch("BaseCapTest")
    child = classes.fetch("ChildCapTest")
    assert_equal "Minitest::Test", base["superclass"]
    assert_equal "BaseCapTest", child["parent"]
    assert_equal true, child.dig("setup", "calls_super")
    assert_equal true, child.dig("teardown", "calls_super")
    assert_equal [
      { "ivar" => "@base", "value" => 10 },
      { "ivar" => "@shared", "value" => 1 },
      { "ivar" => "@child", "value" => 20 }
    ], child.dig("setup", "effective_ops")
    assert_equal %w[@child @base @shared], child.dig("teardown", "effective_cleared")
    assert_equal %w[test_base_assertions test_child_assertions], child["tests"]

    runtime = report.fetch("runtime")
    assert_equal "executed", runtime["status"]
    assert_equal true, runtime["success"]
    assert_equal 28, runtime["event_count"]
    assert_equal 28, runtime.fetch("events").size

    binding = report.fetch("binding")
    assert_equal "verified", binding["status"]
    assert_equal true, binding["one_to_one"]
    assert_equal 28, binding["spec_count"]
    assert_equal 28, binding["event_count"]
    bindings = binding.fetch("bindings")
    assert_equal 28, bindings.size
    assert_equal specs.map { |spec| spec["id"] }, bindings.map { |entry| entry["specId"] }
    assert_equal runtime.fetch("canonical_events").map { |event| event["id"] },
                 bindings.map { |entry| entry["eventId"] }
    bindings.each_with_index do |entry, index|
      assert_equal specs[index]["className"], entry["className"]
      assert_equal specs[index]["testName"], entry["testName"]
      assert_equal specs[index]["kind"], entry["kind"]
    end

    lifecycle = runtime.fetch("lifecycle_verification")
    assert_equal "verified", lifecycle["status"]
    assert_equal true, lifecycle["fresh_instance_isolated"]
    assert_equal true, lifecycle["setup_state_deterministic"]
    assert_equal true, lifecycle["teardown_cleanup_matches"]
    assert_equal 3, lifecycle["checked_tests"]

    certificate = report.fetch("certificate")
    assert_equal "proved", certificate["status"]
    assert_equal RailsFormal::CapMinitestExtraction::CERTIFICATE_FILENAME, certificate["file"]
    assert_match(/\A[0-9a-f]{64}\z/, certificate["sha256"])
    assert_equal RailsFormal::CapMinitestExtraction::THEOREM_NAMES, certificate["theorems"]
    assert RailsFormal::CapMinitestExtraction.verify_certificate(report, run[:out_dir])

    assert_equal MANDATORY_UNKNOWNS, report["unknowns"]
    MANDATORY_UNKNOWNS.each do |key, value|
      assert_equal value, report[key]
    end
  end

  def test_dynamic_and_custom_assertions_fail_closed_to_unknown
    cases = {
      SEND_SOURCE => "dynamic_assertion_send",
      DEFINE_METHOD_SOURCE => "dynamic_assertion_define_method",
      CUSTOM_MACRO_DEF_SOURCE => "custom_assertion_macro_definition",
      CUSTOM_MACRO_CALL_SOURCE => "custom_or_unsupported_assertion"
    }
    cases.each do |source, reason_prefix|
      report = analyze_source(source)
      assert_equal "unknown", report["status"], reason_prefix
      assert report["reason"].to_s.start_with?(reason_prefix),
             "expected #{reason_prefix}, got #{report['reason'].inspect}"
      assert_equal "unknown", report.dig("extraction", "status")
      assert_empty report.dig("extraction", "specs")
      assert_equal "unknown", report.dig("certificate", "status")
      assert_equal MANDATORY_UNKNOWNS, report["unknowns"]
    end
  end

  def test_trace_mismatch_and_failed_runtime_fail_closed
    specs = [
      { "id" => 0, "className" => "TraceTest", "testName" => "test_one", "kind" => "assertEqual" }
    ]
    events = [
      { "id" => 0, "className" => "TraceTest", "testName" => "test_one",
        "kind" => "refuteEqual", "passed" => true }
    ]
    mismatch = RailsFormal::CapMinitestExtraction.verify_binding(specs, events)
    assert_equal "unknown", mismatch["status"]
    assert_equal false, mismatch["one_to_one"]
    assert_match(/\Atrace_binding_mismatch_at_0/, mismatch["reason"])
    assert_empty mismatch["bindings"]

    count = RailsFormal::CapMinitestExtraction.verify_binding(specs, [])
    assert_equal "unknown", count["status"]
    assert_match(/\Atrace_count_mismatch/, count["reason"])

    failed_event = [
      { "id" => 0, "className" => "TraceTest", "testName" => "test_one",
        "kind" => "assertEqual", "passed" => false }
    ]
    failed = RailsFormal::CapMinitestExtraction.verify_binding(specs, failed_event)
    assert_equal "unknown", failed["status"]
    assert_match(/\Aexecuted_assertion_failed_at_0/, failed["reason"])

    duplicate_specs = [
      { "id" => 0, "className" => "TraceTest", "testName" => "test_one", "kind" => "assertEqual" },
      { "id" => 1, "className" => "TraceTest", "testName" => "test_one", "kind" => "assertEqual" }
    ]
    duplicate_events = [
      { "id" => 0, "className" => "TraceTest", "testName" => "test_one",
        "kind" => "assertEqual", "passed" => true },
      { "id" => 0, "className" => "TraceTest", "testName" => "test_one",
        "kind" => "assertEqual", "passed" => true }
    ]
    duplicate = RailsFormal::CapMinitestExtraction.verify_binding(duplicate_specs, duplicate_events)
    assert_equal "unknown", duplicate["status"]
    assert_equal "trace_binding_not_unique", duplicate["reason"]

    report = analyze_source(FAILING_RUNTIME_SOURCE)
    assert_equal "unknown", report["status"]
    assert_equal "minitest_process_failed", report["reason"]
    assert_equal false, report.dig("runtime", "success")
    assert_equal "unknown", report.dig("binding", "status")
    assert_equal "unknown", report.dig("certificate", "status")
  end

  def test_tampered_lean_certificate_is_rejected_as_unknown
    run = self.class.positive_run
    report = run[:report]
    refute_nil report, "CLI failed: #{run[:stderr]}"
    assert_equal "proved", report.dig("certificate", "status")
    assert RailsFormal::CapMinitestExtraction.verify_certificate(report, run[:out_dir])

    Dir.mktmpdir("cap_minitest_w174_tamper") do |dir|
      cert_name = RailsFormal::CapMinitestExtraction::CERTIFICATE_FILENAME
      original = File.binread(File.join(run[:out_dir], cert_name))
      tampered = original.sub(/specId := 0, eventId := (\d+)/) { "specId := 0, eventId := #{$1.to_i + 1}" }
      refute_equal original, tampered
      File.binwrite(File.join(dir, cert_name), tampered)

      refute RailsFormal::CapMinitestExtraction.verify_certificate(report, dir)
      verification = RailsFormal::GenAudit.verify(dir, "tampered_certificate.lean", tampered)
      assert_equal "unknown", verification["status"]

      forged = Marshal.load(Marshal.dump(report))
      forged["certificate"]["sha256"] = Digest::SHA256.hexdigest(tampered)
      forged["certificate"]["status"] = "unknown"
      refute RailsFormal::CapMinitestExtraction.verify_certificate(forged, dir)
    end

    refute RailsFormal::CapMinitestExtraction.certificate_source_clean?("theorem x : True := by sorry")
    refute RailsFormal::CapMinitestExtraction.certificate_source_clean?("axiom bad : False")
  end

  def test_cli_exit_codes_and_mandatory_unknown_boundaries
    run = self.class.positive_run
    assert_equal 0, run[:status].exitstatus, run[:stderr]
    proved = JSON.parse(run[:stdout])
    assert_equal "W174", proved["work_id"]
    assert_equal "proved", proved["status"]
    assert_equal 28, proved["assertions"]
    assert_equal "proved", proved.dig("certificate", "status")
    assert_equal MANDATORY_UNKNOWNS, proved["unknowns"]

    Dir.mktmpdir("cap_minitest_w174_cli") do |dir|
      unknown_file = File.join(dir, "dynamic_send_test.rb")
      File.write(unknown_file, SEND_SOURCE)
      out_dir = File.join(dir, "out")
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, unknown_file, out_dir)
      assert_equal 1, status.exitstatus, stderr
      unknown = JSON.parse(stdout)
      assert_equal "unknown", unknown["status"]
      assert_match(/dynamic_assertion_send/, unknown["reason"])
      assert_equal MANDATORY_UNKNOWNS, unknown["unknowns"]
      report = JSON.parse(
        File.binread(File.join(out_dir, RailsFormal::CapMinitestExtraction::REPORT_FILENAME))
      )
      assert_equal "unknown", report["status"]
      assert_equal MANDATORY_UNKNOWNS, report["unknowns"]
    end

    [
      [],
      ["only_one_argument"],
      [File.join(REPO_ROOT, "does_not_exist_w174.rb"), "unused_out"]
    ].each do |args|
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, *args)
      assert_equal 2, status.exitstatus, "args=#{args.inspect} stdout=#{stdout} stderr=#{stderr}"
    end
  end
end
