# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/open_non_struct_matcher"
require_relative "../lib/rails_formal/gen_audit"

class OpenNonStructMatcherTest < Minitest::Test
  MODULE = RailsFormal::OpenNonStructMatcher
  SCENARIO_INPUTS = {
    "stateful_counter_non_idempotent" => {
      "scenario" => "stateful_counter_non_idempotent",
      "source" => "class CountingMatcher; def matches?(x); @calls ||= 0; @calls += 1; @calls <= 1; end; end",
      "limit" => 1
    },
    "pure_satisfy_closed_predicate" => {
      "scenario" => "pure_satisfy_closed_predicate",
      "source" => "satisfy { |x| x > 0 && x.even? }"
    },
    "duck_type_respond_to_whitelist" => {
      "scenario" => "duck_type_respond_to_whitelist",
      "source" => 'expect("abc").to respond_to(:size)',
      "required_methods" => ["size"]
    },
    "anchored_ascii_regex_subset" => {
      "scenario" => "anchored_ascii_regex_subset",
      "source" => 'expect("abc").to match(/\A[a-z]+\z/)',
      "pattern" => "\\A[a-z]+\\z"
    },
    "asymmetric_negated_matcher" => {
      "scenario" => "asymmetric_negated_matcher",
      "source" => "RSpec::Matchers.define(:asym_probe) do\n  match { |x| x > 10 }\n  match_when_negated { |x| x > 0 }\nend",
      "positive_predicate" => "x > 10",
      "negative_predicate" => "x > 0"
    },
    "unmodeled_arbitrary_ruby_matcher" => {
      "scenario" => "unmodeled_arbitrary_ruby_matcher",
      "source" => 'satisfy { |x| IO.read("x").to_i > 0 } && Time.now && eval("x") && define_method(:foo) {}'
    }
  }.freeze

  def assert_no_checked_or_proved(value)
    case value
    when Hash
      value.each_value { |child| assert_no_checked_or_proved(child) }
    when Array
      value.each { |child| assert_no_checked_or_proved(child) }
    when String
      refute_equal "checked", value
      refute_equal "proved", value
    end
  end

  def test_live_rspec_expectations_version
    assert_equal "3.13.6", MODULE.rspec_version
  end

  def test_all_six_restricted_scenarios_with_runtime_and_lean_certificates
    Dir.mktmpdir do |root|
      reports = {}
      SCENARIO_INPUTS.each do |name, input|
        out = File.join(root, name)
        report = MODULE.evaluate(input, out)
        reports[name] = report
        assert_equal "unknown", report["arbitrary_ruby_matcher_equivalence"]
        assert_equal "unknown", report["backtracking_regex_termination"]
        assert_equal "unknown", report["runtime_monkey_patching"]
        assert_equal "unknown", report["whole_program"]
        assert_equal "unknown", report["dispatch"]

        if name == "unmodeled_arbitrary_ruby_matcher"
          assert_equal "unknown", report["status"]
          refute_equal "checked", report["status"]
          refute_equal "proved", report["status"]
          assert_nil report["certificate"]
          assert_equal true, report["fail_closed"]
          assert_includes report["reason"], "unbounded_closures_and_io:"
          assert_includes report["boundaries"], "unbounded_closures_and_io:IO"
          assert_includes report["boundaries"], "unbounded_closures_and_io:time_now"
          assert_includes report["boundaries"], "unbounded_closures_and_io:eval"
          assert_includes report["boundaries"], "open_world_monkey_patching:metaprogramming"
          assert_no_checked_or_proved(report)
          next
        end

        assert_equal "checked", report["status"], "#{name}: #{report['reason']}"
        assert_equal "verified", report["reason"]
        assert_equal "matched", report.dig("runtime", "status")
        assert_equal "3.13.6", report.dig("runtime", "rspec")
        assert_equal "3.13.6", report.dig("runtime", "rspec_requirement")
        assert_equal "CRuby #{RUBY_VERSION} / RSpec 3.13.6", report.dig("runtime", "engine")

        cert = report["certificate"]
        assert_equal "proved", cert["status"]
        cert_path = File.join(out, cert["file"])
        assert File.file?(cert_path), "missing certificate #{cert_path}"
        cert_text = File.read(cert_path, encoding: "UTF-8")
        assert_equal Digest::SHA256.hexdigest(cert_text), cert["sha256"]
        refute_match(/\bsorry\b|\badmit\b/, cert_text)
      end

      stateful = reports.fetch("stateful_counter_non_idempotent")
      assert_equal [true, false], stateful.dig("witness", "calls")
      assert_equal true, stateful.dig("witness", "non_idempotent")
      assert_equal true, stateful.dig("witness", "first")
      assert_equal false, stateful.dig("witness", "second")
      assert_equal [1, 2], stateful.dig("witness", "counter_values")

      satisfy = reports.fetch("pure_satisfy_closed_predicate")
      assert_equal true, satisfy.dig("witness", "matches")
      assert_equal "x > 0 && x.even?", satisfy["predicate"]
      assert_equal true, satisfy["pure"]
      assert_equal true, satisfy["negation_sound"]
      samples = satisfy["samples"].to_h { |row| [row["input"], row["expected"]] }
      assert_equal false, samples[-4]
      assert_equal false, samples[0]
      assert_equal false, samples[1]
      assert_equal true, samples[2]
      assert_equal false, samples[3]
      assert_equal true, samples[4]
      assert_equal true, satisfy.dig("runtime", "observations").all? { |row| row["idempotent"] }

      respond = reports.fetch("duck_type_respond_to_whitelist")
      assert_equal ["size"], respond["required_methods"]
      assert_equal true, respond.dig("witness", "matches")
      string_sample = respond.fetch("samples").find { |row| row["class_name"] == "String" }
      object_sample = respond.fetch("samples").find { |row| row["class_name"] == "Object" }
      assert_equal true, string_sample["expected"]
      assert_equal false, object_sample["expected"]
      assert respond.dig("runtime", "observations").all? do |row|
        row["positive"] == row["expected"] && row["negated"] == !row["expected"]
      end

      regex = reports.fetch("anchored_ascii_regex_subset")
      assert_equal "\\A[a-z]+\\z", regex["pattern"]
      assert_equal "lower_alpha", regex["character_class"]
      assert_equal true, regex["anchored"]
      assert_equal true, regex["finite_ascii"]
      regex_samples = regex["samples"].to_h { |row| [row["input"], row["expected"]] }
      assert_equal true, regex_samples["abc"]
      assert_equal false, regex_samples[""]
      assert_equal false, regex_samples["ABC"]
      assert_equal false, regex_samples["abc1"]

      asym = reports.fetch("asymmetric_negated_matcher")
      assert_equal 20, asym.dig("witness", "input")
      assert_equal true, asym.dig("witness", "matches")
      assert_equal true, asym.dig("witness", "does_not_match")
      assert_equal true, asym.dig("witness", "both_expectations_pass")
      assert_equal true, asym.dig("witness", "diverges")
      asym_witness_obs = asym.dig("runtime", "observations").find { |row| row["input"] == 20 }
      assert_equal true, asym_witness_obs["positive_pass"]
      assert_equal true, asym_witness_obs["negated_pass"]
      asym_5 = asym.dig("runtime", "observations").find { |row| row["input"] == 5 }
      assert_equal false, asym_5["positive_pass"]
      assert_equal true, asym_5["negated_pass"]
      assert_equal false, asym_5["diverges"]
      asym_minus1 = asym.dig("runtime", "observations").find { |row| row["input"] == -1 }
      assert_equal false, asym_minus1["positive_pass"]
      assert_equal false, asym_minus1["negated_pass"]
      assert_equal true, asym_minus1["diverges"]
    end
  end

  def test_tampered_lean_certificate_is_rejected
    valid = MODULE.stateful_certificate_text(1)
    assert_includes valid, "(certificateStateful_call1).1 = true"
    tampered = valid.sub(
      "(certificateStateful_call1).1 = true",
      "(certificateStateful_call1).1 = false"
    )
    refute_equal valid, tampered
    Dir.mktmpdir do |dir|
      result = MODULE.verify_certificate(dir, "tampered.lean", tampered)
      refute_equal "proved", result["status"]
      assert_includes %w[unknown blocked refuted], result["status"]
      assert File.file?(File.join(dir, "tampered.lean"))
    end
  end

  def test_fail_closed_arbitrary_ruby_matcher_is_never_checked_or_proved
    report = MODULE.evaluate(SCENARIO_INPUTS.fetch("unmodeled_arbitrary_ruby_matcher"), nil)
    assert_equal "unknown", report["status"]
    refute_equal "checked", report["status"]
    refute_equal "proved", report["status"]
    assert_nil report["certificate"]
    assert_equal true, report["fail_closed"]
    assert_no_checked_or_proved(report)
  end

  def test_cli_exit_codes_and_report_output
    tool = File.expand_path("../tools/open_non_struct_matcher.rb", __dir__)
    Dir.mktmpdir do |root|
      checked_json = File.join(root, "checked.json")
      File.write(checked_json, JSON.generate(SCENARIO_INPUTS.fetch("stateful_counter_non_idempotent")))
      checked_out = File.join(root, "checked_out")
      out, err, status = Open3.capture3(RbConfig.ruby, tool, checked_json, checked_out)
      assert_equal 0, status.exitstatus, "stdout=#{out}\nstderr=#{err}"
      report = JSON.parse(File.read(File.join(checked_out, "report.json"), encoding: "UTF-8"))
      assert_equal "checked", report["status"]
      assert_equal "proved", report.dig("certificate", "status")
      assert File.file?(File.join(checked_out, report.dig("certificate", "file")))

      unknown_json = File.join(root, "unknown.json")
      File.write(unknown_json, JSON.generate(SCENARIO_INPUTS.fetch("unmodeled_arbitrary_ruby_matcher")))
      unknown_out = File.join(root, "unknown_out")
      out, err, status = Open3.capture3(RbConfig.ruby, tool, unknown_json, unknown_out)
      assert_equal 1, status.exitstatus, "stdout=#{out}\nstderr=#{err}"
      unknown_report = JSON.parse(File.read(File.join(unknown_out, "report.json"), encoding: "UTF-8"))
      assert_equal "unknown", unknown_report["status"]
      assert_nil unknown_report["certificate"]
      assert_no_checked_or_proved(unknown_report)

      _out, _err, no_args = Open3.capture3(RbConfig.ruby, tool)
      assert_equal 2, no_args.exitstatus
      _out, _err, missing = Open3.capture3(RbConfig.ruby, tool, File.join(root, "missing.json"), checked_out)
      assert_equal 2, missing.exitstatus
      bad_json = File.join(root, "bad.json")
      File.write(bad_json, "{not json")
      _out, _err, bad = Open3.capture3(RbConfig.ruby, tool, bad_json, checked_out)
      assert_equal 2, bad.exitstatus
    end
  end
end
