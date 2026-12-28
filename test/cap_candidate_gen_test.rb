# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cap_candidate_gen"

class CapCandidateGenTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "tools/cap_candidate_gen.rb")
  CRUBY_VERSION = "3.4.13"

  def build_spec(family, params:, body:)
    {
      "family" => family,
      "oracle" => {
        "class" => "W175Oracle",
        "method" => "call",
        "source" => <<~RUBY
          class W175Oracle
            def self.call(#{params})
              #{body}
            end
          end
        RUBY
      }
    }
  end

  def assert_isolated_cruby_execution(execution, expected_result, expected_parent_pid: Process.pid)
    assert_equal "observed", execution.fetch("status")
    assert_equal "isolated_subprocess", execution.fetch("mechanism")
    assert_equal true, execution.fetch("isolated")
    assert_kind_of Integer, execution.fetch("parent_pid")
    if expected_parent_pid
      assert_equal expected_parent_pid, execution.fetch("parent_pid")
    else
      refute_equal Process.pid, execution.fetch("parent_pid")
    end
    assert_kind_of Integer, execution.fetch("child_pid")
    refute_equal execution.fetch("parent_pid"), execution.fetch("child_pid")
    assert_equal RbConfig.ruby, execution.fetch("executable")
    assert_equal CRUBY_VERSION, execution.fetch("child_ruby_version")
    assert_equal expected_result, execution.fetch("result")
    assert_equal 0, execution.fetch("exit_status")
    assert_match(/\A[0-9a-f]{64}\z/, execution.fetch("stdout_sha256"))
  end

  def test_discount_rounding_discovers_101_10_witness_distinguishing_90_and_91
    spec = build_spec("discount_rounding", params: "price, rate",
      body: "price - (price * rate) / 100")

    Dir.mktmpdir("w175-discount-") do |dir|
      report = RailsFormal::CapCandidateGen.run(spec, output_dir: dir)

      assert_equal "converged_hypothesis", report.fetch("status")
      assert_equal "unique_survivor_within_declared_family", report.fetch("reason")
      assert_equal "proved", report.fetch("result")
      assert_equal "proved", report.fetch("verification_status")
      assert_equal "proved", report.fetch("certificate_status")
      assert_equal CRUBY_VERSION, report.fetch("ruby_version")
      assert_equal 1, report.fetch("rounds_executed")

      witness = report.fetch("witness")
      assert_equal [101, 10], witness.fetch("input")
      assert_equal %w[round_down_final round_down_discount], witness.fetch("candidate_ids")
      assert_equal [90, 91], witness.fetch("candidate_outputs")

      round = report.fetch("rounds").fetch(0)
      assert_equal "observation_added", round.fetch("status")
      assert_equal [101, 10], round.dig("witness", "input")
      assert_equal({ "input" => [101, 10], "output" => 91 }, round.fetch("observation_added"))

      assert_equal ["round_down_discount"],
        report.fetch("surviving_candidates").map { |candidate| candidate.fetch("id") }
      assert_equal ["price - price * rate / 100"], report.fetch("remaining_candidates")
      assert_equal 5, report.fetch("observations").length

      assert_isolated_cruby_execution(report.fetch("oracle_executions").fetch(0), 91)

      certificate = File.read(report.fetch("certificate_file"), encoding: "UTF-8")
      assert_includes certificate, "theorem witness_distinguishes_1"
      assert_includes certificate, "theorem witness_output_left_1 : h0 (101, 10) = 90"
      assert_includes certificate, "theorem witness_output_right_1 : h1 (101, 10) = 91"
    end
  end

  def test_boolean_policy_family_runs_isolated_cruby_oracle_and_converges
    spec = build_spec("boolean_policy", params: "admin, active", body: "admin || active")

    Dir.mktmpdir("w175-boolean-") do |dir|
      report = RailsFormal::CapCandidateGen.run(spec, output_dir: dir)

      assert_equal "converged_hypothesis", report.fetch("status")
      assert_equal "proved", report.fetch("result")
      assert_equal "proved", report.fetch("certificate_status")
      assert_equal [true, false], report.dig("witness", "input")
      assert_equal [false, true], report.dig("witness", "candidate_outputs")
      assert_equal ["admin_or_active"],
        report.fetch("surviving_candidates").map { |candidate| candidate.fetch("id") }

      assert_isolated_cruby_execution(report.fetch("oracle_executions").fetch(0), true)
    end
  end

  def test_string_predicate_family_runs_isolated_cruby_oracle_and_converges
    spec = build_spec("string_predicate", params: "value", body: 'value.start_with?("admin")')

    Dir.mktmpdir("w175-string-") do |dir|
      report = RailsFormal::CapCandidateGen.run(spec, output_dir: dir)

      assert_equal "converged_hypothesis", report.fetch("status")
      assert_equal "proved", report.fetch("result")
      assert_equal "proved", report.fetch("certificate_status")
      assert_equal "guest", report.dig("witness", "input")
      assert_equal [false, true], report.dig("witness", "candidate_outputs")
      assert_equal ["prefix_admin"],
        report.fetch("surviving_candidates").map { |candidate| candidate.fetch("id") }

      assert_isolated_cruby_execution(report.fetch("oracle_executions").fetch(0), false)
    end
  end

  def test_family_inadequate_returns_empty_version_space_and_unknown_never_proved
    spec = build_spec("family_inadequate", params: "value", body: "2 * value")

    Dir.mktmpdir("w175-inadequate-") do |dir|
      report = RailsFormal::CapCandidateGen.run(spec, output_dir: dir)

      assert_equal "family_inadequate", report.fetch("status")
      assert_equal "empty_version_space_against_declared_family", report.fetch("reason")
      assert_equal "unknown", report.fetch("result")
      refute_equal "proved", report.fetch("result")
      assert_equal [], report.fetch("surviving_candidates")
      assert_equal [], report.fetch("remaining_candidates")
      assert_equal 1, report.fetch("rounds_executed")
      assert_equal [0, 1], report.dig("witness", "candidate_outputs")
      assert_equal "observation_added", report.dig("rounds", 0, "status")
      assert_equal 2, report.dig("rounds", 0, "observation_added", "output")

      assert_isolated_cruby_execution(report.fetch("oracle_executions").fetch(0), 2)

      certificate = File.read(report.fetch("certificate_file"), encoding: "UTF-8")
      assert_includes certificate, "theorem version_space_empty"
    end
  end

  def test_unique_survivor_is_never_normatively_approved_and_open_worlds_remain_unknown
    spec = build_spec("boolean_policy", params: "admin, active", body: "admin || active")

    Dir.mktmpdir("w175-normative-") do |dir|
      report = RailsFormal::CapCandidateGen.run(spec, output_dir: dir)

      assert_equal 1, report.fetch("surviving_candidates").length
      assert_equal "proved", report.fetch("result")
      assert_equal false, report.fetch("normative_approved")
      assert_equal false, report.fetch("human_signed")
      assert_equal "unknown", report.fetch("open_world_true_business_intent")
      assert_equal "unknown", report.fetch("unbounded_hypothesis_completeness")
    end
  end

  def test_tampered_lean_certificate_is_rejected_as_unknown
    spec = build_spec("discount_rounding", params: "price, rate",
      body: "price - (price * rate) / 100")

    Dir.mktmpdir("w175-tamper-") do |dir|
      report = RailsFormal::CapCandidateGen.run(spec, output_dir: dir)
      assert_equal "proved", report.fetch("certificate_status")

      source = File.read(report.fetch("certificate_file"), encoding: "UTF-8")
      assert_includes source, "= true := by decide"

      baseline = RailsFormal::CapCandidateGen.verify_certificate(
        source, File.join(dir, "baseline")
      )
      assert_equal "proved", baseline.fetch("status")

      tampered = source.sub("= true := by decide", "= false := by decide")
      refute_equal source, tampered
      rejected = RailsFormal::CapCandidateGen.verify_certificate(
        tampered, File.join(dir, "tampered")
      )
      assert_equal "unknown", rejected.fetch("status")
      refute_equal "proved", rejected.fetch("status")
    end
  end

  def test_cli_exit_codes_for_success_failure_and_invalid_invocation
    Dir.mktmpdir("w175-cli-") do |dir|
      out, err, status = Open3.capture3(RbConfig.ruby, CLI)
      assert_equal 2, status.exitstatus
      assert_empty out
      assert_includes err, "usage:"

      invalid_spec = File.join(dir, "invalid.json")
      File.write(invalid_spec, "{not json")
      out, err, status = Open3.capture3(RbConfig.ruby, CLI, invalid_spec,
        File.join(dir, "invalid-out"))
      assert_equal 2, status.exitstatus
      assert_empty out
      assert_includes err, "cap_candidate_gen:"

      ok_spec = build_spec("boolean_policy", params: "admin, active", body: "admin || active")
      ok_spec_path = File.join(dir, "ok.json")
      File.write(ok_spec_path, JSON.generate(ok_spec))
      out, err, status = Open3.capture3(RbConfig.ruby, CLI, ok_spec_path,
        File.join(dir, "ok-out"))
      assert_equal 0, status.exitstatus, err
      ok_report = JSON.parse(out)
      assert_equal "rails_formal_capability4_candidate_gen", ok_report.fetch("kind")
      assert_equal "W175", ok_report.fetch("work_id")
      assert_equal "converged_hypothesis", ok_report.fetch("status")
      assert_equal "proved", ok_report.fetch("result")
      assert_isolated_cruby_execution(ok_report.fetch("oracle_executions").fetch(0), true,
        expected_parent_pid: nil)
      assert File.file?(ok_report.fetch("certificate_file"))

      fail_spec = build_spec("family_inadequate", params: "value", body: "2 * value")
      fail_spec_path = File.join(dir, "fail.json")
      File.write(fail_spec_path, JSON.generate(fail_spec))
      out, err, status = Open3.capture3(RbConfig.ruby, CLI, fail_spec_path,
        File.join(dir, "fail-out"))
      assert_equal 1, status.exitstatus, err
      fail_report = JSON.parse(out)
      assert_equal "family_inadequate", fail_report.fetch("status")
      assert_equal "unknown", fail_report.fetch("result")
    end
  end
end
