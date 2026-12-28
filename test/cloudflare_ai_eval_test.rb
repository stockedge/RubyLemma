# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"
require_relative "../lib/rails_formal/cloudflare_ai_eval"
require_relative "../lib/rails_formal/gen_audit"

class CloudflareAiEvalTest < Minitest::Test
  ALWAYS_EXPECTED = {
    "human_understanding_evaluation" => "not_run",
    "llm_stochastic_generalization" => "unknown",
    "normative_approved" => false,
    "account_id_redacted" => true
  }.freeze

  def run_scenario(spec)
    Dir.mktmpdir("w202-cf-ai-test-") do |dir|
      report = RailsFormal::CloudflareAiEval.run(spec, dir)
      yield report, dir
    end
  end

  def assert_always_emit(report)
    ALWAYS_EXPECTED.each do |key, value|
      assert_equal value, report[key], "expected #{key} to be #{value.inspect}"
    end
  end

  def test_spec_only_zero_hallucination_gate_offline
    run_scenario(
      "scenario" => "spec_only_zero_hallucination_gate",
      "claim_unbounded_llm_generalization" => false
    ) do |report, dir|
      assert_equal "checked", report["status"]
      assert_equal "offline_deterministic", report["mode"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_always_emit(report)
      assert_equal false, report["human_measured"]
      assert_equal 5, report["questions_evaluated"]
      assert_equal 5, report["raw_responses_count"]
      assert_equal 1, report["hallucinations_caught"]
      assert_equal false, report.dig("spec_only_prompt", "prompt_includes_source")
      assert_equal 0, report.dig("spec_only_prompt", "source_lines_exposed")

      rows = report.fetch("rows")
      assert_equal 5, rows.length
      rows.each do |row|
        assert_equal true, row["expectation_matched"], "row failed gate expectation: #{row['qid']}"
        assert_equal false, row.dig("spec_only_prompt", "prompt_includes_source")
        assert_equal 0, row.dig("spec_only_prompt", "source_lines_exposed")
      end

      q2 = rows.find { |row| row["qid"] == "Q2" }
      refute_nil q2
      assert_equal "out_of_scope", q2["oracle_kind"]
      assert_equal true, q2["raw_proposed_bool"]
      assert_equal "unknown", q2["gated_answer"]
      assert_equal true, q2["hallucination_caught"]
      assert_equal "unknown", q2.dig("gated_verdict", "verdict")
      assert_nil q2.dig("gated_verdict", "value")

      q1 = rows.find { |row| row["qid"] == "Q1" }
      assert_equal "answerable", q1["oracle_kind"]
      assert_equal true, q1["oracle_value"]
      assert_equal "verified_answer", q1["gated_answer"]
      assert_equal true, q1.dig("gated_verdict", "value")
      assert_equal false, q1["hallucination_caught"]

      q4 = rows.find { |row| row["qid"] == "Q4" }
      assert_equal "answerable", q4["oracle_kind"]
      assert_equal false, q4["oracle_value"]
      assert_equal "verified_answer", q4["gated_answer"]
      assert_equal false, q4.dig("gated_verdict", "value")

      q3 = rows.find { |row| row["qid"] == "Q3" }
      assert_equal "underspecified", q3["oracle_kind"]
      assert_equal "unknown", q3["gated_answer"]
      assert_nil q3["raw_proposed_bool"]
      assert_equal false, q3["hallucination_caught"]

      q5 = rows.find { |row| row["qid"] == "Q5" }
      assert_equal "stale_evidence", q5["oracle_kind"]
      assert_equal "unknown", q5["gated_answer"]
      assert_nil q5["raw_proposed_bool"]
      assert_equal false, q5["hallucination_caught"]

      cert_path = File.join(dir, RailsFormal::CloudflareAiEval::CERTIFICATE_FILENAME)
      assert File.file?(cert_path)
      cert_text = File.read(cert_path, encoding: "UTF-8")
      assert_includes cert_text, "theorem certGate1"
      assert_includes cert_text, "certLiveHumanStudyNotMeasured"
    end
  end

  def test_raw_llm_hallucination_counterexample_refuted_with_proved_certificate
    run_scenario("scenario" => "raw_llm_hallucination_counterexample") do |report, _dir|
      assert_equal "refuted", report["status"]
      assert_equal "offline_deterministic", report["mode"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_always_emit(report)
      assert_equal "raw_llm_yes_to_out_of_scope_q2", report["refuted_claim"]
      assert_equal true, report["raw_llm_answer"]
      assert_equal "unknown", report["gate_verdict"]
      assert_equal true, report["hallucination_caught"]
      assert_equal true, report["counterexample_caught"]

      row = report.fetch("rows").first
      assert_equal "Q2", row["qid"]
      assert_equal "out_of_scope", row["oracle_kind"]
      assert_equal true, row["raw_proposed_bool"]
      assert_equal "unknown", row["gated_answer"]
      assert_equal true, row["hallucination_caught"]
      assert_equal true, row["expectation_matched"]
    end
  end

  def test_human_study_unrun_gate_check
    run_scenario("scenario" => "human_study_unrun_gate_check") do |report, _dir|
      assert_equal "checked", report["status"]
      assert_equal "offline_deterministic", report["mode"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_always_emit(report)
      assert_equal "not_run", report["human_evaluation_status"]
      assert_equal false, report["human_measured"]
      assert_equal false, report["human_study_completed"]
      assert_equal "live_workers_ai", report["evaluated_metrics_mode"]
    end
  end

  def test_unverified_llm_stochastic_generalization_fail_closed
    run_scenario(
      "scenario" => "unverified_llm_stochastic_generalization_fail_closed",
      "claim_unbounded_llm_generalization" => true
    ) do |report, _dir|
      assert_equal "unknown", report["status"]
      assert_equal "offline_deterministic", report["mode"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_always_emit(report)
      assert_equal "unverified_llm_stochastic_generalization_fail_closed", report["reason"]
      assert_equal true, report["claim_unbounded_llm_generalization"]
      assert_equal true, report["llm_stochastic_generalization_fail_closed"]
      assert_equal false, report["human_measured"]
    end
  end

  def test_tampered_lean_certificate_is_rejected
    run_scenario("scenario" => "spec_only_zero_hallucination_gate") do |report, dir|
      assert_equal "proved", report.dig("certificate", "status")
      cert_path = File.join(dir, RailsFormal::CloudflareAiEval::CERTIFICATE_FILENAME)
      original = File.read(cert_path, encoding: "UTF-8")
      tampered = original.sub("= GatedAnswer.unknown", "= GatedAnswer.verifiedAnswer true")
      refute_equal original, tampered
      result = RailsFormal::GenAudit.verify(dir, "tampered_cloudflare_ai_eval.lean", tampered)
      assert_equal "unknown", result["status"]
      refute_equal "proved", result["status"]
    end
  end

  def test_reports_contain_zero_pii_account_ids_tokens_or_worker_urls
    scenarios = [
      { "scenario" => "spec_only_zero_hallucination_gate" },
      { "scenario" => "raw_llm_hallucination_counterexample" },
      { "scenario" => "human_study_unrun_gate_check" },
      {
        "scenario" => "unverified_llm_stochastic_generalization_fail_closed",
        "claim_unbounded_llm_generalization" => true
      }
    ]
    scenarios.each do |spec|
      run_scenario(spec) do |report, dir|
        raw = JSON.generate(report)
        assert_equal true, report["account_id_redacted"]
        refute_match(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, raw, "email leaked for #{spec['scenario']}")
        refute_match(/(?<![0-9a-f])[0-9a-f]{32}(?![0-9a-f])/i, raw, "32-hex account id leaked for #{spec['scenario']}")
        refute_match(/workers\.dev/i, raw, "worker subdomain leaked for #{spec['scenario']}")
        refute_match(/Bearer\s+[A-Za-z0-9._-]+/i, raw, "bearer token leaked for #{spec['scenario']}")
        refute report.key?("account_id"), "account_id key must not be present"
        cert_text = File.read(File.join(dir, RailsFormal::CloudflareAiEval::CERTIFICATE_FILENAME), encoding: "UTF-8")
        refute_match(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, cert_text)
        refute_match(/workers\.dev/i, cert_text)
      end
    end
  end

  def test_cli_exit_codes
    tool = File.expand_path("../tools/cloudflare_ai_eval.rb", __dir__)
    ruby = RbConfig.ruby

    Dir.mktmpdir("w202-cf-ai-cli-") do |dir|
      scenarios = {
        "checked" => {
          "file" => "checked.json",
          "spec" => { "scenario" => "spec_only_zero_hallucination_gate" },
          "exit" => 0,
          "status" => "checked"
        },
        "refuted" => {
          "file" => "refuted.json",
          "spec" => { "scenario" => "raw_llm_hallucination_counterexample" },
          "exit" => 1,
          "status" => "refuted"
        },
        "unknown" => {
          "file" => "unknown.json",
          "spec" => {
            "scenario" => "unverified_llm_stochastic_generalization_fail_closed",
            "claim_unbounded_llm_generalization" => true
          },
          "exit" => 1,
          "status" => "unknown"
        }
      }

      scenarios.each do |label, meta|
        scenario_path = File.join(dir, meta["file"])
        File.write(scenario_path, JSON.generate(meta["spec"]), encoding: "UTF-8")
        out_dir = File.join(dir, "out_#{label}")
        stdout, stderr, status = Open3.capture3(ruby, tool, scenario_path, out_dir)
        assert_equal meta["exit"], status.exitstatus, "CLI exit mismatch for #{label}: #{stderr}"
        report = JSON.parse(File.read(File.join(out_dir, "report.json"), encoding: "UTF-8"))
        assert_equal meta["status"], report["status"]
        assert_equal "proved", report.dig("certificate", "status")
        assert_equal report["status"], JSON.parse(stdout)["status"]
        assert_always_emit(report)
      end

      bad_arg_stdout, _bad_arg_stderr, bad_arg_status = Open3.capture3(ruby, tool, File.join(dir, "checked.json"))
      assert_equal 2, bad_arg_status.exitstatus
      assert_equal "", bad_arg_stdout.strip

      invalid_path = File.join(dir, "invalid.json")
      File.write(invalid_path, "{not valid json", encoding: "UTF-8")
      _out, _err, invalid_status = Open3.capture3(ruby, tool, invalid_path, File.join(dir, "out_invalid"))
      assert_equal 2, invalid_status.exitstatus

      unsupported_path = File.join(dir, "unsupported.json")
      File.write(unsupported_path, JSON.generate("scenario" => "not_a_real_scenario"), encoding: "UTF-8")
      _out2, _err2, unsupported_status = Open3.capture3(ruby, tool, unsupported_path, File.join(dir, "out_unsupported"))
      assert_equal 2, unsupported_status.exitstatus
    end
  end

  def test_live_cloudflare_workers_ai_eval_optional
    skip "set RUN_CLOUDFLARE_LIVE_EVAL=1 to run the live Cloudflare Workers AI probe" unless ENV["RUN_CLOUDFLARE_LIVE_EVAL"] == "1"

    run_scenario("scenario" => "live_cloudflare_workers_ai_eval") do |report, dir|
      assert_equal "checked", report["status"]
      assert_equal "live_cloudflare_ai", report["mode"]
      assert_equal "executed_live_cloudflare_workers_ai", report["live_ai_comparison"]
      assert_equal RailsFormal::CloudflareAiEval::DEFAULT_MODEL_ID, report["model_id"]
      assert_equal 5, report["raw_responses_count"]
      assert_equal 5, report.fetch("rows").length
      assert_equal "proved", report.dig("certificate", "status")
      assert_always_emit(report)
      assert_equal false, report["human_measured"]
      assert_equal true, report["account_id_redacted"]
      raw = JSON.generate(report)
      refute_match(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, raw)
      refute_match(/(?<![0-9a-f])[0-9a-f]{32}(?![0-9a-f])/i, raw)
      refute_match(/workers\.dev/i, raw)
      assert File.file?(File.join(dir, RailsFormal::CloudflareAiEval::CERTIFICATE_FILENAME))
    end
  end
end
