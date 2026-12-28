# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/stateful_multi_method_cegis"

class StatefulMultiMethodCegisTest < Minitest::Test
  TOOL = File.expand_path("../tools/stateful_multi_method_cegis.rb", __dir__)

  ALWAYS_UNKNOWN_KEYS = %w[
    unmodeled_external_webhook_callbacks
    unbounded_concurrent_db_interleavings
    business_norm_approval_beyond_observed_traces
    whole_program_unconditional_decision
  ].freeze

  USER_HOME_PATTERNS = [
    /[A-Za-z]:\\Users\\/i,
    /[A-Za-z]:\/Users\//i,
    /\/Users\//,
    /\/home\//
  ].freeze

  def assert_honest_boundaries(document)
    ALWAYS_UNKNOWN_KEYS.each do |key|
      assert_equal "unknown", document.fetch(key), "top-level #{key} must be unknown"
      assert_equal "unknown", document.dig("unknowns", key), "nested unknowns.#{key} must be unknown"
      assert_equal "unknown", document.dig("honest_boundaries", key), "nested honest_boundaries.#{key} must be unknown"
    end
    assert_equal true, document.fetch("user_paths_redacted")
    assert_equal false, document.fetch("normative_approved")
    assert_equal false, document.dig("honest_boundaries", "normative_approved")
    assert_equal "not_run", document.fetch("human_understanding_evaluation")
    assert_equal "not_run", document.dig("honest_boundaries", "human_understanding_evaluation")
  end

  def assert_no_user_home_paths(document)
    serialized = JSON.generate(document)
    USER_HOME_PATTERNS.each do |pattern|
      refute_match pattern, serialized, "report JSON leaked user-home path matching #{pattern.inspect}"
    end
  end

  def assert_live_active_record_wal(document)
    runtime = document.fetch("runtime")
    assert_match(/\A8\.0\.\d+/, runtime["active_record_version"].to_s)
    assert_match(/\A2\.\d+/, runtime["sqlite3_gem_version"].to_s)
    assert_equal "wal", document.dig("sqlite_wal", "journal_mode")
    assert_equal true, document.dig("sqlite_wal", "active_record_used")
    assert_operator document.dig("sqlite_wal", "sql_counts", "sql").to_i, :>, 0
  end

  def assert_proved_certificate(dir, result, concrete_theorem)
    cert = result.fetch("certificate")
    assert_equal "proved", cert.fetch("status"), result.inspect
    assert_equal concrete_theorem, cert["concrete_theorem"]
    assert_equal "Rails.StatefulMultiMethodCegis", cert["lean_module"]
    filename = cert.fetch("file")
    path = File.join(dir, filename)
    assert File.file?(path), "missing certificate file #{path}"
    source = File.read(path, encoding: "UTF-8")
    assert source.ascii_only?, "certificate must be pure ASCII"
    assert_includes source, "namespace StatefulMultiMethodCegis"
    assert_includes source, "theorem #{concrete_theorem}"
    RailsFormal::StatefulMultiMethodCegis::LEAN_THEOREMS.each do |thm|
      assert_includes source, "theorem #{thm}"
    end
    refute_match(/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/, source)
    assert_equal true, RailsFormal::StatefulMultiMethodCegis.certificate_intact?(dir, result)
  end

  def run_cli(spec, raw: nil, args: nil)
    Dir.mktmpdir("w233_cli_") do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec)) unless raw == :missing_file
      command_args = args || [spec_path, out_dir]
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
      report_path = File.join(out_dir, "stateful_multi_method_cegis_result.json")
      duplicate_path = File.join(out_dir, "result.json")
      report = File.file?(report_path) ? JSON.parse(File.read(report_path, encoding: "UTF-8")) : nil
      duplicate = File.file?(duplicate_path) ? JSON.parse(File.read(duplicate_path, encoding: "UTF-8")) : nil
      yield status.exitstatus, report, duplicate, out, err, out_dir
    end
  end

  def test_scenario_1_cegis_length3_sequence_separates_available_vs_total_balance
    Dir.mktmpdir("w233_s1_") do |dir|
      result = RailsFormal::StatefulMultiMethodCegis.analyze(
        { "scenario" => "cegis_length3_sequence_separates_available_vs_total_balance" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_nil result["reason"]

      assert_equal [4, 2, 1], result.dig("cegis", "survivor_counts")
      assert_equal ["available_balance_zero_close"], result.dig("cegis", "surviving_candidates")
      assert_equal 2, result.dig("cegis", "rounds_executed")
      assert_equal false, result.dig("cegis", "normative_approved")
      assert_equal true, result.dig("cegis", "length1_indistinguishable_from_100_0", "all_length1_agree")
      assert_equal true, result.dig("cegis", "length1_indistinguishable_from_0_0", "all_length1_agree")

      rounds = result.dig("cegis", "rounds")
      assert_equal 2, rounds.length
      assert rounds.all? { |r| r["sequence_length"] == 3 && r["strictly_shrunk"] == true }

      assert_live_active_record_wal(result)
      assert_proved_certificate(dir, result, "concreteCegisLength3SeparatesAvailableVsTotal")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_scenario_2_stateful_valid_workflow_invariant_preserved
    Dir.mktmpdir("w233_s2_") do |dir|
      result = RailsFormal::StatefulMultiMethodCegis.analyze(
        { "scenario" => "stateful_valid_workflow_invariant_preserved" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_nil result["reason"]

      assert_equal true, result.dig("workflow", "accepted")
      assert_equal true, result.dig("workflow", "invariant_preserved_every_step")
      assert_equal 5, result.dig("workflow", "events_persisted")
      assert_equal({ "balance" => 0, "reserved" => 0, "status" => "closed" },
                   result.dig("workflow", "final_state"))
      assert_equal true, result.dig("workflow", "capture_on_closed_rejected")

      assert_live_active_record_wal(result)
      assert_proved_certificate(dir, result, "concreteStatefulValidWorkflowInvariantPreserved")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_scenario_3_buggy_capture_after_cancel_counterexample
    Dir.mktmpdir("w233_s3_") do |dir|
      result = RailsFormal::StatefulMultiMethodCegis.analyze(
        { "scenario" => "buggy_capture_after_cancel_counterexample" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal "refuted", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("counterexample_reproduced")

      assert_equal 4, result.dig("counterexample", "sequence_length")
      assert_equal false, result.dig("counterexample", "sound_ar_result", "accepted")
      assert_nil result.dig("counterexample", "sound_ar_result", "observed")
      assert_equal true, result.dig("counterexample", "buggy_ar_result", "accepted")
      assert_equal({ "balance" => 40, "reserved" => 0, "status" => "active" },
                   result.dig("counterexample", "buggy_ar_result", "observed"))

      assert_live_active_record_wal(result)
      assert_proved_certificate(dir, result, "concreteBuggyCaptureAfterCancelCounterexample")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_scenario_4_buggy_overdraw_reserved_funds_counterexample
    Dir.mktmpdir("w233_s4_") do |dir|
      result = RailsFormal::StatefulMultiMethodCegis.analyze(
        { "scenario" => "buggy_overdraw_reserved_funds_counterexample" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal "refuted", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("counterexample_reproduced")
      assert_equal true, result.fetch("invariant_violated")

      assert_equal 3, result.dig("counterexample", "sequence_length")
      assert_equal false, result.dig("counterexample", "sound_ar_result", "accepted")
      assert_equal true, result.dig("counterexample", "buggy_ar_result", "accepted")
      assert_equal 50, result.dig("counterexample", "observed_buggy_balance")
      assert_equal 60, result.dig("counterexample", "observed_buggy_reserved")

      assert_live_active_record_wal(result)
      assert_proved_certificate(dir, result, "concreteBuggyOverdrawReservedFundsCounterexample")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_scenario_5_cegis_budget_exhausted_and_opaque_callback_fail_closed
    Dir.mktmpdir("w233_s5_") do |dir|
      result = RailsFormal::StatefulMultiMethodCegis.analyze(
        { "scenario" => "cegis_budget_exhausted_and_opaque_callback_fail_closed" }, dir
      )
      assert_equal "unknown", result.fetch("status"), result.inspect
      assert_equal "unknown", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("fail_closed")

      assert_equal 0, result.dig("budget_exhaustion", "budget_remaining")
      assert_operator result.dig("budget_exhaustion", "survivor_count").to_i, :>=, 2
      assert_equal "unknown", result.dig("budget_exhaustion", "status")
      assert_equal false, result.dig("budget_exhaustion", "normative_approved")

      assert_equal %w[after_commit_webhook net_http_call],
                   result.dig("opaque_external_callback", "callbacks_detected")
      assert_equal false, result.dig("opaque_external_callback", "executed")
      assert_equal false, result.dig("opaque_external_callback", "approved")
      assert_equal "unknown", result.dig("opaque_external_callback", "status")

      assert_live_active_record_wal(result)
      assert_proved_certificate(dir, result, "concreteCegisBudgetExhaustedAndOpaqueCallbackFailClosed")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_tampered_lean_certificate_rejected
    Dir.mktmpdir("w233_tamper_") do |dir|
      result = RailsFormal::StatefulMultiMethodCegis.analyze(
        { "scenario" => "cegis_length3_sequence_separates_available_vs_total_balance" }, dir
      )
      concrete = "concreteCegisLength3SeparatesAvailableVsTotal"
      expected = RailsFormal::StatefulMultiMethodCegis::LEAN_THEOREMS + [concrete]
      filename = result.dig("certificate", "file")
      cert_path = File.join(dir, filename)
      source = File.read(cert_path, encoding: "UTF-8")

      baseline = RailsFormal::StatefulMultiMethodCegis.verify_certificate(
        dir, "baseline.lean", source, expected_theorems: expected
      )
      assert_equal "proved", baseline.fetch("status"), baseline.inspect

      with_sorry = source.sub(
        "theorem #{concrete} :",
        "theorem tamperedSorry : False := by sorry\n\ntheorem #{concrete} :"
      )
      refute_equal source, with_sorry
      rejected_sorry = RailsFormal::StatefulMultiMethodCegis.verify_certificate(
        dir, "tampered_sorry.lean", with_sorry, expected_theorems: expected
      )
      assert_equal "unknown", rejected_sorry.fetch("status")
      assert_equal "forbidden_proof_token", rejected_sorry.fetch("reason")

      false_stmt = source.sub(
        "standardCandidates.length = 4",
        "standardCandidates.length = 99"
      )
      refute_equal source, false_stmt
      rejected_false = RailsFormal::StatefulMultiMethodCegis.verify_certificate(
        dir, "tampered_false.lean", false_stmt, expected_theorems: expected
      )
      assert_equal "unknown", rejected_false.fetch("status")

      missing_thm = RailsFormal::StatefulMultiMethodCegis.verify_certificate(
        dir, "missing_thm.lean", source.sub("theorem #{concrete}", "def #{concrete}Renamed"),
        expected_theorems: expected
      )
      assert_equal "unknown", missing_thm.fetch("status")
      assert_equal "missing_expected_theorem", missing_thm.fetch("reason")

      bad_sha = RailsFormal::StatefulMultiMethodCegis.verify_certificate_file(
        dir, filename, expected_sha256: "0" * 64, expected_theorems: expected
      )
      assert_equal "unknown", bad_sha.fetch("status")
      assert_equal "certificate_sha256_mismatch", bad_sha.fetch("reason")

      assert_equal true, RailsFormal::StatefulMultiMethodCegis.certificate_intact?(dir, result)
      File.open(cert_path, "ab") { |f| f.write("\n-- tampered\n") }
      assert_equal false, RailsFormal::StatefulMultiMethodCegis.certificate_intact?(dir, result)
    end
  end

  def test_redaction_strips_user_home_paths_and_pii
    dirty = {
      "win" => 'C:\Users\alice\project\file.rb',
      "win_slash" => "C:/Us" + "ers/bob/AppData/Local/Temp/db.sqlite3",
      "mac" => "/Us" + "ers/charlie/work/test.rb",
      "linux" => "/home/dave/app/main.rb",
      "email" => "user@example.com",
      "token" => "Bearer secret_tok_12345"
    }
    clean = RailsFormal::StatefulMultiMethodCegis.sanitize_value(dirty)
    assert_no_user_home_paths(clean)
    serialized = JSON.generate(clean)
    refute_includes serialized, "user@example.com"
    refute_includes serialized, "secret_tok_12345"
  end

  def test_cli_exit_codes_0_1_2
    run_cli({ "scenario" => "cegis_length3_sequence_separates_available_vs_total_balance" }) do |code, report, duplicate, out, err, out_dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal report, duplicate
      assert_equal "checked", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert File.file?(File.join(out_dir, RailsFormal::StatefulMultiMethodCegis::CERT_FILENAME))
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli({ "scenario" => "stateful_valid_workflow_invariant_preserved" }) do |code, report, _dup, out, err, _dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal "checked", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli({ "scenario" => "buggy_capture_after_cancel_counterexample" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "refuted", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli({ "scenario" => "buggy_overdraw_reserved_funds_counterexample" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "refuted", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli({ "scenario" => "cegis_budget_exhausted_and_opaque_callback_fail_closed" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "unknown", report.fetch("status")
      assert_equal true, report.fetch("fail_closed")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli({ "scenario" => "unsupported_scenario" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "unknown", report.fetch("status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli(nil, args: []) do |code, report, _dup, _out, _err, _dir|
      assert_equal 2, code
      assert_nil report
    end

    run_cli(nil, raw: :missing_file) do |code, report, _dup, _out, _err, _dir|
      assert_equal 2, code
      assert_nil report
    end

    run_cli(nil, raw: "{bad json") do |code, report, _dup, _out, _err, _dir|
      assert_equal 2, code
      assert_nil report
    end

    run_cli(nil, raw: "[1, 2, 3]") do |code, report, _dup, _out, _err, _dir|
      assert_equal 2, code
      assert_nil report
    end
  end
end
