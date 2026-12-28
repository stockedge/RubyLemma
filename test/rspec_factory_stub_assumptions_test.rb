# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/rspec_factory_stub_assumptions"

class RspecFactoryStubAssumptionsTest < Minitest::Test
  TOOL = File.expand_path("../tools/rspec_factory_stub_assumptions.rb", __dir__)

  ALWAYS_UNKNOWN_KEYS = %w[
    any_instance_of_stubs
    receive_message_chain_stubs
    dynamic_runtime_stubbing
    unverified_external_collaborators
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
    assert_equal true, document.dig("honest_boundaries", "user_paths_redacted")
    assert_equal false, document.fetch("normative_approved")
    assert_equal false, document.dig("honest_boundaries", "normative_approved")
    assert_equal "not_run", document.fetch("human_understanding_evaluation")
    assert_equal "not_run", document.dig("honest_boundaries", "human_understanding_evaluation")
  end

  def assert_no_user_home_paths_or_pii(document)
    serialized = JSON.generate(document)
    USER_HOME_PATTERNS.each do |pattern|
      refute_match pattern, serialized, "report JSON leaked user-home path matching #{pattern.inspect}"
    end
    refute_match(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, serialized, "report JSON leaked email")
    refute_match(/Bearer\s+(?!<redacted-token>)[A-Za-z0-9._-]+/i, serialized, "report JSON leaked bearer token")
  end

  def assert_proved_certificate(dir, result, concrete_theorem)
    cert = result.fetch("certificate")
    assert_equal "proved", cert.fetch("status"), result.inspect
    assert_equal concrete_theorem, cert["concrete_theorem"]
    assert_equal RailsFormal::RspecFactoryStubAssumptions::LEAN_MODULE, cert["lean_module"]
    filename = cert.fetch("file")
    path = File.join(dir, filename)
    assert File.file?(path), "missing certificate file #{path}"
    source = File.read(path, encoding: "UTF-8")
    assert source.ascii_only?, "certificate must be pure ASCII"
    assert_includes source, "import Rails.RspecFactoryStubAssumptions"
    assert_includes source, "theorem #{concrete_theorem}"
    refute_match(/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/, source)
    assert_equal true, RailsFormal::RspecFactoryStubAssumptions.certificate_intact?(dir, result)
  end

  def run_cli(spec, raw: nil, args: nil)
    Dir.mktmpdir("w237_cli_") do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec)) unless raw == :missing_file
      command_args = args || [spec_path, out_dir]
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
      report_path = File.join(out_dir, "rspec_factory_stub_assumptions_result.json")
      duplicate_path = File.join(out_dir, "result.json")
      report = File.file?(report_path) ? JSON.parse(File.read(report_path, encoding: "UTF-8")) : nil
      duplicate = File.file?(duplicate_path) ? JSON.parse(File.read(duplicate_path, encoding: "UTF-8")) : nil
      yield status.exitstatus, report, duplicate, out, err, out_dir
    end
  end

  def test_scenario_1_factory_traits_and_let_bang_extraction
    Dir.mktmpdir("w237_s1_") do |dir|
      result = RailsFormal::RspecFactoryStubAssumptions.analyze(
        { "scenario" => "factory_traits_and_let_bang_extraction" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_nil result["reason"]

      assert_equal "extracted", result.dig("ast", "status")
      assert_equal %w[vip suspended high_limit], result.dig("ast", "factories", "account", "traits").keys
      assert_equal 3, result.dig("ast", "let_declarations").length
      assert_equal 2, result.dig("ast", "let_declarations").count { |d| d["eager"] == true }

      fv = result.fetch("factory_verification")
      assert_equal "wal", fv["journal_mode"]
      assert_equal 2, fv["pre_example_let_bang_count"]
      assert_equal 3, fv["post_lazy_let_count"]
      assert_equal "vip", fv.dig("vip_account_observed", "tier")
      assert_equal "active", fv.dig("vip_account_observed", "status")
      assert_equal 500, fv.dig("vip_account_observed", "balance")
      assert_equal 5000, fv.dig("vip_account_observed", "credit_limit")
      assert_equal "suspended", fv.dig("suspended_high_limit_observed", "status")
      assert_equal 20000, fv.dig("suspended_high_limit_observed", "credit_limit")
      assert_equal true, fv["ast_matches_runtime"]
      assert_equal true, fv["let_bang_verified"]
      assert_equal true, fv["sqlite_wal_cleaned_up"]

      assert_equal 0, result.dig("rspec", "exit_code")
      assert_equal 1, result.dig("rspec", "passed_count")
      assert_equal 0, result.dig("rspec", "failed_count")
      assert_match(/\A3\.13\./, result.dig("runtime", "rspec_core_version").to_s)
      assert_match(/\A2\./, result.dig("runtime", "prism_version").to_s)
      assert_match(/\A8\.0\./, result.dig("runtime", "active_record_version").to_s)
      assert_match(/\A2\./, result.dig("runtime", "sqlite3_version").to_s)

      assert_proved_certificate(dir, result, "concreteFactoryTraitsAndLetBangExtraction")
      assert_honest_boundaries(result)
      assert_no_user_home_paths_or_pii(result)
    end
  end

  def test_scenario_2_bounded_stub_extracted_as_explicit_assumption
    Dir.mktmpdir("w237_s2_") do |dir|
      result = RailsFormal::RspecFactoryStubAssumptions.analyze(
        { "scenario" => "bounded_stub_extracted_as_explicit_assumption" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("unconditional_proved")
      assert_equal true, result.fetch("conditional_on_assumptions")
      assert_equal 1, result.fetch("assumptions_count")

      assumptions = result.fetch("assumptions")
      assert_equal 1, assumptions.length
      stub = assumptions.first
      assert_equal "fx_client", stub["collaborator"]
      assert_equal "rate_for", stub["method"]
      assert_equal "eq", stub.dig("arg_pred", "kind")
      assert_equal "jpy", stub.dig("arg_pred", "value")
      assert_equal 150, stub["return_value"]
      assert_equal "AssumedContract -> Property", stub["formal_form"]
      assert_equal false, stub["unconditional_proved"]

      assert_equal 0, result.dig("rspec", "exit_code")
      assert_equal 1, result.dig("rspec", "passed_count")
      assert_equal 0, result.dig("rspec", "failed_count")
      assert_equal 150, result.dig("stub_verification", "observed_rate")
      assert_equal 1500, result.dig("stub_verification", "observed_total")

      assert_proved_certificate(dir, result, "concreteBoundedStubExtractedAsExplicitAssumption")
      assert_honest_boundaries(result)
      assert_no_user_home_paths_or_pii(result)
    end
  end

  def test_scenario_3_stub_vs_real_collaborator_drift_counterexample
    Dir.mktmpdir("w237_s3_") do |dir|
      result = RailsFormal::RspecFactoryStubAssumptions.analyze(
        { "scenario" => "stub_vs_real_collaborator_drift_counterexample" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal "refuted", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("counterexample_reproduced")
      assert_equal false, result.fetch("unconditional_proved")

      assert_equal 1, result.dig("rspec", "exit_code")
      assert_equal 1, result.dig("rspec", "passed_count")
      assert_equal 1, result.dig("rspec", "failed_count")

      ce = result.fetch("stub_drift_counterexample")
      assert_equal 150, ce["stub_rate"]
      assert_equal 160, ce["real_rate"]
      assert_equal 1500, ce["stub_total"]
      assert_equal 1600, ce["real_total"]
      assert_equal true, ce["stub_example_passed"]
      assert_equal false, ce["real_example_passed"]
      assert_equal true, ce["reproduced"]

      assert_proved_certificate(dir, result, "concreteStubVsRealCollaboratorDriftCounterexample")
      assert_honest_boundaries(result)
      assert_no_user_home_paths_or_pii(result)
    end
  end

  def test_scenario_4_factory_trait_override_collision_counterexample
    Dir.mktmpdir("w237_s4_") do |dir|
      result = RailsFormal::RspecFactoryStubAssumptions.analyze(
        { "scenario" => "factory_trait_override_collision_counterexample" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal "refuted", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("counterexample_reproduced")

      assert_equal 1, result.dig("rspec", "exit_code")
      assert_equal 0, result.dig("rspec", "passed_count")
      assert_equal 1, result.dig("rspec", "failed_count")

      ce = result.fetch("trait_override_collision_counterexample")
      assert_equal "wal", ce["journal_mode"]
      assert_equal "balance", ce["attribute"]
      assert_equal "vip", ce["trait"]
      assert_equal 1000, ce["trait_value"]
      assert_equal 500, ce["override_value"]
      assert_equal 500, ce["observed_persisted_balance"]
      assert_equal 1000, ce["expected_trait_balance"]
      assert_equal true, ce["sqlite_wal_cleaned_up"]
      assert_equal true, ce["reproduced"]

      assert_proved_certificate(dir, result, "concreteFactoryTraitOverrideCollisionCounterexample")
      assert_honest_boundaries(result)
      assert_no_user_home_paths_or_pii(result)
    end
  end

  def test_scenario_5_any_instance_and_message_chain_fail_closed
    Dir.mktmpdir("w237_s5_") do |dir|
      result = RailsFormal::RspecFactoryStubAssumptions.analyze(
        { "scenario" => "any_instance_and_message_chain_fail_closed" }, dir
      )
      assert_equal "unknown", result.fetch("status"), result.inspect
      assert_equal "unknown", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("fail_closed")
      assert_equal false, result.fetch("unconditional_proved")

      det = result.fetch("unsafe_stub_detection")
      assert_equal true, det["allow_any_instance_of_detected"]
      assert_equal true, det["receive_message_chain_detected"]
      assert_equal true, det["dynamic_runtime_stub_detected"]
      assert_equal false, det["unsafe_spec_executed"]
      assert_equal "unknown", det["status"]

      assert_proved_certificate(dir, result, "concreteAnyInstanceAndMessageChainFailClosed")
      assert_honest_boundaries(result)
      assert_no_user_home_paths_or_pii(result)
    end
  end

  def test_tampered_lean_certificate_rejected
    Dir.mktmpdir("w237_tamper_") do |dir|
      result = RailsFormal::RspecFactoryStubAssumptions.analyze(
        { "scenario" => "bounded_stub_extracted_as_explicit_assumption" }, dir
      )
      concrete = "concreteBoundedStubExtractedAsExplicitAssumption"
      filename = result.dig("certificate", "file")
      cert_path = File.join(dir, filename)
      source = File.read(cert_path, encoding: "UTF-8")

      baseline = RailsFormal::RspecFactoryStubAssumptions.verify_certificate(
        dir, "baseline.lean", source, expected_theorems: [concrete]
      )
      assert_equal "proved", baseline.fetch("status"), baseline.inspect

      with_sorry = source.sub(
        "theorem #{concrete} :",
        "theorem tamperedSorry : False := by sorry\n\ntheorem #{concrete} :"
      )
      rejected_sorry = RailsFormal::RspecFactoryStubAssumptions.verify_certificate(
        dir, "tampered_sorry.lean", with_sorry, expected_theorems: [concrete]
      )
      assert_equal "unknown", rejected_sorry.fetch("status")
      assert_equal "forbidden_proof_token", rejected_sorry.fetch("reason")

      false_stmt = source.sub("some 1500", "some 9999")
      refute_equal source, false_stmt
      rejected_false = RailsFormal::RspecFactoryStubAssumptions.verify_certificate(
        dir, "tampered_false.lean", false_stmt, expected_theorems: [concrete]
      )
      assert_equal "unknown", rejected_false.fetch("status")

      missing_import = source.sub("import Rails.RspecFactoryStubAssumptions", "import Std")
      rejected_import = RailsFormal::RspecFactoryStubAssumptions.verify_certificate(
        dir, "missing_import.lean", missing_import, expected_theorems: [concrete]
      )
      assert_equal "unknown", rejected_import.fetch("status")
      assert_equal "missing_expected_import", rejected_import.fetch("reason")

      missing_thm = RailsFormal::RspecFactoryStubAssumptions.verify_certificate(
        dir, "missing_thm.lean", source.sub("theorem #{concrete}", "def #{concrete}Renamed"),
        expected_theorems: [concrete]
      )
      assert_equal "unknown", missing_thm.fetch("status")
      assert_equal "missing_expected_theorem", missing_thm.fetch("reason")

      bad_sha = RailsFormal::RspecFactoryStubAssumptions.verify_certificate_file(
        dir, filename, expected_sha256: "0" * 64, expected_theorems: [concrete]
      )
      assert_equal "unknown", bad_sha.fetch("status")
      assert_equal "certificate_sha256_mismatch", bad_sha.fetch("reason")

      assert_equal true, RailsFormal::RspecFactoryStubAssumptions.certificate_intact?(dir, result)
      File.open(cert_path, "ab") { |f| f.write("\n-- tampered\n") }
      assert_equal false, RailsFormal::RspecFactoryStubAssumptions.certificate_intact?(dir, result)
    end
  end

  def test_redaction_strips_user_home_paths_and_pii
    dirty = {
      "win" => 'C:\Users\alice\project\spec\accounts_spec.rb',
      "win_slash" => "C:/Us" + "ers/bob/AppData/Local/Temp/accounts.sqlite3",
      "mac" => "/Us" + "ers/charlie/work/accounts_spec.rb",
      "linux" => "/home/dave/app/accounts_spec.rb",
      "email" => "owner@example.com",
      "auth" => "Bearer secretToken12345"
    }
    clean = RailsFormal::RspecFactoryStubAssumptions.sanitize_value(dirty)
    assert_no_user_home_paths_or_pii(clean)
    refute_includes JSON.generate(clean), "owner@example.com"
    refute_includes JSON.generate(clean), "secretToken12345"
  end

  def test_cli_exit_codes_0_1_2
    run_cli({ "scenario" => "factory_traits_and_let_bang_extraction" }) do |code, report, dup, out, err, out_dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal report, dup
      assert_equal "checked", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert File.file?(File.join(out_dir, RailsFormal::RspecFactoryStubAssumptions::CERT_FILENAME))
      assert_honest_boundaries(report)
      assert_no_user_home_paths_or_pii(report)
    end

    run_cli({ "scenario" => "bounded_stub_extracted_as_explicit_assumption" }) do |code, report, _dup, out, err, _dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal "checked", report.fetch("status")
      assert_equal false, report.fetch("unconditional_proved")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths_or_pii(report)
    end

    run_cli({ "scenario" => "stub_vs_real_collaborator_drift_counterexample" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "refuted", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths_or_pii(report)
    end

    run_cli({ "scenario" => "factory_trait_override_collision_counterexample" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "refuted", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths_or_pii(report)
    end

    run_cli({ "scenario" => "any_instance_and_message_chain_fail_closed" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "unknown", report.fetch("status")
      assert_equal true, report.fetch("fail_closed")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths_or_pii(report)
    end

    run_cli({ "scenario" => "unsupported_scenario" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "unknown", report.fetch("status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths_or_pii(report)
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
