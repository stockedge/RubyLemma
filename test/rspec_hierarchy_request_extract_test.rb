# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/rspec_hierarchy_request_extract"

class RspecHierarchyRequestExtractTest < Minitest::Test
  TOOL = File.expand_path("../tools/rspec_hierarchy_request_extract.rb", __dir__)

  ALWAYS_UNKNOWN_KEYS = %w[
    dynamic_shared_examples_metaprogramming
    runtime_generated_it_loops
    arbitrary_external_rack_middleware
    open_world_rails_callbacks_and_monkey_patching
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
    assert_equal RailsFormal::RspecHierarchyRequestExtract::LEAN_MODULE, cert["lean_module"]
    filename = cert.fetch("file")
    path = File.join(dir, filename)
    assert File.file?(path), "missing certificate file #{path}"
    source = File.read(path, encoding: "UTF-8")
    assert source.ascii_only?, "certificate must be pure ASCII"
    assert_includes source, "import Rails.RspecHierarchyRequestExtract"
    assert_includes source, "theorem #{concrete_theorem}"
    refute_match(/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/, source)
    assert_equal true, RailsFormal::RspecHierarchyRequestExtract.certificate_intact?(dir, result)
  end

  def run_cli(spec, raw: nil, args: nil)
    Dir.mktmpdir("w232_cli_") do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec)) unless raw == :missing_file
      command_args = args || [spec_path, out_dir]
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
      report_path = File.join(out_dir, "rspec_hierarchy_request_extract_result.json")
      duplicate_path = File.join(out_dir, "result.json")
      report = File.file?(report_path) ? JSON.parse(File.read(report_path, encoding: "UTF-8")) : nil
      duplicate = File.file?(duplicate_path) ? JSON.parse(File.read(duplicate_path, encoding: "UTF-8")) : nil
      yield status.exitstatus, report, duplicate, out, err, out_dir
    end
  end

  def test_scenario_1_rspec_shared_examples_subject_before_hooks
    Dir.mktmpdir("w232_s1_") do |dir|
      result = RailsFormal::RspecHierarchyRequestExtract.analyze(
        { "scenario" => "rspec_shared_examples_subject_before_hooks" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_nil result["reason"]

      assert_equal "extracted", result.dig("ast", "status")
      assert_equal ["expected_total"], result.dig("ast", "shared_examples", "pricing_tier", "params")
      assert_equal 2, result.fetch("shared_examples_expanded_count")
      assert_equal 4, result.dig("correspondence", "ast_count")
      assert_equal 4, result.dig("correspondence", "trace_count")
      assert_equal true, result.dig("correspondence", "strict_one_to_one")

      assert_equal 0, result.dig("rspec", "exit_code")
      assert_equal 4, result.dig("rspec", "passed_count")
      assert_equal 0, result.dig("rspec", "failed_count")
      assert_match(/\A3\.13\./, result.dig("runtime", "rspec_core_version").to_s)
      assert_match(/\A2\./, result.dig("runtime", "prism_version").to_s)

      assert_equal true, result.dig("hook_order", "verified")
      assert_equal %w[
        outer_before_1 outer_before_2 inner_before_1
        example_override inner_after_1 outer_after_2 outer_after_1
      ], result.dig("hook_order", "observed_first_example_trace")
      assert_equal true, result.fetch("override_verified")

      assert_proved_certificate(dir, result, "concreteRspecHierarchySharedExamplesHooks")
      assert_honest_boundaries(result)
      assert_no_user_home_paths_or_pii(result)
    end
  end

  def test_scenario_2_rails_request_spec_status_json_db_change
    Dir.mktmpdir("w232_s2_") do |dir|
      result = RailsFormal::RspecHierarchyRequestExtract.analyze(
        { "scenario" => "rails_request_spec_status_json_db_change" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_nil result["reason"]

      assert_equal 0, result.dig("rspec", "exit_code")
      assert_equal 3, result.dig("rspec", "passed_count")
      assert_equal 0, result.dig("rspec", "failed_count")
      assert_equal true, result.dig("correspondence", "strict_one_to_one")

      assert_equal "wal", result.dig("rails_request_verification", "journal_mode")
      assert_equal true, result.dig("rails_request_verification", "verified")
      assert_equal true, result.dig("rails_request_verification", "sqlite_wal_cleaned_up")
      assert_match(/\A8\.0\./, result.dig("runtime", "active_record_version").to_s)
      assert_match(/\A8\.0\./, result.dig("runtime", "action_pack_version").to_s)
      assert_match(/\A2\./, result.dig("runtime", "sqlite3_version").to_s)

      obs = result.dig("rails_request_verification", "observations")
      assert_equal [201, 403, 422], obs.map { |r| r["http_status"] }
      assert_equal [1, 0, 0], obs.map { |r| r["db_delta"] }

      assert_proved_certificate(dir, result, "concreteRailsRequestSpecStatusJsonDbChange")
      assert_honest_boundaries(result)
      assert_no_user_home_paths_or_pii(result)
    end
  end

  def test_scenario_3_rspec_before_hook_mutation_counterexample
    Dir.mktmpdir("w232_s3_") do |dir|
      result = RailsFormal::RspecHierarchyRequestExtract.analyze(
        { "scenario" => "rspec_before_hook_mutation_counterexample" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal "refuted", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("counterexample_reproduced")

      assert_equal 1, result.dig("rspec", "exit_code")
      assert_equal 1, result.dig("rspec", "passed_count")
      assert_equal 1, result.dig("rspec", "failed_count")

      ce = result.fetch("hook_mutation_counterexample")
      assert_equal 300, ce["correct_amount"]
      assert_equal 250, ce["buggy_amount"]
      assert_equal %w[set_base_100 apply_double_x2 add_bonus_50], ce["buggy_trace"]
      assert_equal true, ce["reproduced"]

      assert_proved_certificate(dir, result, "concreteRspecBeforeHookMutationCounterexample")
      assert_honest_boundaries(result)
      assert_no_user_home_paths_or_pii(result)
    end
  end

  def test_scenario_4_rails_request_auth_bypass_counterexample
    Dir.mktmpdir("w232_s4_") do |dir|
      result = RailsFormal::RspecHierarchyRequestExtract.analyze(
        { "scenario" => "rails_request_auth_bypass_counterexample" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal "refuted", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("counterexample_reproduced")

      assert_equal 1, result.dig("rspec", "exit_code")
      assert_equal 1, result.dig("rspec", "failed_count")

      ce = result.fetch("auth_bypass_counterexample")
      assert_equal "wal", ce["journal_mode"]
      assert_equal 403, ce["expected_http_status"]
      assert_equal 200, ce["observed_http_status"]
      assert_equal 0, ce["expected_db_delta"]
      assert_equal 1, ce["observed_db_delta"]
      assert_equal true, ce["sqlite_wal_cleaned_up"]
      assert_equal true, ce["reproduced"]

      assert_proved_certificate(dir, result, "concreteRailsRequestAuthBypassCounterexample")
      assert_honest_boundaries(result)
      assert_no_user_home_paths_or_pii(result)
    end
  end

  def test_scenario_5_rspec_dynamic_shared_examples_fail_closed
    Dir.mktmpdir("w232_s5_") do |dir|
      result = RailsFormal::RspecHierarchyRequestExtract.analyze(
        { "scenario" => "rspec_dynamic_shared_examples_fail_closed" }, dir
      )
      assert_equal "unknown", result.fetch("status"), result.inspect
      assert_equal "unknown", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("fail_closed")

      det = result.fetch("dynamic_detection")
      assert_equal true, det["dynamic_include_examples_detected"]
      assert_equal true, det["runtime_it_loop_detected"]
      assert_equal true, det["external_rack_middleware_detected"]
      assert_equal false, det["dynamic_spec_executed"]
      assert_equal "unknown", det["status"]

      assert_proved_certificate(dir, result, "concreteRspecDynamicSharedExamplesFailClosed")
      assert_honest_boundaries(result)
      assert_no_user_home_paths_or_pii(result)
    end
  end

  def test_tampered_lean_certificate_rejected
    Dir.mktmpdir("w232_tamper_") do |dir|
      result = RailsFormal::RspecHierarchyRequestExtract.analyze(
        { "scenario" => "rspec_shared_examples_subject_before_hooks" }, dir
      )
      concrete = "concreteRspecHierarchySharedExamplesHooks"
      filename = result.dig("certificate", "file")
      cert_path = File.join(dir, filename)
      source = File.read(cert_path, encoding: "UTF-8")

      baseline = RailsFormal::RspecHierarchyRequestExtract.verify_certificate(
        dir, "baseline.lean", source, expected_theorems: [concrete]
      )
      assert_equal "proved", baseline.fetch("status"), baseline.inspect

      with_sorry = source.sub(
        "theorem #{concrete} :",
        "theorem tamperedSorry : False := by sorry\n\ntheorem #{concrete} :"
      )
      rejected_sorry = RailsFormal::RspecHierarchyRequestExtract.verify_certificate(
        dir, "tampered_sorry.lean", with_sorry, expected_theorems: [concrete]
      )
      assert_equal "unknown", rejected_sorry.fetch("status")
      assert_equal "forbidden_proof_token", rejected_sorry.fetch("reason")

      false_stmt = source.sub(
        "some (RspecVal.int 150)",
        "some (RspecVal.int 999)"
      )
      refute_equal source, false_stmt
      rejected_false = RailsFormal::RspecHierarchyRequestExtract.verify_certificate(
        dir, "tampered_false.lean", false_stmt, expected_theorems: [concrete]
      )
      assert_equal "unknown", rejected_false.fetch("status")

      missing_import = source.sub("import Rails.RspecHierarchyRequestExtract", "import Std")
      rejected_import = RailsFormal::RspecHierarchyRequestExtract.verify_certificate(
        dir, "missing_import.lean", missing_import, expected_theorems: [concrete]
      )
      assert_equal "unknown", rejected_import.fetch("status")
      assert_equal "missing_expected_import", rejected_import.fetch("reason")

      missing_thm = RailsFormal::RspecHierarchyRequestExtract.verify_certificate(
        dir, "missing_thm.lean", source.sub("theorem #{concrete}", "def #{concrete}Renamed"),
        expected_theorems: [concrete]
      )
      assert_equal "unknown", missing_thm.fetch("status")
      assert_equal "missing_expected_theorem", missing_thm.fetch("reason")

      bad_sha = RailsFormal::RspecHierarchyRequestExtract.verify_certificate_file(
        dir, filename, expected_sha256: "0" * 64, expected_theorems: [concrete]
      )
      assert_equal "unknown", bad_sha.fetch("status")
      assert_equal "certificate_sha256_mismatch", bad_sha.fetch("reason")

      assert_equal true, RailsFormal::RspecHierarchyRequestExtract.certificate_intact?(dir, result)
      File.open(cert_path, "ab") { |f| f.write("\n-- tampered\n") }
      assert_equal false, RailsFormal::RspecHierarchyRequestExtract.certificate_intact?(dir, result)
    end
  end

  def test_redaction_strips_user_home_paths_and_pii
    dirty = {
      "win" => 'C:\Users\alice\project\spec\orders_spec.rb',
      "win_slash" => "C:/Us" + "ers/bob/AppData/Local/Temp/orders.sqlite3",
      "mac" => "/Us" + "ers/charlie/work/orders_spec.rb",
      "linux" => "/home/dave/app/orders_spec.rb",
      "email" => "owner@example.com",
      "auth" => "Bearer secretToken12345"
    }
    clean = RailsFormal::RspecHierarchyRequestExtract.sanitize_value(dirty)
    assert_no_user_home_paths_or_pii(clean)
    refute_includes JSON.generate(clean), "owner@example.com"
    refute_includes JSON.generate(clean), "secretToken12345"
  end

  def test_cli_exit_codes_0_1_2
    run_cli({ "scenario" => "rspec_shared_examples_subject_before_hooks" }) do |code, report, dup, out, err, out_dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal report, dup
      assert_equal "checked", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert File.file?(File.join(out_dir, RailsFormal::RspecHierarchyRequestExtract::CERT_FILENAME))
      assert_honest_boundaries(report)
      assert_no_user_home_paths_or_pii(report)
    end

    run_cli({ "scenario" => "rails_request_spec_status_json_db_change" }) do |code, report, _dup, out, err, _dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal "checked", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths_or_pii(report)
    end

    run_cli({ "scenario" => "rspec_before_hook_mutation_counterexample" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "refuted", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths_or_pii(report)
    end

    run_cli({ "scenario" => "rails_request_auth_bypass_counterexample" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "refuted", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths_or_pii(report)
    end

    run_cli({ "scenario" => "rspec_dynamic_shared_examples_fail_closed" }) do |code, report, _dup, out, err, _dir|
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
