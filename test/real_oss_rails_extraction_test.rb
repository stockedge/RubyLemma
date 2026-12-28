# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"
require_relative "../lib/rails_formal/real_oss_rails_extraction"

class RealOssRailsExtractionTest < Minitest::Test
  MOD = RailsFormal::RealOssRailsExtraction
  TOOL = File.expand_path("../tools/real_oss_rails_extraction.rb", __dir__)

  def assert_honest_boundaries_and_provenance(report)
    assert_equal "ankane/blazer", report["upstream_repo"]
    assert_equal "MIT", report["upstream_spdx_license"]
    assert_equal MOD::PINNED_SHA, report["pinned_commit_sha"]
    assert_equal MOD::PINNED_SHA, report["verified_commit_sha"]
    assert_equal "2.1.0", report["prism_version"]
    assert_equal false, report["sql_text_stored"]
    assert_equal false, report["source_code_stored"]
    assert_equal "not_run", report["human_understanding_evaluation"]
    assert_equal false, report["normative_approved"]
    assert_equal "unknown", report["arbitrary_unseen_oss_rails_app_without_spec"]
    assert_equal "not_run", report.dig("unknowns", "human_understanding_evaluation")
    assert_equal false, report.dig("unknowns", "normative_approved")
    assert_equal "unknown", report.dig("unknowns", "arbitrary_unseen_oss_rails_app_without_spec")
    assert_match(/\A[0-9a-f]{64}\z/, report["extraction_manifest_sha256"])

    # Ensure zero user-home or personal local filesystem paths leak into JSON.
    json_text = JSON.generate(report)
    refute_match(/[A-Za-z]:\\Users\\/i, json_text)
    refute_match(%r{[A-Za-z]:/Users/}i, json_text)
    refute_includes json_text, Dir.home
    refute_includes json_text, Dir.home.tr("\\", "/")
    refute_match(/\bSELECT\s+\*\s+FROM\b/i, json_text)
  end

  def run_cli(spec, raw: nil)
    Dir.mktmpdir do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec))
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, spec_path, out_dir)
      report_path = File.join(out_dir, "report.json")
      report = File.file?(report_path) ? JSON.parse(File.binread(report_path)) : nil
      lean_path = File.join(out_dir, "real_oss_rails_extraction.lean")
      yield status.exitstatus, report, lean_path, out, err, out_dir
    end
  end

  def test_all_five_scenarios_against_pinned_ephemeral_blazer_clone
    captured_clone_dir = nil

    MOD.with_ephemeral_blazer_clone do |repo_dir|
      captured_clone_dir = repo_dir
      assert Dir.exist?(repo_dir), "ephemeral clone dir should exist inside block"
      assert_equal MOD::PINNED_SHA, MOD.verify_pinned_head!(repo_dir)

      # 1. Real Blazer models Prism extraction -> checked + proved + CLI exit 0
      run_cli({ "scenario" => "real_blazer_models_prism_extraction", "repo_dir" => repo_dir }) do |code, report, lean_path, out, err, _out_dir|
        assert_equal 0, code, out + err
        assert report, "report.json missing"
        assert_equal "checked", report["status"], report.inspect
        assert_equal true, report["checked"]
        assert_equal false, report["refuted"]
        assert_equal false, report["fail_closed"]
        assert_nil report["fail_closed_reason"]
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        assert_honest_boundaries_and_provenance(report)

        summary = report["extraction_summary"]
        assert_equal 9, summary["model_files"]
        assert_equal 5, summary["controller_files"]
        assert_equal true, summary["all_files_parsed_ok"]
        assert_operator summary["validates_calls"], :>, 0
        assert_equal 6, summary["validates_calls"]
        assert_equal 6, summary["presence_validations"]
        assert_equal 9, summary["belongs_to_associations"]
        assert_equal 6, summary["has_many_associations"]
        assert_equal 2, summary["scopes"]

        model_paths = report["models_extracted"].map { |m| m["rel_path"] }
        assert_includes model_paths, "app/models/blazer/query.rb"
        assert_includes model_paths, "app/models/blazer/check.rb"
        assert_includes model_paths, "app/models/blazer/dashboard.rb"
        assert_includes model_paths, "app/models/blazer/dashboard_query.rb"
        assert_includes model_paths, "app/models/blazer/audit.rb"
        assert_includes model_paths, "app/models/blazer/upload.rb"

        probes = report["contract_probes"]
        assert_equal [true, false, true, false, true], probes.map { |p| p["accepted"] }

        lean = File.read(lean_path)
        assert_includes lean, "extracted_ar_validations_and_associations_sound"
        assert_includes lean, "concreteBlazerModelExtractionCounts"
        refute_includes lean, "sorry"
        refute_includes lean, "native_decide"
      end

      # 2. Real Blazer controllers before_action extraction -> checked + proved + CLI exit 0
      run_cli({ "scenario" => "real_blazer_controllers_before_action_extraction", "repo_dir" => repo_dir }) do |code, report, lean_path, out, err, _out_dir|
        assert_equal 0, code, out + err
        assert_equal "checked", report["status"], report.inspect
        assert_equal true, report["checked"]
        assert_equal false, report["refuted"]
        assert_equal false, report["fail_closed"]
        assert_nil report["fail_closed_reason"]
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        assert_equal true, report["base_controller_has_auth_hook"]
        assert_honest_boundaries_and_provenance(report)

        summary = report["extraction_summary"]
        assert_equal 5, summary["controller_files"]
        assert_equal 7, summary["before_action_hooks"]
        assert_equal 1, summary["skip_before_action_hooks"]

        ctrl_paths = report["controllers_extracted"].map { |c| c["rel_path"] }
        assert_includes ctrl_paths, "app/controllers/blazer/base_controller.rb"
        assert_includes ctrl_paths, "app/controllers/blazer/queries_controller.rb"
        assert_includes ctrl_paths, "app/controllers/blazer/checks_controller.rb"
        assert_includes ctrl_paths, "app/controllers/blazer/dashboards_controller.rb"
        assert_includes ctrl_paths, "app/controllers/blazer/uploads_controller.rb"

        lean = File.read(lean_path)
        assert_includes lean, "extracted_controller_before_action_guard_sound"
        assert_includes lean, "concreteControllerBeforeActionSound"
      end

      # 3. Read-only query policy check -> checked + proved + CLI exit 0
      run_cli({ "scenario" => "real_blazer_read_only_query_policy_check", "repo_dir" => repo_dir }) do |code, report, lean_path, out, err, _out_dir|
        assert_equal 0, code, out + err
        assert_equal "checked", report["status"], report.inspect
        assert_equal true, report["checked"]
        assert_equal false, report["refuted"]
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        assert_match(/\A[0-9a-f]{64}\z/, report["query_model_sha256"])
        assert_equal "lib/blazer/statement.rb", report.dig("statement_file_meta", "rel_path")
        assert_equal true, report.dig("statement_file_meta", "parse_success")
        assert_honest_boundaries_and_provenance(report)

        checks = report["read_only_policy_checks"]
        assert_equal 11, checks.size
        by_kind = checks.each_with_object({}) { |c, h| h[c["statement_kind"]] = c }
        assert_equal true, by_kind["select"]["allowed"]
        assert_equal true, by_kind["with_read"]["allowed"]
        assert_equal false, by_kind["insert"]["allowed"]
        assert_equal false, by_kind["update"]["allowed"]
        assert_equal false, by_kind["delete"]["allowed"]
        assert_equal false, by_kind["drop"]["allowed"]
        assert checks.all? { |c| c["final_write_count"] == 0 && c["write_count_preserved"] == true }

        lean = File.read(lean_path)
        assert_includes lean, "extracted_read_only_query_policy_preserves_db"
        assert_includes lean, "concreteReadOnlyPolicyPreservesDb"
      end

      # 4. Missing auth guard counterexample -> refuted + proved + CLI exit 1
      run_cli({ "scenario" => "real_oss_missing_auth_guard_counterexample", "repo_dir" => repo_dir }) do |code, report, lean_path, out, err, _out_dir|
        assert_equal 1, code, out + err
        assert_equal "refuted", report["status"], report.inspect
        assert_equal false, report["checked"]
        assert_equal true, report["refuted"]
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        assert_honest_boundaries_and_provenance(report)

        cx = report["missing_auth_counterexample"]
        assert_equal "Blazer::QueriesController", cx["controller"]
        assert_equal "run", cx["action"]
        assert_equal true, cx["action_present_in_upstream_controller"]
        assert_equal false, cx["authenticated"]
        assert_equal false, cx["guarded_allowed"]
        assert_equal true, cx["bypassed_allowed"]

        lean = File.read(lean_path)
        assert_includes lean, "extracted_missing_auth_guard_counterexample"
        assert_includes lean, "concreteMissingAuthCounterexample"
      end

      # 5. Dynamic metaprogramming fail-closed -> unknown + proved + CLI exit 1
      run_cli({ "scenario" => "real_oss_dynamic_metaprogramming_fail_closed", "repo_dir" => repo_dir }) do |code, report, lean_path, out, err, _out_dir|
        assert_equal 1, code, out + err
        assert_equal "unknown", report["status"], report.inspect
        assert_equal false, report["checked"]
        assert_equal false, report["refuted"]
        assert_equal true, report["fail_closed"]
        assert_equal "dynamic_metaprogramming_detected", report["fail_closed_reason"]
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        assert_honest_boundaries_and_provenance(report)

        sites = report["dynamic_metaprogramming_sites"]
        assert_operator sites.size, :>, 0
        send_site = sites.find { |s| s["rel_path"] == "app/controllers/blazer/base_controller.rb" && s["method"] == "send" }
        refute_nil send_site, "expected real send call in app/controllers/blazer/base_controller.rb"
        assert_operator send_site["line"], :>, 0

        lean = File.read(lean_path)
        assert_includes lean, "dynamic_metaprogramming_in_real_oss_fails_closed"
        assert_includes lean, "concreteDynamicMetaprogrammingFailClosed"
      end

      # 6. Tampered Lean certificates must be rejected for all 5 scenarios
      tamper_cases = [
        ["real_blazer_models_prism_extraction", ->(r) { r["extraction_summary"]["validates_calls"] = 99 }],
        ["real_blazer_models_prism_extraction", ->(r) { r["contract_probes"][1]["accepted"] = true }],
        ["real_blazer_controllers_before_action_extraction", ->(r) { r["extraction_summary"]["before_action_hooks"] = 0 }],
        ["real_blazer_controllers_before_action_extraction", ->(r) { r["guard_checks"][0]["allowed"] = true }],
        ["real_blazer_read_only_query_policy_check", ->(r) { r["read_only_policy_checks"].find { |c| c["statement_kind"] == "drop" }["allowed"] = true }],
        ["real_oss_missing_auth_guard_counterexample", ->(r) { r["missing_auth_counterexample"]["bypassed_allowed"] = false }],
        ["real_oss_dynamic_metaprogramming_fail_closed", ->(r) { r["normative_approved"] = true }],
        ["real_oss_dynamic_metaprogramming_fail_closed", ->(r) { r["verified_commit_sha"] = "0" * 40 }]
      ]

      tamper_cases.each_with_index do |(scenario, mutate), idx|
        Dir.mktmpdir do |dir|
          report = MOD.run({ "scenario" => scenario }, dir, repo_dir: repo_dir)
          assert_equal "proved", report.dig("certificate", "status"), "#{scenario}: #{report.inspect}"
          tampered = JSON.parse(JSON.generate(report))
          mutate.call(tampered)
          cert = RailsFormal::GenAudit.verify(dir, "tampered_real_oss_#{idx}.lean", MOD.lean(tampered))
          assert_equal "unknown", cert["status"], "tamper #{idx} (#{scenario}) should fail: #{cert.inspect}"
        end
      end
    end

    # Critical cleanup check: temp clone directory MUST be deleted after block exits.
    refute_nil captured_clone_dir
    refute Dir.exist?(captured_clone_dir), "ephemeral clone dir #{captured_clone_dir} was not deleted!"
  end

  def test_ephemeral_clone_deleted_even_on_exception
    captured_dir = nil
    assert_raises(RuntimeError) do
      MOD.with_ephemeral_blazer_clone do |repo_dir|
        captured_dir = repo_dir
        assert Dir.exist?(repo_dir)
        raise "simulated failure inside block"
      end
    end
    refute_nil captured_dir
    refute Dir.exist?(captured_dir), "ephemeral clone dir must be deleted in ensure even on exception"
  end

  def test_default_run_ephemerally_clones_and_cleans_up
    before_dirs = Dir.glob(File.join(Dir.tmpdir, "real_oss_blazer_*"))
    Dir.mktmpdir do |out_dir|
      report = MOD.run({ "scenario" => "real_blazer_read_only_query_policy_check" }, out_dir)
      assert_equal "checked", report["status"], report.inspect
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_honest_boundaries_and_provenance(report)
    end
    after_dirs = Dir.glob(File.join(Dir.tmpdir, "real_oss_blazer_*"))
    assert_equal [], after_dirs - before_dirs, "temporary blazer clone dirs leaked in tmpdir"
  end

  def test_cli_bad_arguments_and_invalid_specs_exit_two_without_creating_output
    _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, status.exitstatus
    _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL, "only_one_arg")
    assert_equal 2, status.exitstatus

    Dir.mktmpdir do |dir|
      missing = File.join(dir, "missing.json")
      out_dir = File.join(dir, "missing_out")
      _o, _e, st = Open3.capture3(RbConfig.ruby, TOOL, missing, out_dir)
      assert_equal 2, st.exitstatus
      refute Dir.exist?(out_dir)

      malformed = File.join(dir, "malformed.json")
      File.binwrite(malformed, "{bad json")
      malformed_out = File.join(dir, "malformed_out")
      _o, _e, st = Open3.capture3(RbConfig.ruby, TOOL, malformed, malformed_out)
      assert_equal 2, st.exitstatus
      refute Dir.exist?(malformed_out)

      bad_specs = [
        { "scenario" => "nonexistent_real_oss_scenario" },
        { "scenario" => "real_blazer_models_prism_extraction", "has_explicit_spec" => "yes" },
        { "scenario" => "real_blazer_models_prism_extraction", "repo_dir" => File.join(dir, "does_not_exist") }
      ]
      bad_specs.each_with_index do |spec, idx|
        path = File.join(dir, "bad_#{idx}.json")
        File.binwrite(path, JSON.generate(spec))
        bad_out = File.join(dir, "bad_out_#{idx}")
        _o, _e, st = Open3.capture3(RbConfig.ruby, TOOL, path, bad_out)
        assert_equal 2, st.exitstatus, spec.inspect
        refute Dir.exist?(bad_out)
        assert_raises(ArgumentError) { MOD.parse_spec(spec) }
      end
    end
  end
end
