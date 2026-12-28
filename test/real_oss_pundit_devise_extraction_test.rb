# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"
require_relative "../lib/rails_formal/real_oss_pundit_devise_extraction"

class RealOssPunditDeviseExtractionTest < Minitest::Test
  MOD = RailsFormal::RealOssPunditDeviseExtraction
  TOOL = File.expand_path("../tools/real_oss_pundit_devise_extraction.rb", __dir__)

  def assert_honest_boundaries_and_provenance(report)
    pundit = report.dig("upstream_repos", "pundit")
    devise = report.dig("upstream_repos", "devise")
    assert_equal "varvet/pundit", pundit["repo"]
    assert_equal "MIT", pundit["spdx_license"]
    assert_equal MOD::PUNDIT_PINNED_SHA, pundit["pinned_commit_sha"]
    assert_equal MOD::PUNDIT_PINNED_SHA, pundit["verified_commit_sha"]

    assert_equal "heartcombo/devise", devise["repo"]
    assert_equal "MIT", devise["spdx_license"]
    assert_equal MOD::DEVISE_PINNED_SHA, devise["pinned_commit_sha"]
    assert_equal MOD::DEVISE_PINNED_SHA, devise["verified_commit_sha"]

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
      lean_path = File.join(out_dir, "real_oss_pundit_devise_extraction.lean")
      yield status.exitstatus, report, lean_path, out, err, out_dir
    end
  end

  def test_all_five_scenarios_against_pinned_ephemeral_pundit_and_devise_clones
    captured_pundit_dir = nil
    captured_devise_dir = nil

    MOD.with_ephemeral_repos do |pundit_dir, devise_dir|
      captured_pundit_dir = pundit_dir
      captured_devise_dir = devise_dir

      assert Dir.exist?(pundit_dir), "ephemeral pundit clone dir should exist inside block"
      assert Dir.exist?(devise_dir), "ephemeral devise clone dir should exist inside block"
      assert_equal MOD::PUNDIT_PINNED_SHA, MOD.verify_pinned_head!(pundit_dir, MOD::PUNDIT_PINNED_SHA)
      assert_equal MOD::DEVISE_PINNED_SHA, MOD.verify_pinned_head!(devise_dir, MOD::DEVISE_PINNED_SHA)

      repo_opts = { "pundit_dir" => pundit_dir, "devise_dir" => devise_dir }

      # 1. Real Pundit authorization Prism extraction -> checked + proved + CLI exit 0
      run_cli({ "scenario" => "real_pundit_authorization_prism_extraction" }.merge(repo_opts)) do |code, report, lean_path, out, err, _out_dir|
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
        assert_equal 11, summary["pundit_files"]
        assert_equal 11, summary["pundit_classes"]
        assert_equal 20, summary["pundit_modules"]
        assert_equal 5, summary["pundit_dynamic_metaprogramming_sites"]
        assert_equal true, summary["all_files_parsed_ok"]

        syms = report["pundit_symbols_verified"]
        assert_equal true, syms["authorize_method_extracted"]
        assert_equal true, syms["verify_authorized_method_extracted"]
        assert_equal true, syms["not_authorized_error_class_extracted"]
        assert_equal true, syms["authorization_not_performed_error_class_extracted"]

        pundit_paths = report["pundit_files_extracted"].map { |f| f["rel_path"] }
        assert_includes pundit_paths, "lib/pundit/authorization.rb"
        assert_includes pundit_paths, "lib/pundit/error.rb"
        assert_includes pundit_paths, "lib/pundit/policy_finder.rb"

        probes = report["pundit_authorization_probes"]
        assert_equal(
          %w[allowed_mutated allowed_mutated not_authorized_error authorization_not_performed_error],
          probes.map { |p| p["outcome"] }
        )

        lean = File.read(lean_path)
        assert_includes lean, "pundit_authorize_and_verify_authorized_enforces_policy"
        assert_includes lean, "concretePunditExtractionCounts"
        refute_includes lean, "sorry"
        refute_includes lean, "native_decide"
      end

      # 2. Real Devise authentication Prism extraction -> checked + proved + CLI exit 0
      run_cli({ "scenario" => "real_devise_authentication_prism_extraction" }.merge(repo_opts)) do |code, report, lean_path, out, err, _out_dir|
        assert_equal 0, code, out + err
        assert_equal "checked", report["status"], report.inspect
        assert_equal true, report["checked"]
        assert_equal false, report["refuted"]
        assert_equal false, report["fail_closed"]
        assert_nil report["fail_closed_reason"]
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        assert_honest_boundaries_and_provenance(report)

        summary = report["extraction_summary"]
        assert_equal 6, summary["devise_controller_files"]
        assert_equal 11, summary["devise_model_files"]
        assert_equal 6, summary["devise_classes"]
        assert_equal 43, summary["devise_modules"]
        assert_equal 10, summary["devise_total_before_action_hooks"]
        assert_equal 6, summary["devise_validates_calls"]
        assert_equal 8, summary["devise_dynamic_metaprogramming_sites"]
        assert_equal true, summary["all_files_parsed_ok"]

        hooks = report["devise_hooks_verified"]
        assert_equal true, hooks["registrations_authenticate_scope_hook_extracted"]
        assert_equal true, hooks["validatable_model_macros_extracted"]

        ctrl_paths = report["devise_controllers_extracted"].map { |c| c["rel_path"] }
        assert_includes ctrl_paths, "app/controllers/devise/registrations_controller.rb"
        assert_includes ctrl_paths, "app/controllers/devise/sessions_controller.rb"

        model_paths = report["devise_models_extracted"].map { |m| m["rel_path"] }
        assert_includes model_paths, "lib/devise/models/lockable.rb"
        assert_includes model_paths, "lib/devise/models/confirmable.rb"
        assert_includes model_paths, "lib/devise/models/database_authenticatable.rb"
        assert_includes model_paths, "lib/devise/models/validatable.rb"

        lean = File.read(lean_path)
        assert_includes lean, "devise_before_action_authenticate_user_blocks_anonymous"
        assert_includes lean, "concreteDeviseExtractionCounts"
      end

      # 3. Pundit missing verify_authorized bypass counterexample -> refuted + proved + CLI exit 1
      run_cli({ "scenario" => "pundit_missing_verify_authorized_counterexample" }.merge(repo_opts)) do |code, report, lean_path, out, err, _out_dir|
        assert_equal 1, code, out + err
        assert_equal "refuted", report["status"], report.inspect
        assert_equal false, report["checked"]
        assert_equal true, report["refuted"]
        assert_equal false, report["fail_closed"]
        assert_nil report["fail_closed_reason"]
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        assert_honest_boundaries_and_provenance(report)

        cx = report["pundit_bypass_counterexample"]
        assert_equal true, cx["verify_authorized_present_in_upstream_pundit"]
        assert_equal "authorization_not_performed_error", cx["guarded_outcome"]
        assert_equal 1, cx["guarded_final_version"]
        assert_equal "allowed_mutated", cx["bypassed_outcome"]
        assert_equal 2, cx["bypassed_final_version"]

        lean = File.read(lean_path)
        assert_includes lean, "pundit_missing_verify_authorized_bypass_counterexample"
        assert_includes lean, "concretePunditMissingVerifyAuthorizedCounterexample"
      end

      # 4. Devise Lockable & Confirmable account guard check -> checked + proved + CLI exit 0
      run_cli({ "scenario" => "devise_locked_or_unconfirmed_account_guard_check" }.merge(repo_opts)) do |code, report, lean_path, out, err, _out_dir|
        assert_equal 0, code, out + err
        assert_equal "checked", report["status"], report.inspect
        assert_equal true, report["checked"]
        assert_equal false, report["refuted"]
        assert_equal false, report["fail_closed"]
        assert_nil report["fail_closed_reason"]
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        assert_honest_boundaries_and_provenance(report)

        syms = report["devise_guard_symbols_verified"]
        assert_equal true, syms["lockable_access_locked_extracted"]
        assert_equal true, syms["lockable_active_for_authentication_extracted"]
        assert_equal true, syms["confirmable_confirmed_extracted"]
        assert_equal true, syms["confirmable_active_for_authentication_extracted"]
        assert_equal true, syms["database_authenticatable_valid_password_extracted"]

        checks = report["account_guard_checks"]
        assert_equal 6, checks.size
        assert_equal [true, false, false, false, false, true], checks.map { |c| c["authenticated"] }

        lean = File.read(lean_path)
        assert_includes lean, "devise_lockable_and_confirmable_guards_block_locked_account"
        assert_includes lean, "concreteDeviseLockableConfirmableExtracted"
      end

      # 5. Real Pundit + Devise dynamic metaprogramming fail-closed -> unknown + proved + CLI exit 1
      run_cli({ "scenario" => "real_pundit_devise_dynamic_metaprog_fail_closed" }.merge(repo_opts)) do |code, report, lean_path, out, err, _out_dir|
        assert_equal 1, code, out + err
        assert_equal "unknown", report["status"], report.inspect
        assert_equal false, report["checked"]
        assert_equal false, report["refuted"]
        assert_equal true, report["fail_closed"]
        assert_equal "dynamic_metaprogramming_detected", report["fail_closed_reason"]
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        assert_honest_boundaries_and_provenance(report)

        pundit_sites = report["pundit_dynamic_metaprogramming_sites"]
        devise_sites = report["devise_dynamic_metaprogramming_sites"]
        all_sites = report["dynamic_metaprogramming_sites"]
        assert_equal 5, pundit_sites.size
        assert_equal 8, devise_sites.size
        assert_equal 13, all_sites.size

        pundit_pub_send = pundit_sites.find { |s| s["rel_path"] == "lib/pundit/authorization.rb" && s["method"] == "public_send" }
        refute_nil pundit_pub_send, "expected real public_send in lib/pundit/authorization.rb"
        assert_operator pundit_pub_send["line"], :>, 0

        devise_class_eval = devise_sites.find { |s| s["rel_path"] == "lib/devise/models/validatable.rb" && s["method"] == "class_eval" }
        refute_nil devise_class_eval, "expected real class_eval in lib/devise/models/validatable.rb"
        assert_operator devise_class_eval["line"], :>, 0

        devise_send = devise_sites.find { |s| s["rel_path"] == "app/controllers/devise/registrations_controller.rb" && s["method"] == "send" }
        refute_nil devise_send, "expected real send in app/controllers/devise/registrations_controller.rb"

        lean = File.read(lean_path)
        assert_includes lean, "dynamic_metaprogramming_in_pundit_devise_fails_closed"
        assert_includes lean, "concreteDynamicMetaprogrammingFailClosed"
      end

      # 6. Tampered Lean certificates must be rejected across all 5 scenarios
      tamper_cases = [
        ["real_pundit_authorization_prism_extraction", ->(r) { r["extraction_summary"]["pundit_files"] = 99 }],
        ["real_pundit_authorization_prism_extraction", ->(r) { r["pundit_authorization_probes"][2]["outcome"] = "allowed_mutated" }],
        ["real_devise_authentication_prism_extraction", ->(r) { r["extraction_summary"]["devise_total_before_action_hooks"] = 0 }],
        ["real_devise_authentication_prism_extraction", ->(r) { r["devise_auth_guard_checks"][0]["allowed"] = true }],
        ["pundit_missing_verify_authorized_counterexample", ->(r) { r["pundit_bypass_counterexample"]["bypassed_outcome"] = "not_authorized_error" }],
        ["devise_locked_or_unconfirmed_account_guard_check", ->(r) { r["account_guard_checks"][1]["authenticated"] = true }],
        ["real_pundit_devise_dynamic_metaprog_fail_closed", ->(r) { r["normative_approved"] = true }],
        ["real_pundit_devise_dynamic_metaprog_fail_closed", ->(r) { r["upstream_repos"]["pundit"]["verified_commit_sha"] = "0" * 40 }],
        ["real_pundit_devise_dynamic_metaprog_fail_closed", ->(r) { r["upstream_repos"]["devise"]["verified_commit_sha"] = "0" * 40 }]
      ]

      tamper_cases.each_with_index do |(scenario, mutate), idx|
        Dir.mktmpdir do |dir|
          report = MOD.run({ "scenario" => scenario }, dir, pundit_dir: pundit_dir, devise_dir: devise_dir)
          assert_equal "proved", report.dig("certificate", "status"), "#{scenario}: #{report.inspect}"
          tampered = JSON.parse(JSON.generate(report))
          mutate.call(tampered)
          cert = RailsFormal::GenAudit.verify(dir, "tampered_pundit_devise_#{idx}.lean", MOD.lean(tampered))
          assert_equal "unknown", cert["status"], "tamper #{idx} (#{scenario}) should fail: #{cert.inspect}"
        end
      end
    end

    # Critical cleanup check: BOTH temp clone directories MUST be deleted after block exits.
    refute_nil captured_pundit_dir
    refute_nil captured_devise_dir
    refute Dir.exist?(captured_pundit_dir), "ephemeral pundit clone dir #{captured_pundit_dir} was not deleted!"
    refute Dir.exist?(captured_devise_dir), "ephemeral devise clone dir #{captured_devise_dir} was not deleted!"
  end

  def test_ephemeral_clones_deleted_even_on_exception
    captured_pundit = nil
    captured_devise = nil
    assert_raises(RuntimeError) do
      MOD.with_ephemeral_repos do |pundit_dir, devise_dir|
        captured_pundit = pundit_dir
        captured_devise = devise_dir
        assert Dir.exist?(pundit_dir)
        assert Dir.exist?(devise_dir)
        raise "simulated failure inside block"
      end
    end
    refute_nil captured_pundit
    refute_nil captured_devise
    refute Dir.exist?(captured_pundit), "ephemeral pundit dir must be deleted in ensure even on exception"
    refute Dir.exist?(captured_devise), "ephemeral devise dir must be deleted in ensure even on exception"
  end

  def test_default_run_ephemerally_clones_both_and_cleans_up
    before_pundit = Dir.glob(File.join(Dir.tmpdir, "real_oss_pundit_*"))
    before_devise = Dir.glob(File.join(Dir.tmpdir, "real_oss_devise_*"))
    Dir.mktmpdir do |out_dir|
      report = MOD.run({ "scenario" => "devise_locked_or_unconfirmed_account_guard_check" }, out_dir)
      assert_equal "checked", report["status"], report.inspect
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_honest_boundaries_and_provenance(report)
    end
    after_pundit = Dir.glob(File.join(Dir.tmpdir, "real_oss_pundit_*"))
    after_devise = Dir.glob(File.join(Dir.tmpdir, "real_oss_devise_*"))
    assert_equal [], after_pundit - before_pundit, "temporary pundit clone dirs leaked in tmpdir"
    assert_equal [], after_devise - before_devise, "temporary devise clone dirs leaked in tmpdir"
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
        { "scenario" => "nonexistent_pundit_devise_scenario" },
        { "scenario" => "real_pundit_authorization_prism_extraction", "has_explicit_spec" => "yes" },
        { "scenario" => "real_pundit_authorization_prism_extraction", "pundit_dir" => dir },
        { "scenario" => "real_pundit_authorization_prism_extraction", "pundit_dir" => File.join(dir, "missing_p"), "devise_dir" => dir }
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
