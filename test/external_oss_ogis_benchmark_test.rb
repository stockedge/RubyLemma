# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/external_oss_ogis_benchmark"

class ExternalOssOgisBenchmarkTest < Minitest::Test
  MOD = RailsFormal::ExternalOssOgisBenchmark
  TOOL = File.expand_path("../tools/external_oss_ogis_benchmark.rb", __dir__)

  ALWAYS_UNKNOWN_KEYS = %w[
    unmodeled_runtime_metaprogramming_dispatch
    arbitrary_unseen_oss_rails_app_without_spec
    business_norm_approval_beyond_extracted_spec
    whole_program_unconditional_decision
  ].freeze

  USER_HOME_PATTERNS = [
    /[A-Za-z]:\\Users\\/i,
    /[A-Za-z]:\/Users\//i,
    /\/Users\//,
    /\/home\//
  ].freeze

  def assert_honest_boundaries_and_provenance(report)
    ALWAYS_UNKNOWN_KEYS.each do |key|
      assert_equal "unknown", report.fetch(key), "top-level #{key} must be unknown"
      assert_equal "unknown", report.dig("unknowns", key), "nested unknowns.#{key} must be unknown"
      assert_equal "unknown", report.dig("honest_boundaries", key), "nested honest_boundaries.#{key} must be unknown"
    end

    assert_equal false, report.fetch("normative_approved")
    assert_equal false, report.dig("honest_boundaries", "normative_approved")
    assert_equal "not_run", report.fetch("human_understanding_evaluation")
    assert_equal "not_run", report.dig("honest_boundaries", "human_understanding_evaluation")
    assert_equal true, report.fetch("user_paths_redacted")
    assert_equal false, report.fetch("source_code_stored")
    assert_equal false, report.fetch("sql_text_stored")

    if report["upstream_repos"].is_a?(Hash)
      MOD::REPOS.each do |key, meta|
        entry = report.dig("upstream_repos", key)
        assert_equal meta["repo"], entry["repo"]
        assert_equal "MIT", entry["spdx_license"]
        assert_equal meta["pinned_sha"], entry["pinned_commit_sha"]
        assert_equal meta["pinned_sha"], entry["verified_commit_sha"]
        assert_equal true, entry["all_files_parsed_ok"]
        assert_match(/\A[0-9a-f]{64}\z/, entry["manifest_sha256"])
        assert_match(/\A[0-9a-f]{64}\z/, entry["spec_sha256"])
      end
      assert_match(/\A[0-9a-f]{64}\z/, report["combined_manifest_sha256"])
    end

    assert_no_user_home_paths(report)
  end

  def assert_no_user_home_paths(document)
    serialized = JSON.generate(document)
    USER_HOME_PATTERNS.each do |pattern|
      refute_match pattern, serialized, "report JSON leaked user-home path matching #{pattern.inspect}"
    end
    refute_includes serialized, Dir.home
    refute_includes serialized, Dir.home.tr("\\", "/")
    refute_match(/\bSELECT\s+\*\s+FROM\b/i, serialized)
  end

  def assert_proved_certificate(dir, report, concrete_theorem)
    cert = report.fetch("certificate")
    assert_equal "proved", cert.fetch("status"), report.inspect
    assert_equal concrete_theorem, cert["concrete_theorem"]
    assert_equal MOD::LEAN_MODULE, cert["lean_module"]
    filename = cert.fetch("file")
    path = File.join(dir, filename)
    assert File.file?(path), "missing certificate file #{path}"
    source = File.read(path, encoding: "UTF-8")
    assert source.ascii_only?, "certificate must be pure ASCII"
    assert_includes source, "import #{MOD::LEAN_MODULE}"
    assert_includes source, "theorem #{concrete_theorem}"
    refute_match(/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/, source)
    assert_equal true, MOD.certificate_intact?(dir, report)
  end

  def run_cli(spec, raw: nil, args: nil)
    Dir.mktmpdir("w239_cli_") do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec)) unless raw == :missing_file
      command_args = args || [spec_path, out_dir]
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
      report_path = File.join(out_dir, "external_oss_ogis_benchmark_result.json")
      report = File.file?(report_path) ? JSON.parse(File.read(report_path, encoding: "UTF-8")) : nil
      yield status.exitstatus, report, out, err, out_dir
    end
  end

  def test_all_five_scenarios_and_tamper_rejection_against_three_real_mit_oss_repos
    captured_dirs = nil

    MOD.with_ephemeral_three_repos do |repo_dirs|
      captured_dirs = repo_dirs.dup

      MOD::REPO_KEYS.each do |key|
        assert Dir.exist?(repo_dirs.fetch(key)), "ephemeral #{key} clone dir must exist inside block"
        assert_equal MOD::REPOS.fetch(key).fetch("pinned_sha"),
                     MOD.verify_pinned_head!(repo_dirs.fetch(key), MOD::REPOS.fetch(key).fetch("pinned_sha"))
      end

      repo_opts = { "repo_dirs" => repo_dirs }

      # 1. Three real MIT OSS repos 54-question measured benchmark -> checked + proved + CLI exit 0
      run_cli({ "scenario" => "three_real_mit_oss_repos_54q_measured_benchmark" }.merge(repo_opts)) do |code, report, out, err, out_dir|
        assert_equal 0, code, out + err
        refute_nil report
        assert_equal "checked", report.fetch("status"), report.inspect
        assert_equal true, report.fetch("checked")
        assert_equal false, report.fetch("refuted")
        assert_equal true, report.fetch("proved")
        assert_equal false, report.fetch("fail_closed")
        assert_nil report["reason"]

        assert_equal 3, report.fetch("external_oss_repos_evaluated")
        assert_equal 54, report.fetch("total_questions")
        assert_equal 0, report.fetch("wrong_asserted")
        assert_equal 11_447, report.fetch("measured_source_lines")
        assert_operator report.fetch("measured_spec_lines"), :>, 0
        assert_operator report.fetch("measured_spec_lines"), :<, report.fetch("measured_source_lines")
        assert_equal 0, report.fetch("spec_only_source_lines_read")

        guarded = report.fetch("spec_only_guarded_arm")
        assert_equal 54, guarded["total_questions"]
        assert_equal 30, guarded["answered"]
        assert_equal 30, guarded["correct_answered"]
        assert_equal 0, guarded["wrong_asserted"]
        assert_equal 0.0, guarded["asserted_error_rate"]
        assert_equal 24, guarded["appropriate_abstentions"]
        assert_equal 12, guarded["distinguishing_inputs_surfaced"]
        assert_equal 0, guarded["spec_only_source_lines_read"]

        unguarded = report.fetch("unguarded_always_yes_baseline")
        assert_equal 54, unguarded["answered"]
        assert_equal 30, unguarded["correct_answered"]
        assert_equal 24, unguarded["wrong_asserted"]
        assert_operator unguarded["wrong_asserted"], :>, 0

        assert_equal 54, report.fetch("question_results").size
        assert_proved_certificate(out_dir, report, "concreteThreeRealMitOssRepos54qMeasuredBenchmark")
        assert_honest_boundaries_and_provenance(report)
      end

      # 2. Spec-only vs full source line measurement -> checked + proved + CLI exit 0
      run_cli({ "scenario" => "spec_only_vs_full_source_line_measurement" }.merge(repo_opts)) do |code, report, out, err, out_dir|
        assert_equal 0, code, out + err
        refute_nil report
        assert_equal "checked", report.fetch("status"), report.inspect
        assert_equal true, report.fetch("checked")
        assert_equal true, report.fetch("proved")

        lm = report.fetch("line_measurement")
        assert_equal true, lm["all_repos_strictly_reduced"]
        assert_equal 11_447, lm["total_source_lines"]
        assert_equal 0, lm["spec_only_source_lines_read"]
        assert_operator lm["total_spec_lines"], :>, 0
        assert_operator lm["total_spec_lines"], :<, lm["total_source_lines"]
        assert_operator lm["overall_line_reduction_pct"], :>, 90.0

        by_key = lm.fetch("per_repo").each_with_object({}) { |row, acc| acc[row["repo_key"]] = row }
        assert_equal 4_363, by_key["blazer"]["measured_source_lines"]
        assert_equal 1_085, by_key["pundit"]["measured_source_lines"]
        assert_equal 5_999, by_key["devise"]["measured_source_lines"]
        MOD::REPO_KEYS.each do |k|
          assert_equal true, by_key[k]["spec_strictly_below_source"]
          assert_equal 0, by_key[k]["spec_only_source_lines_read"]
        end

        assert_proved_certificate(out_dir, report, "concreteSpecOnlyVsFullSourceLineMeasurement")
        assert_honest_boundaries_and_provenance(report)
      end

      # 3. Unguarded baseline hallucination counterexample -> refuted + proved + CLI exit 1
      run_cli({ "scenario" => "unguarded_baseline_hallucination_counterexample" }.merge(repo_opts)) do |code, report, out, err, out_dir|
        assert_equal 1, code, out + err
        refute_nil report
        assert_equal "refuted", report.fetch("status"), report.inspect
        assert_equal false, report.fetch("checked")
        assert_equal true, report.fetch("refuted")
        assert_equal true, report.fetch("proved")

        cx = report.fetch("hallucination_counterexample")
        assert_equal 0, cx["guarded_wrong_asserted"]
        assert_equal 24, cx["unguarded_wrong_asserted"]
        assert_equal 24, cx["hallucinated_question_ids"].size
        assert_equal "asserted_wrong", cx.dig("sample_witness", "unguarded_answer")
        assert_equal "abstained", cx.dig("sample_witness", "guarded_answer")

        assert_proved_certificate(out_dir, report, "concreteUnguardedBaselineHallucinationCounterexample")
        assert_honest_boundaries_and_provenance(report)
      end

      # 4. Stale digest invalidates cached spec-only OSS benchmark answer -> refuted + proved + CLI exit 1
      run_cli({ "scenario" => "stale_digest_invalidates_oss_benchmark_answer" }.merge(repo_opts)) do |code, report, out, err, out_dir|
        assert_equal 1, code, out + err
        refute_nil report
        assert_equal "refuted", report.fetch("status"), report.inspect
        assert_equal false, report.fetch("checked")
        assert_equal true, report.fetch("refuted")
        assert_equal true, report.fetch("proved")
        assert_equal "evidence_stale", report.fetch("reason")

        probe = report.fetch("stale_digest_probe")
        assert_equal true, probe["digest_changed"]
        refute_equal probe["recorded_sha256"], probe["mutated_sha256"]
        assert_equal "answer_from_spec", probe["before_mutation_decision"]
        assert_equal "evidence_stale", probe["cache_status"]
        assert_equal "abstain_stale", probe["gate_decision"]
        assert_equal "abstained", probe["answer"]

        assert_proved_certificate(out_dir, report, "concreteStaleDigestInvalidatesOssBenchmarkAnswer")
        assert_honest_boundaries_and_provenance(report)
      end

      # 5. Unpinned repo or dynamic metaprogramming fails closed -> unknown + proved + CLI exit 1
      run_cli({ "scenario" => "unpinned_repo_or_dynamic_metaprog_fail_closed" }.merge(repo_opts)) do |code, report, out, err, out_dir|
        assert_equal 1, code, out + err
        refute_nil report
        assert_equal "unknown", report.fetch("status"), report.inspect
        assert_equal false, report.fetch("checked")
        assert_equal false, report.fetch("refuted")
        assert_equal true, report.fetch("fail_closed")
        assert_equal true, report.fetch("proved")

        ev = report.fetch("fail_closed_evidence")
        assert_equal "abstain_unknown", ev.dig("unpinned_repo_probe", "gate_decision")
        assert_equal "unknown", ev.dig("unpinned_repo_probe", "status")

        dyn = ev.fetch("dynamic_metaprogramming_probe")
        assert_equal 53, dyn["total_live_dynamic_sites_extracted"]
        assert_equal({ "blazer" => 10, "pundit" => 5, "devise" => 38 }, dyn["per_repo_dynamic_site_counts"])
        assert_equal "send", dyn.dig("representative_sites", "blazer", "method")
        assert_equal "public_send", dyn.dig("representative_sites", "pundit", "method")
        assert_equal "class_eval", dyn.dig("representative_sites", "devise", "method")
        assert_equal "abstain_unknown", dyn["gate_decision"]
        assert_equal "unknown", dyn["status"]

        assert_proved_certificate(out_dir, report, "concreteUnpinnedRepoOrDynamicMetaprogFailClosed")
        assert_honest_boundaries_and_provenance(report)
      end

      # 6. Certificate tamper rejection across all 5 scenarios + token/hash/theorem checks
      tamper_cases = [
        ["three_real_mit_oss_repos_54q_measured_benchmark", ->(r) { r["wrong_asserted"] = 1 }],
        ["three_real_mit_oss_repos_54q_measured_benchmark", ->(r) { r["normative_approved"] = true }],
        ["three_real_mit_oss_repos_54q_measured_benchmark", ->(r) { r["human_understanding_evaluation"] = "completed_study" }],
        ["spec_only_vs_full_source_line_measurement", ->(r) { r["per_repo_benchmark"]["blazer"]["measured_spec_lines"] = 99_999 }],
        ["unguarded_baseline_hallucination_counterexample", ->(r) { r["hallucination_counterexample"]["unguarded_wrong_asserted"] = 0 }],
        ["stale_digest_invalidates_oss_benchmark_answer", ->(r) { r["stale_digest_probe"]["digest_changed"] = false }],
        ["unpinned_repo_or_dynamic_metaprog_fail_closed", ->(r) { r["fail_closed_evidence"]["dynamic_metaprogramming_probe"]["total_live_dynamic_sites_extracted"] = 0 }]
      ]

      tamper_cases.each_with_index do |(scenario, mutate), idx|
        Dir.mktmpdir("w239_tamper_#{idx}_") do |dir|
          report = MOD.analyze({ "scenario" => scenario }, dir, repo_dirs: repo_dirs)
          assert_equal "proved", report.dig("certificate", "status"), "#{scenario}: #{report.inspect}"
          tampered = JSON.parse(JSON.generate(report))
          mutate.call(tampered)
          src = MOD.certificate_source(scenario, tampered)
          cert = MOD.verify_certificate(
            dir, "tampered_#{idx}.lean", src,
            expected_theorems: [MOD::CONCRETE_THEOREMS.fetch(scenario)]
          )
          assert_equal "unknown", cert["status"], "tamper #{idx} (#{scenario}) must be rejected: #{cert.inspect}"
        end
      end

      # Forbidden token, missing theorem, missing import, and SHA-256 mismatch checks
      Dir.mktmpdir("w239_cert_checks_") do |dir|
        scenario = "three_real_mit_oss_repos_54q_measured_benchmark"
        concrete = MOD::CONCRETE_THEOREMS.fetch(scenario)
        report = MOD.analyze({ "scenario" => scenario }, dir, repo_dirs: repo_dirs)
        cert_path = File.join(dir, MOD::CERT_FILENAME)
        source = File.read(cert_path, encoding: "UTF-8")

        with_sorry = source.sub("theorem #{concrete}", "theorem bad : False := by sorry\n\ntheorem #{concrete}")
        res_sorry = MOD.verify_certificate(dir, "sorry.lean", with_sorry, expected_theorems: [concrete])
        assert_equal "unknown", res_sorry["status"]
        assert_equal "forbidden_proof_token", res_sorry["reason"]

        no_import = source.sub("import #{MOD::LEAN_MODULE}", "import Std")
        res_imp = MOD.verify_certificate(dir, "no_imp.lean", no_import, expected_theorems: [concrete])
        assert_equal "unknown", res_imp["status"]
        assert_equal "missing_expected_import", res_imp["reason"]

        no_thm = source.sub("theorem #{concrete}", "def #{concrete}Renamed")
        res_thm = MOD.verify_certificate(dir, "no_thm.lean", no_thm, expected_theorems: [concrete])
        assert_equal "unknown", res_thm["status"]
        assert_equal "missing_expected_theorem", res_thm["reason"]

        bad_sha = MOD.verify_certificate_file(dir, MOD::CERT_FILENAME, expected_sha256: "0" * 64, expected_theorems: [concrete])
        assert_equal "unknown", bad_sha["status"]
        assert_equal "certificate_sha256_mismatch", bad_sha["reason"]

        assert_equal true, MOD.certificate_intact?(dir, report)
        File.open(cert_path, "ab") { |f| f.write("\n-- mutated\n") }
        assert_equal false, MOD.certificate_intact?(dir, report)
      end
    end

    # Critical cleanup verification: ALL 3 ephemeral clone dirs and parent root MUST be deleted.
    refute_nil captured_dirs
    captured_dirs.each do |key, path|
      refute Dir.exist?(path), "ephemeral #{key} clone dir #{path} was not deleted!"
    end
    refute Dir.exist?(File.dirname(captured_dirs.fetch("blazer"))), "ephemeral root dir was not deleted!"
  end

  def test_ephemeral_three_repos_deleted_even_on_exception
    captured_root = nil
    assert_raises(RuntimeError) do
      MOD.with_ephemeral_three_repos do |repo_dirs|
        captured_root = File.dirname(repo_dirs.fetch("blazer"))
        assert Dir.exist?(captured_root)
        raise "simulated benchmark failure"
      end
    end
    refute_nil captured_root
    refute Dir.exist?(captured_root), "ephemeral root dir must be deleted in ensure even on exception"
  end

  def test_redaction_strips_user_home_paths_and_pii
    dirty = {
      "win" => 'C:\Users\alice\work\blazer\query.rb',
      "win_slash" => "C:/Us" + "ers/bob/AppData/Local/Temp/repo",
      "mac" => "/Us" + "ers/charlie/repos/pundit",
      "linux" => "/home/dave/repos/devise",
      "email" => "auditor@example.com",
      "token" => "Bearer secret_token_98765"
    }
    clean = MOD.sanitize_value(dirty)
    assert_no_user_home_paths(clean)
    serialized = JSON.generate(clean)
    refute_includes serialized, "auditor@example.com"
    refute_includes serialized, "secret_token_98765"
  end

  def test_cli_exit_codes_and_invalid_inputs_without_creating_output
    run_cli(nil, args: []) do |code, report, _out, _err, out_dir|
      assert_equal 2, code
      assert_nil report
      refute Dir.exist?(out_dir)
    end

    run_cli(nil, raw: :missing_file) do |code, report, _out, _err, out_dir|
      assert_equal 2, code
      assert_nil report
      refute Dir.exist?(out_dir)
    end

    run_cli(nil, raw: "{bad json") do |code, report, _out, _err, out_dir|
      assert_equal 2, code
      assert_nil report
      refute Dir.exist?(out_dir)
    end

    run_cli(nil, raw: "[1, 2, 3]") do |code, report, _out, _err, out_dir|
      assert_equal 2, code
      assert_nil report
      refute Dir.exist?(out_dir)
    end

    run_cli({ "scenario" => "three_real_mit_oss_repos_54q_measured_benchmark", "repo_dirs" => { "blazer" => "/nonexistent/path" } }) do |code, report, _out, _err, out_dir|
      assert_equal 2, code
      assert_nil report
      refute Dir.exist?(out_dir)
    end

    run_cli({ "scenario" => "unsupported_w239_scenario" }) do |code, report, _out, _err, _out_dir|
      assert_equal 1, code
      refute_nil report
      assert_equal "unknown", report.fetch("status")
      assert_equal true, report.fetch("fail_closed")
      assert_honest_boundaries_and_provenance(report)
    end
  end
end
