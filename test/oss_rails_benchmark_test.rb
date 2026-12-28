# frozen_string_literal: true
require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"
require "sqlite3"
require_relative "../lib/rails_formal/oss_rails_benchmark"

class OssRailsBenchmarkTest < Minitest::Test
  SCENARIOS = %w[
    discourse_trust_level_benchmark
    mastodon_status_visibility_benchmark
    redmine_issue_workflow_benchmark
    oss_policy_ambiguity_and_regression_witness
    unseen_oss_rails_app_without_spec_fail_closed
  ].freeze

  TOOL = File.expand_path("../tools/oss_rails_benchmark.rb", __dir__)

  def assert_honest_boundaries(report)
    assert_equal "not_run", report["human_understanding_evaluation"]
    assert_equal false, report["normative_approved"]
    assert_equal "unknown", report["arbitrary_unseen_oss_rails_app_without_spec"]
    assert_equal "not_run", report.dig("unknowns", "human_understanding_evaluation")
    assert_equal false, report.dig("unknowns", "normative_approved")
    assert_equal "unknown", report.dig("unknowns", "arbitrary_unseen_oss_rails_app_without_spec")
  end

  def assert_live_runtime(report)
    assert_equal "activerecord", report["runtime"]
    assert_equal "8.0.5.2", report["active_record_version"]
    assert_equal "2.6.0", report["sqlite3_version"]
    assert_equal "2.1.0", report["prism_version"]
    assert_equal "wal", report["journal_mode"]
    assert_equal true, report["wal_enabled"]
    assert_equal false, report["sql_text_stored"]
    assert_equal "SHA256", report["benchmark_digest_algorithm"]
    assert_equal RailsFormal::OssRailsBenchmark::BENCHMARK_DIGEST, report["benchmark_digest"]
  end

  def run_cli(spec, raw: nil)
    Dir.mktmpdir do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec))
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, spec_path, out_dir)
      report_path = File.join(out_dir, "report.json")
      report = File.file?(report_path) ? JSON.parse(File.binread(report_path)) : nil
      lean_path = File.join(out_dir, "oss_rails_benchmark.lean")
      yield status.exitstatus, report, lean_path, out, err, out_dir
    end
  end

  def test_discourse_trust_level_benchmark
    run_cli({ "scenario" => "discourse_trust_level_benchmark" }) do |code, report, lean_path, out, err, _out_dir|
      assert_equal 0, code, out + err
      assert report, "report.json missing"
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal false, report["refuted"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal true, report["executed"]
      assert_equal true, report["active_record_used"]
      assert_nil report["fail_closed_reason"]
      assert_equal "discourse", report["domain"]
      assert_equal %w[DiscourseUser DiscourseTopic DiscoursePost], report["models_exercised"]

      ast = report.dig("ast_extractions", "discourse_trust_level_policy")
      assert_equal true, ast["parse_success"]
      assert_equal "2.1.0", ast["prism_version"]
      assert_includes ast["classes"], "TrustLevelPolicy"
      assert_includes ast["methods"], "eligible_for_tl1?"
      assert_includes ast["comparisons"], { "lhs" => "topics_entered", "op" => ">=", "rhs" => 5 }
      assert_includes ast["comparisons"], { "lhs" => "posts_read", "op" => ">=", "rhs" => 30 }
      assert_includes ast["comparisons"], { "lhs" => "time_read_sec", "op" => ">=", "rhs" => 600 }

      discourse = report["discourse"]
      users = discourse["users"]
      assert_equal [0, 1, 2], users.map { |u| u["promoted_level"] }
      assert_equal [3, 20, 20], users.map { |u| u["daily_post_limit"] }
      assert_equal [true, true, true, false], discourse["alice_post_saves"]
      assert_equal [true, true, true, true], discourse["bob_post_saves"]
      assert_equal true, discourse["alice_rate_limit_enforced"]
      assert_equal true, discourse["bob_tl1_allows_fourth_post"]
      assert_equal true, discourse["monotonic_no_demotion"]
      assert_operator report.dig("notification_counts", "insert"), :>, 0

      assert_live_runtime(report)
      assert_honest_boundaries(report)

      lean = File.read(lean_path)
      assert_includes lean, "oss_trust_level_monotonic_promotion_sound"
      assert_includes lean, "concreteDiscourseMonotonicSound"
      refute_includes lean, "sorry"
      refute_includes lean, "native_decide"
    end
  end

  def test_mastodon_status_visibility_benchmark
    run_cli({ "scenario" => "mastodon_status_visibility_benchmark" }) do |code, report, lean_path, out, err, _out_dir|
      assert_equal 0, code, out + err
      assert report, "report.json missing"
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal false, report["refuted"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal "mastodon", report["domain"]
      assert_equal %w[MastodonAccount MastodonFollow MastodonStatus], report["models_exercised"]

      ast = report.dig("ast_extractions", "mastodon_status_visibility_policy")
      assert_equal true, ast["parse_success"]
      assert_equal true, ast["has_suspension_guard"]
      assert_equal %w[public unlisted private direct], ast["case_when_literals"]

      mastodon = report["mastodon"]
      assert_equal true, mastodon["suspended_fail_closed"]
      assert_equal true, mastodon["invalid_visibility_rejected"]
      checks = mastodon["visibility_checks"]
      assert_equal 17, checks.size

      # Suspended viewer denied public status
      susp_viewer = checks.find { |c| c["viewer_id"] == 5 && c["status_id"] == 1 }
      assert_equal false, susp_viewer["allowed"]
      # Active viewer denied suspended author's public status
      susp_author = checks.find { |c| c["viewer_id"] == 1 && c["status_id"] == 5 }
      assert_equal false, susp_author["allowed"]
      # Accepted follower allowed private; unaccepted follower denied private
      assert_equal true, checks.find { |c| c["viewer_id"] == 2 && c["status_id"] == 3 }["allowed"]
      assert_equal false, checks.find { |c| c["viewer_id"] == 4 && c["status_id"] == 3 }["allowed"]
      # Mentioned user allowed direct; unmentioned follower denied direct
      assert_equal true, checks.find { |c| c["viewer_id"] == 3 && c["status_id"] == 4 }["allowed"]
      assert_equal false, checks.find { |c| c["viewer_id"] == 2 && c["status_id"] == 4 }["allowed"]

      assert_live_runtime(report)
      assert_honest_boundaries(report)

      lean = File.read(lean_path)
      assert_includes lean, "oss_status_visibility_access_control_sound"
      assert_includes lean, "concreteMastodonSound"
    end
  end

  def test_redmine_issue_workflow_benchmark
    run_cli({ "scenario" => "redmine_issue_workflow_benchmark" }) do |code, report, lean_path, out, err, _out_dir|
      assert_equal 0, code, out + err
      assert report, "report.json missing"
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal false, report["refuted"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal "redmine", report["domain"]
      assert_equal %w[RedmineProject RedmineMembership RedmineIssue RedmineWorkflowTransition],
                   report["models_exercised"]

      ast = report.dig("ast_extractions", "redmine_issue_workflow_policy")
      assert_equal true, ast["parse_success"]
      assert_equal true, ast["has_membership_guard"]
      assert_includes ast["methods"], "can_transition?"

      redmine = report["redmine"]
      assert_equal true, redmine["reporter_new_to_closed_blocked"]
      assert_equal true, redmine["non_member_blocked"]
      assert_equal true, redmine["lifecycle_reached_closed"]
      transitions = redmine["transitions"]
      assert_equal [false, false, true, true, false, true], transitions.map { |t| t["allowed"] }
      assert_equal %w[new new in_progress resolved resolved closed],
                   transitions.map { |t| t["persisted_status"] }

      assert_live_runtime(report)
      assert_honest_boundaries(report)

      lean = File.read(lean_path)
      assert_includes lean, "oss_issue_workflow_transition_guard_sound"
      assert_includes lean, "concreteRedmineReporterBlockedSound"
    end
  end

  def test_oss_policy_ambiguity_and_regression_witness
    run_cli({ "scenario" => "oss_policy_ambiguity_and_regression_witness" }) do |code, report, lean_path, out, err, _out_dir|
      assert_equal 1, code, out + err
      assert report, "report.json missing"
      assert_equal "refuted", report["status"], report.inspect
      assert_equal false, report["checked"]
      assert_equal true, report["refuted"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal true, report["executed"]
      assert_equal true, report["active_record_used"]

      amb = report["ambiguity_witness"]
      assert_equal true, amb["all_limited_samples_agree"]
      assert_equal ">=", amb["canonical_topics_op"]
      assert_equal ">", amb["strict_topics_op"]
      boundary = amb["boundary_input"]
      assert_equal 5, boundary["topics_entered"]
      assert_equal 30, boundary["posts_read"]
      assert_equal 600, boundary["time_read_sec"]
      assert_equal true, boundary["canonical_eligible"]
      assert_equal false, boundary["strict_eligible"]
      assert_equal true, boundary["distinguishes_candidates"]
      assert_equal 1, boundary["promoted_level_in_db"]

      reg = report["regression_counterexample"]
      assert_equal true, reg["viewer_suspended"]
      assert_equal false, reg["author_suspended"]
      assert_equal "public", reg["visibility"]
      assert_equal false, reg["safe_policy_allowed"]
      assert_equal true, reg["regressed_policy_allowed"]
      assert_equal true, reg["regression_detected"]
      assert_equal true, reg["safe_ast_has_suspension_guard"]
      assert_equal false, reg["regressed_ast_has_suspension_guard"]

      assert_live_runtime(report)
      assert_honest_boundaries(report)

      lean = File.read(lean_path)
      assert_includes lean, "oss_extracted_spec_ambiguity_witness"
      assert_includes lean, "oss_policy_regression_counterexample"
      assert_includes lean, "concreteAmbiguityAndRegressionWitness"
    end
  end

  def test_unseen_oss_rails_app_without_spec_fail_closed
    run_cli({ "scenario" => "unseen_oss_rails_app_without_spec_fail_closed" }) do |code, report, lean_path, out, err, _out_dir|
      assert_equal 1, code, out + err
      assert report, "report.json missing"
      assert_equal "unknown", report["status"], report.inspect
      assert_equal false, report["checked"]
      assert_equal false, report["refuted"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal true, report["fail_closed"]
      assert_equal false, report["has_explicit_spec"]
      assert_equal "has_explicit_spec_false", report["fail_closed_reason"]
      assert_equal false, report["executed"]
      assert_equal false, report["active_record_used"]
      assert_nil report["domain"]
      assert_equal [], report["models_exercised"]

      assert_live_runtime(report)
      assert_honest_boundaries(report)

      lean = File.read(lean_path)
      assert_includes lean, "unseen_oss_rails_app_without_spec_remains_unknown"
      assert_includes lean, "concreteUnseenOssFailClosed"
    end
  end

  def test_all_scenarios_live_wal_prism_and_honest_boundaries
    SCENARIOS.each do |scenario|
      Dir.mktmpdir do |dir|
        report = RailsFormal::OssRailsBenchmark.run({ "scenario" => scenario }, dir)
        assert_equal scenario, report["scenario"]
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        assert_live_runtime(report)
        assert_honest_boundaries(report)
        case scenario
        when "unseen_oss_rails_app_without_spec_fail_closed"
          assert_equal "unknown", report["status"]
        when "oss_policy_ambiguity_and_regression_witness"
          assert_equal "refuted", report["status"]
        else
          assert_equal "checked", report["status"]
        end
      end
    end
  end

  def test_explicit_spec_false_and_closed_codebase_false_fail_closed
    [
      [{ "scenario" => "discourse_trust_level_benchmark", "has_explicit_spec" => false }, "has_explicit_spec_false"],
      [{ "scenario" => "redmine_issue_workflow_benchmark", "closed_codebase" => false }, "closed_codebase_false"]
    ].each do |spec, expected_reason|
      Dir.mktmpdir do |dir|
        report = RailsFormal::OssRailsBenchmark.run(spec, dir)
        assert_equal "unknown", report["status"]
        assert_equal false, report["checked"]
        assert_equal false, report["refuted"]
        assert_equal true, report["fail_closed"]
        assert_equal expected_reason, report["fail_closed_reason"]
        assert_equal false, report["executed"]
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        assert_honest_boundaries(report)
      end
    end
  end

  def test_tampered_lean_certificates_are_rejected
    tamper_cases = [
      ["discourse_trust_level_benchmark", ->(r) { r["discourse"]["users"][1]["promoted_level"] = 0 }],
      ["discourse_trust_level_benchmark", ->(r) { r["discourse"]["alice_post_saves"] = [true, true, true, true] }],
      ["discourse_trust_level_benchmark", ->(r) { r["benchmark_digest"] = "0" * 64 }],
      ["mastodon_status_visibility_benchmark", ->(r) { r["mastodon"]["visibility_checks"][3]["allowed"] = true }],
      ["mastodon_status_visibility_benchmark", ->(r) { r["ast_extractions"]["mastodon_status_visibility_policy"]["has_suspension_guard"] = false }],
      ["redmine_issue_workflow_benchmark", ->(r) { r["redmine"]["transitions"][0]["allowed"] = true }],
      ["oss_policy_ambiguity_and_regression_witness", ->(r) { r["ambiguity_witness"]["boundary_input"]["strict_eligible"] = true }],
      ["oss_policy_ambiguity_and_regression_witness", ->(r) { r["regression_counterexample"]["regressed_policy_allowed"] = false }],
      ["unseen_oss_rails_app_without_spec_fail_closed", ->(r) { r["has_explicit_spec"] = true }],
      ["unseen_oss_rails_app_without_spec_fail_closed", ->(r) { r["normative_approved"] = true }]
    ]

    tamper_cases.each_with_index do |(scenario, mutate), index|
      Dir.mktmpdir do |dir|
        report = RailsFormal::OssRailsBenchmark.run({ "scenario" => scenario }, dir)
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        tampered = JSON.parse(JSON.generate(report))
        mutate.call(tampered)
        cert = RailsFormal::GenAudit.verify(
          dir,
          "tampered_oss_#{index}.lean",
          RailsFormal::OssRailsBenchmark.lean(tampered)
        )
        assert_equal "unknown", cert["status"], "#{scenario} tamper #{index}: #{cert.inspect}"
      end
    end
  end

  def test_cli_bad_arguments_and_invalid_specs_exit_two_without_creating_output
    _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, status.exitstatus
    _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL, "only_one_argument")
    assert_equal 2, status.exitstatus

    Dir.mktmpdir do |dir|
      missing = File.join(dir, "missing.json")
      out_dir = File.join(dir, "missing_out")
      _o, _e, st = Open3.capture3(RbConfig.ruby, TOOL, missing, out_dir)
      assert_equal 2, st.exitstatus
      refute Dir.exist?(out_dir)

      malformed = File.join(dir, "malformed.json")
      File.binwrite(malformed, "{not json")
      malformed_out = File.join(dir, "malformed_out")
      _o, _e, st = Open3.capture3(RbConfig.ruby, TOOL, malformed, malformed_out)
      assert_equal 2, st.exitstatus
      refute Dir.exist?(malformed_out)

      bad_specs = [
        { "scenario" => "unsupported_oss_scenario" },
        { "scenario" => "discourse_trust_level_benchmark", "has_explicit_spec" => "yes" },
        { "scenario" => "mastodon_status_visibility_benchmark", "closed_codebase" => 1 }
      ]
      bad_specs.each_with_index do |spec, index|
        path = File.join(dir, "bad_#{index}.json")
        File.binwrite(path, JSON.generate(spec))
        bad_out = File.join(dir, "bad_out_#{index}")
        _o, _e, st = Open3.capture3(RbConfig.ruby, TOOL, path, bad_out)
        assert_equal 2, st.exitstatus, spec.inspect
        refute Dir.exist?(bad_out)
        assert_raises(ArgumentError) do
          RailsFormal::OssRailsBenchmark.parse_spec(spec)
        end
      end
    end
  end
end
