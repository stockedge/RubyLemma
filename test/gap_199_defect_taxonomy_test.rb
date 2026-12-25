# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "timeout"
require "tmpdir"
require_relative "../lib/rails_formal/gap_199_defect_taxonomy"

# Issue #199 GAP.199.1 / GAP.199.2: 14-category defect taxonomy, denominator
# accounting, counterexample replay-rate measurement, and strict separation of
# published real defects from neutral artificial mutants.
class Gap199DefectTaxonomyTest < Minitest::Test
  V = RailsFormal::Gap199DefectTaxonomy
  ROOT = File.expand_path("..", __dir__)
  CLI = File.join(ROOT, "tools/gap_199_defect_taxonomy.rb")
  EVIDENCE = File.join(ROOT, "rails_formal/evidence/gap_199_evidence.json")
  RUBY = RbConfig.ruby

  def test_taxonomy_has_14_categories_denominator_coverage_and_neutral_pairs
    assert_equal 14, V::CATEGORIES.length
    assert_equal V::CATEGORIES.sort, V::NEUTRAL_SCENARIOS.keys.sort

    report = V.taxonomy_report(root: ROOT)
    assert_equal 14, report.fetch("total_categories")
    assert_equal V::CATEGORIES.sort, report.fetch("category_ids").sort
    assert_equal V::CATEGORIES.sort, report.fetch("categories").keys.sort

    coverage = report.fetch("coverage")
    assert_equal 14, coverage.fetch("category_denominator")
    assert_equal 14, coverage.fetch("covered_categories")
    assert_equal 14, coverage.fetch("neutral_pair_denominator")
    assert_equal 14, coverage.fetch("neutral_pair_passed")
    assert_equal 0, coverage.fetch("neutral_pair_failed")
    assert_equal 1.0, coverage.fetch("coverage_rate")
    assert_empty coverage.dig("issue_tag_coverage", "missing")
    assert_equal 1, coverage.fetch("real_defect_denominator")
    assert_equal 28, coverage.fetch("artificial_mutant_denominator")

    assert_equal ["RF-DEF-0002"], report.fetch("real_defect_ids")
    assert_includes report.fetch("artificial_mutant_ids"), "RF-DEF-0001"

    assert_operator coverage.fetch("categories_with_real_example"), :>=, 2
    without_real = coverage.fetch("categories_without_real_example_list")
    assert_includes without_real, "time_expiry"
    assert_includes without_real, "privilege_escalation"
    assert_includes without_real, "audit_log_missing"
    assert_includes without_real, "external_integration_idempotency"
    refute_includes without_real, "concurrency"
    refute_includes without_real, "amount_balance"
    assert_includes without_real, "authorization"

    assert_operator coverage.fetch("per_category_tag_count_sum"), :>, coverage.fetch("unique_root_cause_count")
    assert_equal report.fetch("tagged_defects").length, coverage.fetch("unique_root_cause_count")
    assert_equal coverage.fetch("unique_root_cause_count"), coverage.fetch("root_cause_denominator")
    assert_includes coverage.fetch("multi_tag_defect_ids"), "RF-DEF-0002"
    assert_includes coverage.fetch("multi_tag_defect_ids"), "RF-DEF-0001"

    report.fetch("categories").each do |category, row|
      assert_equal V::CATEGORY_METADATA.fetch(category).fetch("label_ja"), row.fetch("label_ja")
      assert_equal V::CATEGORY_METADATA.fetch(category).fetch("issue_tags"), row.fetch("issue_tags")
      assert_equal 1, row.fetch("neutral_pair_denominator")
      pair = row.fetch("neutral_pair")
      assert_equal "passed", pair.fetch("status"), "#{category}: #{pair.inspect}"
      assert_equal 4, pair.fetch("denominator")
      assert_equal 4, pair.fetch("checks_passed")
      assert_equal "violation", pair.dig("cases", "abnormal_buggy", "status")
      assert_equal "safe", pair.dig("cases", "abnormal_fixed", "status")
      assert_equal "safe", pair.dig("cases", "normal_buggy", "status")
      assert_equal "safe", pair.dig("cases", "normal_fixed", "status")
      assert_equal false, pair.fetch("real_defect_counted")
      assert_equal "artificial_mutant", pair.fetch("provenance")
      if row["real_defect_count"].zero?
        assert_equal "none", row.fetch("real_example_status")
        assert_equal true, row.fetch("no_real_example")
        refute_empty row.fetch("no_real_example_note")
      else
        assert_equal "present", row.fetch("real_example_status")
        assert_equal false, row.fetch("no_real_example")
      end
    end

    auth_owner = V.evaluate_neutral_pair("authorization")
    assert_equal "passed", auth_owner.fetch("status")
    assert_equal 4, auth_owner.fetch("cases").length
  end

  def test_real_defect_and_artificial_mutant_separation_and_mixed_rejection
    records = V.load_defect_records(root: ROOT)
    separation = V.separate_defects(records)
    assert_equal true, separation.fetch("cohorts_separated")
    assert_equal true, separation.fetch("mixed_input")
    assert_equal ["RF-DEF-0002"], separation.fetch("real_defect_ids")
    assert_includes separation.fetch("artificial_mutant_ids"), "RF-DEF-0001"
    assert_equal 1, separation.fetch("real_defect_count")
    assert_equal 28, separation.fetch("artificial_mutant_count")
    assert_equal 29, separation.fetch("total")
    assert_equal 0, separation.fetch("artificial_mutant_counted_as_real")
    assert_equal 1, separation.dig("counts", "real_defect")
    assert_equal 28, separation.dig("counts", "artificial_mutant")

    assert_raises(V::InvalidTaxonomy) do
      V.separate_defects(records, reject_mixed: true)
    end

    conflict = {
      "id" => "CONFLICT-1",
      "classification" => "real_defect",
      "provenance" => { "kind" => "neutral_artificial", "real_defect_counted" => false }
    }
    error = assert_raises(V::InvalidTaxonomy) { V.classify_defect(conflict) }
    assert_includes error.message, "conflicts with provenance-derived"

    mixed = { "id" => "MIXED-1", "classification" => "mixed", "provenance" => { "kind" => "mixed" } }
    error = assert_raises(V::InvalidTaxonomy) { V.classify_defect(mixed) }
    assert_includes error.message, "mixed provenance"

    counted = {
      "id" => "COUNTED-1",
      "classification" => "artificial_mutant",
      "provenance" => { "kind" => "neutral_artificial", "real_defect_counted" => true }
    }
    error = assert_raises(V::InvalidTaxonomy) { V.classify_defect(counted) }
    assert_includes error.message, "cannot be counted as a real defect"

    assert_equal "artificial_mutant", V.classify_defect(
      { "id" => "M-1", "provenance" => { "kind" => "neutral_artificial", "real_defect_counted" => false } }
    )
    assert_equal "real_defect", V.classify_defect(
      { "id" => "R-1", "provenance" => { "kind" => "public_oss_source_revision" } }
    )
  end

  def test_replay_rate_counts_only_reproduced_and_preserves_denominator
    frozen = V.freeze_counterexamples
    assert_equal 14, frozen.length
    assert_equal frozen.length, frozen.map { |entry| entry.fetch("frozen_digest") }.uniq.length
    assert(frozen.all? { |entry| entry["expected_buggy_status"] == "violation" })
    assert(frozen.all? { |entry| entry["expected_fixed_status"] == "safe" })
    assert(frozen.all? { |entry| entry["real_defect_counted"] == false })

    report = V.replay_report(root: ROOT)
    assert_equal "threshold_met", report.fetch("status")
    assert_equal 14, report.fetch("numerator")
    assert_equal 14, report.fetch("success_count")
    assert_equal 14, report.fetch("denominator")
    assert_equal 14, report.fetch("counterexample_total")
    assert_equal 1.0, report.fetch("replay_rate")
    assert_equal true, report.fetch("meets_threshold")
    assert_equal 0, report.fetch("non_success_count")
    assert_equal 0, report.fetch("excluded_from_denominator")
    assert_equal 14, report.fetch("rows").count { |row| row["status"] == "reproduced" }

    twenty = Array.new(20) do |index|
      {
        "id" => format("ce-%02d", index),
        "defect_id" => format("d-%02d", index),
        "category" => "authorization",
        "provenance" => "artificial_mutant"
      }
    end

    edge_runner = lambda do |entry|
      value = entry.fetch("id")
      if value == "ce-19"
        { "status" => "timeout", "reproduced" => false }
      else
        { "status" => "reproduced", "reproduced" => true, "same_violation" => true }
      end
    end
    edge = V.replay_counterexamples(twenty, replay_runner: edge_runner, threshold: 0.95)
    assert_equal 19, edge.fetch("success_count")
    assert_equal 20, edge.fetch("denominator")
    assert_equal 0.95, edge.fetch("rate")
    assert_equal true, edge.fetch("meets_threshold")
    assert_equal 1, edge.dig("status_counts", "timeout")
    assert_equal 1, edge.fetch("handoff_to_issue_211").length

    negative_runner = lambda do |entry|
      value = entry.fetch("id")
      if value == "ce-18"
        { "status" => "not_reproduced", "reproduced" => false }
      elsif value == "ce-19"
        { "status" => "timeout", "reproduced" => false }
      else
        { "status" => "reproduced", "reproduced" => true, "same_violation" => true }
      end
    end
    negative = V.replay_counterexamples(twenty, replay_runner: negative_runner, threshold: 0.95)
    assert_equal 18, negative.fetch("success_count")
    assert_equal 18, negative.fetch("numerator")
    assert_equal 20, negative.fetch("denominator")
    assert_equal 0.9, negative.fetch("rate")
    assert_equal false, negative.fetch("meets_threshold")
    assert_equal "threshold_not_met", negative.fetch("status")
    assert_equal 0, negative.fetch("excluded_from_denominator")
    assert_equal 2, negative.fetch("non_success_count")
    assert_equal 1, negative.dig("status_counts", "not_reproduced")
    assert_equal 1, negative.dig("status_counts", "timeout")
    handoff_ids = negative.fetch("handoff_to_issue_211").map { |row| row.fetch("counterexample_id") }
    assert_includes handoff_ids, "ce-18"
    assert_includes handoff_ids, "ce-19"
    assert(negative.fetch("handoff_to_issue_211").all? { |row| row["issue_id"] == 211 })

    raising_runner = lambda do |entry|
      raise Timeout::Error, "simulated counterexample timeout" if entry.fetch("id") == "ce-19"

      { "status" => "reproduced", "reproduced" => true, "same_violation" => true }
    end
    timed_out = V.replay_counterexamples(twenty, replay_runner: raising_runner, threshold: 0.95)
    assert_equal 19, timed_out.fetch("success_count")
    assert_equal 1, timed_out.dig("status_counts", "timeout")
    assert_equal 20, timed_out.fetch("denominator")

    forged_runner = lambda do |_entry|
      { "status" => "timeout", "reproduced" => true }
    end
    forged = V.replay_counterexamples([twenty.first], replay_runner: forged_runner, threshold: 0.95)
    assert_equal 0, forged.fetch("success_count")
    assert_equal 1, forged.fetch("denominator")
    assert_equal false, forged.fetch("meets_threshold")
    assert_equal 1, forged.dig("status_counts", "timeout")

    empty = V.replay_counterexamples([], threshold: 0.95)
    assert_nil empty.fetch("rate")
    assert_equal false, empty.fetch("meets_threshold")
    assert_equal "empty_denominator", empty.fetch("status")
    assert_equal 0, empty.fetch("denominator")
  end

  def test_verify_report_binds_taxonomy_separation_and_replay
    report = V.verify(root: ROOT)
    assert_equal "verified", report.fetch("status"), report.fetch("reason")
    assert_equal 199, report.fetch("issue_id")
    assert_equal 50, report.fetch("parent_issue_id")
    assert_equal "GAP.199", report.fetch("task_id")
    assert_includes report.fetch("work_ids"), "GAP.199.1"
    assert_includes report.fetch("work_ids"), "GAP.199.2"
    assert_equal true, report.fetch("checks").values.all?, report.fetch("checks").inspect
    assert_equal 14, report.dig("taxonomy", "total_categories")
    assert_equal 1, report.dig("separation", "real_defect_count")
    assert_equal 28, report.dig("separation", "artificial_mutant_count")
    assert_equal true, report.dig("replay", "meets_threshold")
    assert_equal report.fetch("frozen_counterexample_count"), report.dig("replay", "denominator")
    assert_equal 14, report.fetch("frozen_counterexample_count")
    assert_operator report.fetch("catalog_counterexample_reference_count"), :>=, 29

    assert_raises(V::InvalidTaxonomy) { V.verify(root: ROOT, reject_mixed: true) }
    assert_raises(V::InvalidTaxonomy) { V.verify(root: ROOT, threshold: 1.5) }
  end

  def test_unknown_category_and_invalid_arguments_are_rejected
    error = assert_raises(V::InvalidTaxonomy) { V.evaluate_neutral_pair("not_a_category") }
    assert_includes error.message, "unknown defect category"

    assert_raises(V::InvalidTaxonomy) { V.replay_counterexamples([], threshold: -0.1) }
    assert_raises(V::InvalidTaxonomy) { V.replay_counterexamples([], threshold: 1.1) }
    assert_raises(V::InvalidTaxonomy) { V.replay_counterexamples([], timeout: 0) }
    assert_raises(V::InvalidTaxonomy) { V.normalize_category!("authorization_omission_mixed") }
  end

  def test_cli_help_commands_output_and_exit_codes
    help_out, help_err, help_status = Open3.capture3(RUBY, CLI, "--help", chdir: ROOT)
    assert_equal 0, help_status.exitstatus
    assert_includes help_out, "tools/gap_199_defect_taxonomy.rb taxonomy"
    assert_includes help_out, "tools/gap_199_defect_taxonomy.rb replay"
    assert_includes help_out, "tools/gap_199_defect_taxonomy.rb verify"
    assert_empty help_err

    taxonomy_out, taxonomy_err, taxonomy_status = Open3.capture3(
      RUBY, "-w", CLI, "taxonomy", "--root", ROOT, chdir: ROOT
    )
    assert_equal 0, taxonomy_status.exitstatus, taxonomy_err
    taxonomy = JSON.parse(taxonomy_out)
    assert_equal "verified", taxonomy.fetch("status")
    assert_equal 14, taxonomy.dig("coverage", "covered_categories")
    assert_equal 14, taxonomy.dig("coverage", "neutral_pair_denominator")

    Dir.mktmpdir("gap199-cli-") do |directory|
      replay_path = File.join(directory, "replay.json")
      _replay_out, replay_err, replay_status = Open3.capture3(
        RUBY, "-w", CLI, "replay", "--root", ROOT, "--threshold", "0.95",
        "--output", replay_path, chdir: ROOT
      )
      assert_equal 0, replay_status.exitstatus, replay_err
      assert File.file?(replay_path)
      replay = JSON.parse(File.read(replay_path, encoding: "utf-8"))
      assert_equal "threshold_met", replay.fetch("status")
      assert_equal true, replay.fetch("meets_threshold")
      assert_operator replay.fetch("replay_rate"), :>=, 0.95
      assert_equal replay.fetch("denominator"), replay.fetch("numerator") + replay.fetch("non_success_count")

      separate_out, separate_err, separate_status = Open3.capture3(
        RUBY, "-w", CLI, "separate", "--root", ROOT, chdir: ROOT
      )
      assert_equal 0, separate_status.exitstatus, separate_err
      separation = JSON.parse(separate_out)
      assert_equal true, separation.fetch("cohorts_separated")
      assert_equal ["RF-DEF-0002"], separation.fetch("real_defect_ids")

      verify_path = File.join(directory, "verify.json")
      _verify_out, verify_err, verify_status = Open3.capture3(
        RUBY, "-w", CLI, "verify", "--root", ROOT, "--threshold", "0.95",
        "--output", verify_path, chdir: ROOT
      )
      assert_equal 0, verify_status.exitstatus, verify_err
      verify = JSON.parse(File.read(verify_path, encoding: "utf-8"))
      assert_equal "verified", verify.fetch("status")
      assert_equal true, verify.dig("replay", "meets_threshold")
      refute_empty verify.dig("taxonomy", "categories")
    end

    _out, _err, unknown_status = Open3.capture3(RUBY, CLI, "bogus", chdir: ROOT)
    assert_equal 2, unknown_status.exitstatus

    _out, _err, bad_option_status = Open3.capture3(
      RUBY, CLI, "replay", "--threshold", "not-a-number", chdir: ROOT
    )
    assert_equal 2, bad_option_status.exitstatus

    invalid_out, invalid_err, invalid_status = Open3.capture3(
      RUBY, CLI, "verify", "--root", ROOT, "--threshold", "1.5", chdir: ROOT
    )
    assert_equal 1, invalid_status.exitstatus
    assert_equal "invalid", JSON.parse(invalid_out).fetch("status")
    refute_empty invalid_err

    mixed_out, mixed_err, mixed_status = Open3.capture3(
      RUBY, CLI, "separate", "--root", ROOT, "--reject-mixed", chdir: ROOT
    )
    assert_equal 1, mixed_status.exitstatus
    assert_equal "invalid", JSON.parse(mixed_out).fetch("status")
    assert_includes mixed_err, "mixed real_defect and artificial_mutant"
  end

  def test_evidence_record_status_and_exit_code_policy
    assert File.file?(EVIDENCE), "missing GAP.199 evidence record"
    evidence = JSON.parse(File.read(EVIDENCE, encoding: "utf-8"))
    assert_equal 1, evidence.fetch("schema_version")
    assert_equal "rails_formal_gap_199_evidence", evidence.fetch("kind")
    assert_equal 199, evidence.fetch("issue_id")
    assert_equal 50, evidence.fetch("parent_issue_id")
    assert_includes evidence.fetch("work_ids"), "GAP.199.1"
    assert_includes evidence.fetch("work_ids"), "GAP.199.2"
    assert_includes ["not_run", "verified", "passed"], evidence.fetch("status")

    commands = evidence.fetch("commands")
    assert commands.is_a?(Array)
    refute_empty commands
    commands.each do |entry|
      assert entry.key?("id"), entry.inspect
      assert entry.key?("command"), entry.inspect
      assert entry.key?("status"), entry.inspect
      assert entry.key?("exit_code"), entry.inspect
      if entry.fetch("status") == "not_run"
        assert_nil entry.fetch("exit_code"), "not_run command must keep nil exit_code: #{entry.inspect}"
      else
        assert_equal 0, entry.fetch("exit_code"),
                     "executed command statuses are only acceptable with exit_code == 0: #{entry.inspect}"
      end
    end

    assert_equal false, evidence.dig("shared_files_modified", "value")
    assert_includes evidence.dig("shared_files_modified", "files"), ".github/workflows/lean_action_ci.yml"
    assert_includes evidence.dig("shared_files_modified", "files"), "scripts/verify_all.sh"
    assert evidence.fetch("test_counts").key?("planned_test_methods")
    assert evidence.fetch("assumptions").is_a?(Array)
    assert evidence.fetch("limits").is_a?(Array)
  end
end
