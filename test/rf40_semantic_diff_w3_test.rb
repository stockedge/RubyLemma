# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/semantic_diff_evidence"
require_relative "../lib/rails_formal/validation"

# RF40.W3 / RF.40.C1: connect semantic diff to old/new source spans, a real
# isolated Rails witness, explicit allowed-spec-change assessment, unverified
# scope, #198/#200 bindings, #84/#95 evidence, PR JSON+Markdown, and existing
# regression execution with fail-closed negative controls.
class Rf40SemanticDiffW3Test < Minitest::Test
  E = RailsFormal::SemanticDiffEvidence
  D = RailsFormal::SemanticDiff
  ROOT = File.expand_path("..", __dir__)
  PLAN = File.join(ROOT, "rails_formal/evidence/rf40_w3_plan.json")
  TOOL = File.join(ROOT, "tools/semantic_diff_evidence.rb")
  FIXTURE = File.join(ROOT, "test/fixtures/spec_views/rf40_w3")

  def plan_document
    JSON.parse(File.read(PLAN, encoding: "utf-8"))
  end

  def deep_copy(value)
    JSON.parse(JSON.generate(value))
  end

  def write_json(path, document)
    FileUtils.mkdir_p(File.dirname(path))
    File.write(path, JSON.pretty_generate(document) + "\n")
  end

  def rel(path)
    File.expand_path(path, ROOT).sub("#{ROOT}/", "").tr("\\", "/")
  end

  def test_runtime_and_extracted_core_are_both_bound_to_the_witness
    plan = plan_document
    Dir.mktmpdir do |root|
      plan.fetch("dependencies").each do |dependency|
        path = dependency.fetch("path")
        FileUtils.mkdir_p(File.dirname(File.join(root, path)))
        FileUtils.cp(File.join(ROOT, path), File.join(root, path))
      end
      %w[neutral_runtime.rb neutral_runtime_core.rb].each do |name|
        path = "lib/rails_formal/#{name}"
        row = plan.fetch("dependencies").find { |dep| dep.fetch("path") == path }
        refute_nil row, path
        copy = File.join(root, path)
        File.open(copy, "ab") { |file| file.write("\n# modified witness dependency\n") }
        blockers = []
        checked = E.verify_dependencies(root, plan, {}, blockers)
        assert_equal ["dependency #{row.fetch('id')} digest mismatch"], blockers
        refute checked.find { |dep| dep.fetch("path") == path }.fetch("verified")
        FileUtils.cp(File.join(ROOT, path), copy)
      end
    end
  end

  def test_rf40_w3_positive_connects_spans_real_witness_pr_198_200_84_95
    report = E.verify(root: ROOT, plan_path: PLAN)

    assert_equal "valid", report.fetch("status"),
                 "blockers=#{report['blockers'].inspect} gaps=#{report['gaps'].inspect}"
    assert_equal 40, report.fetch("issue_id")
    assert_equal "RF.40.C1", report.fetch("criterion_id")
    assert_equal "RF40.W3", report.fetch("task_id")
    assert_equal "RF.40.C1", report.fetch("feature_id")
    assert_equal "ruby", report.fetch("language")
    assert_match(/\A[0-9a-f]{40}\z|\Aunknown\z/, report.fetch("commit"))
    assert_empty report.fetch("blockers")
    assert_empty report.fetch("gaps")
    assert_same report, RailsFormal::Validation.semantic_diff_evidence!(report)

    %w[40.R1 40.R2 40.R3 40.G1 40.G2 RF.40.C1].each do |criterion|
      assert_includes report.fetch("criteria"), criterion
    end
    (E::REQUIRED_REPORT_FIELDS - report.keys).each do |field|
      flunk "missing #95 evidence field #{field}"
    end
    assert_empty report.fetch("axioms")
    assert_equal "not_applicable", report.dig("proof_name_and_type", "status")
    refute_empty report.fetch("assumptions")
    refute_empty report.fetch("TCB")
    refute_empty report.fetch("unmodeled")
    refute_empty report.fetch("limitations")
    report.fetch("input_artifact_hashes").each_value do |digest|
      assert_match(/\A[0-9a-f]{64}\z/, digest)
    end
    report.fetch("output_artifact_hashes").each_value do |digest|
      assert_match(/\A[0-9a-f]{64}\z/, digest)
    end

    # Commands really executed: witness base/head, extraction, and all four
    # existing regression files. No required skip is counted as passed.
    witness_commands = report.fetch("commands").select { |row| row["role"].to_s.start_with?("rails_witness_") }
    assert_equal 2, witness_commands.length
    witness_commands.each do |row|
      assert_equal 0, row.fetch("exit_status")
      assert_equal false, row.fetch("timed_out")
    end
    regression_commands = report.fetch("commands").select { |row| row["role"] == "existing_regression" }
    assert_equal 4, regression_commands.length
    regression_commands.each do |row|
      assert_equal 0, row.fetch("exit_status")
      refute_nil row.fetch("test_counts")
    end
    assert_equal 64, report.dig("test_counts", "runs")
    assert_equal 0, report.dig("test_counts", "failures")
    assert_equal 0, report.dig("test_counts", "errors")
    skips = report.dig("test_counts", "skips")
    assert_operator skips, :<=, 3
    assert_equal report.dig("test_counts", "runs") - skips, report.dig("test_counts", "passed")
    assert_equal 2, report.dig("test_counts", "witness_sides_executed")
    assert_equal 2, report.dig("test_counts", "witness_scenarios")
    if skips.positive?
      assert(report.fetch("unverified_scope").any? { |row| row["kind"] == "regression_skip" })
    else
      refute(report.fetch("unverified_scope").any? { |row| row["kind"] == "regression_skip" })
    end
    assert(report.fetch("unverified_scope").any? { |row| row["kind"] == "finite_domain" })
    assert(report.fetch("unverified_scope").any? { |row| row["kind"] == "proof" })
    assert(report.fetch("unverified_scope").any? { |row| row["kind"] == "issue_84" })

    # Real witness evidence is bound to commits, isolated copy, source files,
    # network denial, expected/actual values, and operation sequences.
    witness = report.fetch("rails_witness")
    assert_equal "performed", witness.fetch("status")
    assert_equal true, witness.fetch("verified")
    saved = D.normalize_rails_witness(JSON.parse(JSON.generate(witness)))
    refute saved.fetch("verified")
    assert_includes saved.fetch("problems"), "missing live execution evidence"
    assert_equal "rails_replay", witness.dig("integrity", "provenance")
    refute_empty witness.dig("integrity", "implementation_commit")
    refute_empty witness.dig("integrity", "model_commit")
    assert_match(/\A[0-9a-f]{64}\z/, witness.dig("integrity", "trace_sha256"))
    assert_equal 3, witness.fetch("diffs").length # expression + guard + update
    assert_equal true, witness.dig("isolation", "isolated_copy")
    assert_equal false, witness.dig("isolation", "original_checkout_modified")
    assert_equal "denied_by_default", witness.dig("isolation", "network")
    assert_equal true, witness.dig("isolation", "network_probe_blocked")
    assert_equal witness.dig("isolation", "base_tree_sha256_before"), witness.dig("isolation", "base_tree_sha256_after")
    assert_equal witness.dig("isolation", "head_tree_sha256_before"), witness.dig("isolation", "head_tree_sha256_after")

    # Source spans are resolved for both sides and differ for changed files.
    spans = report.fetch("source_spans")
    assert_equal "resolved", spans.fetch("status")
    assert_equal true, spans.fetch("complete")
    assert_equal 6, spans.fetch("items").length
    spans.fetch("items").each do |item|
      assert_equal "resolved", item.fetch("status"), item.fetch("id")
      %w[old new].each do |side|
        span = item.fetch(side)
        assert_equal "resolved", span.fetch("status")
        refute span.fetch("path").start_with?("/")
        assert_operator span.fetch("line"), :>=, 1
        assert_match(/\A[0-9a-f]{64}\z/, span.fetch("sha256"))
        assert File.file?(File.join(FIXTURE, side == "old" ? "base" : "head", span.fetch("path")))
      end
    end

    # Spec change is explicit and never replaces review.
    assert_equal "allowed", report.dig("spec_change", "status")
    assert_equal true, report.fetch("allowed_spec_change")
    assert_equal "rf40-w3-neutral-fixture-intent", report.dig("spec_change", "approval_ref")

    # PR JSON + Markdown carry the same bound evidence.
    pr = report.fetch("pr_report")
    assert_equal "review_required_replayed_differences", pr.fetch("status")
    assert_equal "human_review_required", pr.fetch("merge_recommendation")
    assert_equal false, pr.fetch("safe_merge_recommended")
    assert_equal false, pr.fetch("no_change_proven")
    assert_equal true, pr.fetch("allowed_spec_change")
    assert_equal 0, pr.fetch("model_only_differences").length
    confirmed = pr.fetch("implementation_confirmed_differences")
    assert_equal 3, confirmed.length
    assert(confirmed.all? { |row| row.fetch("replay_verified") == true })
    assert(confirmed.all? { |row| row.fetch("source_spans").is_a?(Array) && !row.fetch("source_spans").empty? })
    expression_change = confirmed.find { |row| row["expression"] == "within_limit" }
    refute_nil expression_change
    assert_equal "allow_to_deny", expression_change.fetch("change")
    assert_equal({ "amount" => 100 }, expression_change.fetch("environment"))
    assert_equal true, expression_change.fetch("old")
    assert_equal false, expression_change.fetch("new")
    guard_change = confirmed.find { |row| row["operation"] == "approve" && row["change"] == "deny_to_allow" }
    refute_nil guard_change
    assert_equal({ "role" => "manager", "tenant_id" => 2 }, guard_change.fetch("environment"))
    update_change = confirmed.find { |row| row["operation"] == "approve" && row["change"] == "state_update_changed" }
    refute_nil update_change
    assert_equal({ "used" => 0, "actor_id" => 4 }, update_change.fetch("environment"))
    assert_equal "deny_to_allow", guard_change.dig("replay_evidence", "change")
    refute_empty guard_change.dig("replay_evidence", "sequence")

    markdown = report.fetch("pr_markdown")
    [
      "review_required_replayed_differences", "human_review_required",
      "Spec change assessment", "Source spans (base/head)", "Real Rails witness",
      "Unverified scope", "rf40-w3-neutral-fixture-intent", "approve", "within_limit", "amount"
    ].each do |needle|
      assert_includes markdown, needle
    end
    refute_includes JSON.generate(report), ROOT.tr("\\", "/")

    # #198/#200/#84/#95 connections and output digests.
    issue_198 = report.dig("connections", "issue_198")
    assert_equal "connected", issue_198.fetch("status")
    assert_equal Digest::SHA256.file(File.join(ROOT, "rails_formal/assurance/neutral_rails_demo_expectations.json")).hexdigest,
                 issue_198.fetch("expectations_sha256")
    issue_200 = report.dig("connections", "issue_200")
    assert_equal "connected", issue_200.fetch("status")
    assert_equal 1, issue_200.fetch("candidate_count")
    assert_equal 4, issue_200.fetch("site_spans").length
    assert_equal %w[within_limit_controller within_limit_model within_limit_policy within_limit_service].sort,
                 issue_200.fetch("linked_source_span_ids").sort
    assert_equal ["proposal_only"], issue_200.fetch("candidate_statuses")
    assert_equal "not_evaluated_by_this_task", report.dig("connections", "issue_84", "close_eligibility")
    assert_equal true, report.dig("connections", "issue_95", "required_fields_present")
    assert_equal true, report.dig("connections", "issue_95", "native_execution")
    assert_equal Digest::SHA256.hexdigest(JSON.pretty_generate(pr) + "\n"),
                 report.dig("output_artifact_hashes", "pr_report_json_sha256")
    assert_equal Digest::SHA256.hexdigest(markdown + "\n"),
                 report.dig("output_artifact_hashes", "pr_report_markdown_sha256")

    # Every input digest is bound to an actual file.
    report.fetch("input_artifact_hashes").each do |path, digest|
      absolute = File.join(ROOT, path)
      assert File.file?(absolute), "missing input #{path}"
      assert_equal Digest::SHA256.file(absolute).hexdigest, digest, path
    end
  end

  def test_empty_domain_blocks_pr_and_evidence_is_rejected
    Dir.mktmpdir("rf40-w3-empty-domain-", ROOT) do |directory|
      empty_domains = {
        "within_limit" => { "amount" => [] },
        "not_self_approved" => { "actor_id" => [1], "owner_id" => [1] },
        "approve" => { "role" => ["manager"], "tenant_id" => [], "used" => [0], "actor_id" => [4] }
      }
      domains_path = File.join(directory, "domains.json")
      write_json(domains_path, empty_domains)
      plan = plan_document
      plan["domains_path"] = rel(domains_path)
      plan["domains_sha256"] = Digest::SHA256.file(domains_path).hexdigest
      report = E.verify(root: ROOT, plan: plan, run_regressions: false)
      assert_equal "rejected", report.fetch("status")
      assert_equal false, report.dig("pr_report", "safe_merge_recommended")
      assert_equal false, report.dig("pr_report", "no_change_proven")
      assert_equal "blocked_incomplete", report.dig("pr_report", "status")
      assert(report.fetch("blockers").any? { |line| line.include?("existing regression tests were not executed") })
      assert(report.fetch("blockers").any? { |line| line.include?("PR report expectation mismatch") })
      refute_equal "valid", report.fetch("status")
    end
  end

  def test_witness_expectation_mismatch_is_reported_as_counterexample_and_rejected
    Dir.mktmpdir("rf40-w3-witness-mismatch-", ROOT) do |directory|
      expectations = JSON.parse(File.read(File.join(FIXTURE, "witness_expectations.json"), encoding: "utf-8"))
      expectations["expected"]["boundary_amount_100"]["head"]["value"] = true
      expectations_path = File.join(directory, "witness_expectations.json")
      write_json(expectations_path, expectations)
      plan = plan_document
      plan["expectations_path"] = rel(expectations_path)
      plan["expectations_sha256"] = Digest::SHA256.file(expectations_path).hexdigest
      report = E.verify(root: ROOT, plan: plan, run_regressions: false)
      assert_equal "rejected", report.fetch("status")
      refute_equal "performed", report.dig("rails_witness", "status")
      assert_equal false, report.dig("rails_witness", "verified")
      assert(report.fetch("counterexamples").any? do |row|
        row["kind"] == "real_rails_witness_expectation_mismatch" &&
          row["scenario"] == "boundary_amount_100" && row.dig("mismatch", "field") == "value"
      end)
      assert_empty report.dig("pr_report", "implementation_confirmed_differences")
      refute report.dig("pr_report", "safe_merge_recommended")
    end
  end

  def test_missing_source_span_and_stale_digest_fail_closed
    Dir.mktmpdir("rf40-w3-span-mismatch-", ROOT) do |directory|
      plan = plan_document
      plan["source_spans"].first["new"]["pattern"] = "amount <= 999999"
      plan["expectations_sha256"] = "0" * 64
      report = E.verify(root: ROOT, plan: plan, run_regressions: false)
      assert_equal "rejected", report.fetch("status")
      assert_equal "incomplete", report.dig("source_spans", "status")
      assert(report.fetch("blockers").any? { |line| line.include?("pattern not found") })
      assert(report.fetch("blockers").any? { |line| line.include?("witness expectations digest mismatch") })
      assert_equal false, report.dig("pr_report", "safe_merge_recommended")
      assert_equal false, report.dig("pr_report", "no_change_proven")
      refute_equal "valid", report.fetch("status")
    end
  end

  def test_self_reported_rails_witness_and_fake_replay_do_not_confirm_differences
    forged = D.normalize_rails_witness(
      "performed" => true, "status" => "reproduced", "provenance" => "live_execution",
      "implementation_commit" => "a" * 40, "model_commit" => "b" * 40, "trace_sha256" => "c" * 64,
      "commands" => [{ "command" => ["ruby", "fake.rb"], "exit_status" => 1, "timed_out" => true }],
      "isolation" => { "isolated_copy" => true, "original_checkout_modified" => true,
                       "network" => "denied_by_default", "network_probe_blocked" => false },
      "sequence" => [],
      "diffs" => [{ "action" => "approve", "change" => "deny_to_allow", "environment" => { "role" => "manager" } }]
    )
    assert_equal false, forged.fetch("verified")
    refute_equal "performed", forged.fetch("status")
    refute_empty forged.fetch("problems")

    old_document = { "expressions" => [], "invariants" => [],
                     "operations" => [{ "id" => "approve", "from" => "pending", "to" => "approved",
                                        "guard" => "role == \"manager\" and tenant_id == 1",
                                        "updates" => { "used" => "used + 1" } }] }
    new_document = { "expressions" => [], "invariants" => [],
                     "operations" => [{ "id" => "approve", "from" => "pending", "to" => "approved",
                                        "guard" => "role == \"manager\"",
                                        "updates" => { "used" => "used + 1", "approved_by" => "actor_id" } }] }
    valid_replay = {
      "performed" => true, "status" => "reproduced", "provenance" => "rails_replay",
      "implementation_commit" => "a" * 40, "model_commit" => "b" * 40, "trace_sha256" => "c" * 64,
      "commands" => [{ "command" => ["ruby", "witness.rb"], "exit_status" => 0, "timed_out" => false }],
      "isolation" => { "isolated_copy" => true, "original_checkout_modified" => false,
                       "network" => "denied_by_default", "network_probe_blocked" => true },
      "sequence" => ["seed", "approve"],
      "diffs" => [{
        "action" => "approve", "change" => "deny_to_allow",
        "environment" => { "role" => "member", "tenant_id" => 2 },
        "expected" => false, "actual" => true
      }]
    }
    report = D.pr_report(old_document, new_document,
                         domains: { "approve" => { "role" => %w[manager member], "tenant_id" => [1, 2],
                                                    "used" => [0], "actor_id" => [4] } },
                         rails_witness: valid_replay,
                         allowed_spec_change: { "allowed" => true, "reason" => "" })
    assert_equal "blocked_incomplete", report.fetch("status")
    assert_empty report.fetch("implementation_confirmed_differences")
    refute_empty report.fetch("model_only_differences")
    assert_equal "unassessed", report.dig("spec_change", "status")
    assert_equal false, report.fetch("allowed_spec_change")
    assert_equal "blocked", report.fetch("merge_recommendation")
    refute report.fetch("safe_merge_recommended")
    markdown = D.to_markdown(report)
    assert_includes markdown, "Spec change assessment"
    assert_includes markdown, "unassessed"
  end

  def test_cli_help_invalid_options_and_positive_writes_pr_json_markdown_and_evidence
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, "--help", chdir: ROOT)
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "Issue #40 RF40.W3 / RF.40.C1"
    assert_includes stdout, "Exit codes: 0 valid, 1 incomplete/rejected, 2 invalid input/options, 124 timeout."

    _out, err, missing_output = Open3.capture3(RbConfig.ruby, TOOL, "verify", "--root", ROOT, chdir: ROOT)
    assert_equal 2, missing_output.exitstatus
    assert_includes err, "--output PATH is required"

    _out, err, bad_command = Open3.capture3(RbConfig.ruby, TOOL, "bogus", chdir: ROOT)
    assert_equal 2, bad_command.exitstatus
    assert_includes err, "unknown command"

    _out, err, bad_timeout = Open3.capture3(
      RbConfig.ruby, TOOL, "verify", "--root", ROOT, "--output", File.join(ROOT, "unused.json"), "--timeout", "0",
      chdir: ROOT
    )
    assert_equal 2, bad_timeout.exitstatus
    assert_includes err, "timeout must be a positive integer"

    Dir.mktmpdir("rf40-w3-cli-", ROOT) do |directory|
      output = File.join(directory, "evidence.json")
      pr_json = File.join(directory, "pr_report.json")
      pr_markdown = File.join(directory, "pr_report.md")
      out, err, cli_status = Open3.capture3(
        RbConfig.ruby, TOOL, "verify", "--root", ROOT, "--plan", PLAN,
        "--output", output, "--pr-json", pr_json, "--pr-markdown", pr_markdown,
        "--timeout", "300", chdir: ROOT
      )
      assert_equal 0, cli_status.exitstatus, "#{out[0, 2000]}\n#{err}"
      summary = JSON.parse(out)
      assert_equal "valid", summary.fetch("status")
      report = JSON.parse(File.read(output, encoding: "utf-8"))
      assert_same report, RailsFormal::Validation.semantic_diff_evidence!(report)
      assert_equal report.fetch("pr_report"), JSON.parse(File.read(pr_json, encoding: "utf-8"))
      assert_equal report.fetch("pr_markdown") + "\n", File.read(pr_markdown, encoding: "utf-8")
      assert_equal Digest::SHA256.file(pr_json).hexdigest,
                   report.dig("output_artifact_hashes", "pr_report_json_sha256")
      assert_equal Digest::SHA256.file(pr_markdown).hexdigest,
                   report.dig("output_artifact_hashes", "pr_report_markdown_sha256")

      _out, err, missing_plan = Open3.capture3(
        RbConfig.ruby, TOOL, "verify", "--root", ROOT,
        "--plan", File.join(directory, "missing-plan.json"),
        "--output", File.join(directory, "bad.json"), chdir: ROOT
      )
      assert_equal 2, missing_plan.exitstatus
      refute_empty err
    end
  end
end
