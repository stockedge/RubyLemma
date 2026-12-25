# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/spec_views"
require_relative "../lib/rails_formal/spec_views_evidence"
require_relative "../lib/rails_formal/validation"

class Rf39W3Test < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  V = RailsFormal::SpecViews
  E = RailsFormal::SpecViewsEvidence
  W2 = "test/fixtures/spec_views/rf39_w2"
  W3 = "test/fixtures/spec_views/rf39_w3"
  TOOL = File.join(ROOT, "tools", "spec_views.rb")
  EVIDENCE_TOOL = File.join(ROOT, "tools", "spec_views_evidence.rb")

  def read_json(relative_path)
    JSON.parse(File.read(File.join(ROOT, relative_path), encoding: "utf-8"))
  end

  def run_tool(tool, *arguments)
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, tool, *arguments, chdir: ROOT)
    [stdout, stderr, status.exitstatus]
  end

  def expectations
    read_json("#{W3}/independent_expectations.json")
  end

  def canonical_map
    model = read_json("#{W2}/missing_transition_model.json")
    refinement = read_json("#{W2}/refinement.json")
    plan = read_json("#{W2}/plan.json")
    expected = read_json("#{W2}/expected_outcomes.json")
    outcomes = expected.fetch("rows").to_h { |row| [row.fetch("actor"), row.fetch("outcomes")] }
    ir = read_json("#{W2}/authorization_ir.json").merge(
      "evaluator" => lambda do |actor, action, _owner|
        outcomes.fetch(actor.fetch("label")).fetch(action)
      end
    )
    quint_path = "#{W2}/missing_transition.qnt"
    quint = V::QuintModel.parse(File.read(File.join(ROOT, quint_path), encoding: "utf-8"), path: quint_path)
    V::SpecificationMap.new(
      model: model, refinement: refinement, plan: plan, quint: quint,
      root: ROOT, authorization_ir: ir
    ).to_h
  end

  def test_cli_help_and_invalid_options_fail_closed
    stdout, stderr, code = run_tool(TOOL, "render", "--help")
    assert_equal 0, code, stderr
    assert_includes stdout, "RF39.W3"

    stdout, stderr, code = run_tool(TOOL, "query", "--help")
    assert_equal 0, code, stderr
    assert_includes stdout, "permission:<actor>:<action>"

    _stdout, stderr, code = run_tool(TOOL, "render")
    assert_equal 2, code
    assert_includes stderr, "--input is required"

    _stdout, stderr, code = run_tool(TOOL, "query", "--input", "test/fixtures/spec_views/simulator_model.json")
    assert_equal 2, code
    assert_includes stderr, "--question is required"

    stdout, stderr, code = run_tool(EVIDENCE_TOOL, "--help")
    assert_equal 0, code, stderr
    assert_includes stdout, "Issue #39 RF39.W3"
    assert_includes stdout, "RF.39.C1"
    assert_includes stdout, "#84/#95"
    assert_includes stdout, "#198/#43"

    _stdout, stderr, code = run_tool(EVIDENCE_TOOL, "--root", ROOT)
    assert_equal 2, code
    assert_includes stderr, "--output FILE is required"

    Dir.mktmpdir("rf39-w3-options-") do |dir|
      output = File.join(dir, "report.json")
      _stdout, stderr, code = run_tool(EVIDENCE_TOOL, "--root", ROOT, "--output", output, "--timeout", "0")
      assert_equal 2, code
      assert_includes stderr, "timeout must be a positive integer"

      _stdout, stderr, code = run_tool(EVIDENCE_TOOL, "--root", File.join(dir, "missing"), "--output", output)
      assert_equal 2, code
      assert_includes stderr, "repository root does not exist"
    end
  end

  def test_canonical_json_renders_markdown_diagrams_and_source_linked_qa_deterministically
    Dir.mktmpdir("rf39-w3-render-") do |dir|
      json_path = File.join(dir, "map.json")
      markdown_path = File.join(dir, "map.md")
      state_path = File.join(dir, "state.mmd")
      permission_path = File.join(dir, "permissions.mmd")
      qa_path = File.join(dir, "qa.json")
      qa_md_path = File.join(dir, "qa.md")
      report_path = File.join(dir, "render.json")
      map_data = canonical_map
      File.write(json_path, JSON.pretty_generate(map_data) + "\n")

      stdout, stderr, code = run_tool(
        TOOL, "render", "--input", json_path, "--markdown", markdown_path,
        "--state-diagram", state_path, "--permission-diagram", permission_path,
        "--qa", qa_path, "--qa-markdown", qa_md_path, "--output", report_path
      )
      assert_equal 0, code, "#{stdout}\n#{stderr}"
      report = JSON.parse(File.read(report_path))
      assert_equal "rendered", report.fetch("status")
      assert_equal 1, report.fetch("input").fetch("schema_version")
      assert_equal Digest::SHA256.file(json_path).hexdigest, report.fetch("input").fetch("input_sha256")
      assert_equal map_data.fetch("source_sha256"), Digest::SHA256.file(File.join(ROOT, "#{W2}/missing_transition_model.json")).hexdigest

      markdown = File.read(markdown_path)
      expectations.fetch("permission").fetch("required_markdown_sections").each do |section|
        assert_includes markdown, section
      end
      assert_includes markdown, "Canonical JSON: `rails_formal_specification_map`"
      assert_includes markdown, "#198"
      assert_includes markdown, "#43"
      assert_includes markdown, "sha256"

      state = File.read(state_path)
      assert_includes state, "stateDiagram-v2"
      assert_includes state, "[*] --> pending"
      assert_includes state, "pending --> pending: advance (may) [stage == 0]"
      assert_includes state, "completeness=complete"
      refute_includes state, "--> none"

      permissions_diagram = File.read(permission_path)
      assert_includes permissions_diagram, "flowchart LR"
      assert_includes permissions_diagram, "Source: test/fixtures/spec_views/rf39_w2/authorization_ir.json"
      assert_includes permissions_diagram, "consistency: consistent_on_sampled_domain"
      assert_includes permissions_diagram, "scope: finite_sampled_domain_only"
      assert_includes permissions_diagram, "general_guarantee: false"

      qa = JSON.parse(File.read(qa_path))
      assert_equal "rails_formal_specification_qa", qa.fetch("kind")
      assert_equal 72, qa.fetch("permission_questions").length
      assert_equal 2, qa.fetch("transition_questions").length
      %w[#198 #43 #39].each { |issue| assert_includes qa.fetch("related_issues"), issue }
      qa.fetch("permission_questions").each do |entry|
        refute_nil entry.dig("source", "path")
        assert_match(/\A[0-9a-f]{64}\z/, entry.dig("source", "declared_sha256").to_s)
        assert_equal false, entry.dig("scope", "general_guarantee")
        assert_includes entry.fetch("issue_links"), "#198"
        assert_includes entry.fetch("issue_links"), "#43"
      end
      qa.fetch("transition_questions").each do |entry|
        refute_nil entry.dig("source", "path")
        assert_match(/\A[0-9a-f]{64}\z/, entry.dig("source", "sha256").to_s)
      end

      qa_markdown = File.read(qa_md_path)
      assert_includes qa_markdown, "## Permission questions"
      assert_includes qa_markdown, "## Transition questions"
      assert_includes qa_markdown, "permission:tenant-a/admin/non-owner/active:approve"
      assert_includes qa_markdown, "transition:pending->pending:advance"
      assert_includes qa_markdown, "sha256"

      # Deterministic re-render produces byte-identical outputs solely from JSON.
      first_markdown = File.read(markdown_path)
      first_state = File.read(state_path)
      first_permissions = File.read(permission_path)
      _stdout, stderr, code = run_tool(
        TOOL, "render", "--input", json_path, "--markdown", markdown_path,
        "--state-diagram", state_path, "--permission-diagram", permission_path,
        "--output", report_path
      )
      assert_equal 0, code, stderr
      assert_equal first_markdown, File.read(markdown_path)
      assert_equal first_state, File.read(state_path)
      assert_equal first_permissions, File.read(permission_path)

      # Tampering the JSON changes the rendered answer, proving JSON is the
      # canonical source rather than a recomputation from fixture files.
      tampered = JSON.parse(File.read(json_path))
      target_row = tampered.fetch("permission_matrix").fetch("rows").find do |row|
        row["actor"] == "tenant-a/admin/non-owner/active"
      end
      target_row.fetch("outcomes")["approve"] = "denied"
      target_row.fetch("actions")["approve"] = false
      tampered["initial_states"] = ["done"]
      tampered["source"] = "does/not/exist/neutral_model.json"
      tampered["quint"]["path"] = "does/not/exist/neutral.qnt"
      tampered_path = File.join(dir, "tampered.json")
      File.write(tampered_path, JSON.pretty_generate(tampered))
      tampered_qa_path = File.join(dir, "tampered_qa.json")
      tampered_md_path = File.join(dir, "tampered.md")
      _stdout, stderr, code = run_tool(
        TOOL, "render", "--input", tampered_path, "--qa", tampered_qa_path,
        "--markdown", tampered_md_path, "--output", report_path
      )
      assert_equal 0, code, stderr
      tampered_qa = JSON.parse(File.read(tampered_qa_path))
      entry = tampered_qa.fetch("permission_questions").find do |item|
        item["id"] == "permission:tenant-a/admin/non-owner/active:approve"
      end
      refute_nil entry
      assert_equal "denied", entry.fetch("answer")
      assert_includes File.read(tampered_md_path), "  [*] --> done"
      refute_includes File.read(tampered_md_path), "  [*] --> pending"
    end
  end

  def test_qa_matches_independent_expectations_and_query_reports_unknown_not_success
    Dir.mktmpdir("rf39-w3-qa-") do |dir|
      map_path = File.join(dir, "map.json")
      File.write(map_path, JSON.pretty_generate(canonical_map) + "\n")
      renderer = V::SpecificationMapRenderer.new(JSON.parse(File.read(map_path)))
      qa = renderer.qa_document

      expected_outcomes = read_json("#{W2}/expected_outcomes.json")
      actual = qa.fetch("permission_questions").to_h { |entry| [[entry["actor"], entry["action"]], entry["answer"]] }
      expected_outcomes.fetch("rows").each do |row|
        row.fetch("outcomes").each do |action, answer|
          assert_equal answer, actual.fetch([row.fetch("actor"), action]), "independent outcome mismatch #{row['actor']} #{action}"
        end
      end

      expectations.fetch("permission").fetch("representative_answers").each do |sample|
        entry = qa.fetch("permission_questions").find { |item| item["id"] == sample.fetch("id") }
        refute_nil entry
        assert_equal sample.fetch("answer"), entry.fetch("answer")
        Array(sample["condition_contains"]).each do |part|
          assert_includes entry.fetch("condition"), part
        end
      end

      expectations.fetch("transition").fetch("expected_questions").each do |expected|
        entry = qa.fetch("transition_questions").find { |item| item["id"] == expected.fetch("id") }
        refute_nil entry, "missing transition question #{expected['id']}"
        assert_equal expected.fetch("answer"), entry.fetch("answer")
        if expected["modality"]
          assert_equal expected["modality"], entry["modality"]
          assert_equal expected["from_concrete"], entry.dig("witness", "from_concrete")
          assert_equal expected["to_concrete"], entry.dig("witness", "to_concrete")
          assert_equal expected["guard"], entry["guard"]
        end
        assert_equal expected.fetch("source_path"), entry.dig("source", "path")
        assert_equal expected.fetch("source_sha256"), entry.dig("source", "sha256")
      end

      answer_path = File.join(dir, "answer.json")
      stdout, stderr, code = run_tool(
        TOOL, "query", "--input", map_path,
        "--question", "transition:pending->pending:advance", "--output", answer_path
      )
      assert_equal 0, code, "#{stdout}\n#{stderr}"
      answer = JSON.parse(File.read(answer_path))
      assert_equal "found", answer.fetch("status")
      assert_equal "may_reach", answer.dig("question", "answer")
      assert_equal({ "stage" => 0 }, answer.dig("question", "witness", "from_concrete"))
      assert_equal({ "stage" => 1 }, answer.dig("question", "witness", "to_concrete"))

      unknown_path = File.join(dir, "unknown.json")
      _stdout, _stderr, code = run_tool(
        TOOL, "query", "--input", map_path,
        "--question", "permission:tenant-a/member/owner/legacy:view", "--output", unknown_path
      )
      assert_equal 3, code
      unknown = JSON.parse(File.read(unknown_path))
      assert_equal "unknown", unknown.fetch("status")
      assert_equal "unknown", unknown.dig("question", "answer")
      assert_equal "unknown_not_verified", unknown.dig("question", "scope", "verification_status")

      not_found_path = File.join(dir, "not_found.json")
      _stdout, _stderr, code = run_tool(
        TOOL, "query", "--input", map_path, "--question", "permission:nobody:nothing", "--output", not_found_path
      )
      assert_equal 3, code
      assert_equal "not_found", JSON.parse(File.read(not_found_path)).fetch("status")
    end
  end

  def test_invalid_canonical_json_and_empty_domain_fail_closed
    Dir.mktmpdir("rf39-w3-invalid-") do |dir|
      bad = canonical_map
      bad["permission_matrix"]["rows"] = []
      bad["permission_matrix"]["actions"] = []
      bad_path = File.join(dir, "empty_domain.json")
      File.write(bad_path, JSON.pretty_generate(bad) + "\n")
      invalid_report_path = File.join(dir, "report.json")
      stdout, _stderr, code = run_tool(TOOL, "render", "--input", bad_path, "--output", invalid_report_path)
      assert_equal 1, code
      report = JSON.parse(File.read(invalid_report_path))
      assert_equal "invalid", report.fetch("status")
      assert(report.fetch("issues").any? { |issue| issue.include?("domain is empty") })

      mismatch = canonical_map
      mismatch["kind"] = "something_else"
      mismatch_path = File.join(dir, "wrong_kind.json")
      File.write(mismatch_path, JSON.pretty_generate(mismatch) + "\n")
      _stdout, stderr, code = run_tool(TOOL, "render", "--input", mismatch_path)
      assert_equal 1, code
      assert_includes stderr, "unexpected specification map kind"

      malformed = File.join(dir, "malformed.json")
      File.write(malformed, "{ not json")
      _stdout, stderr, code = run_tool(TOOL, "render", "--input", malformed)
      assert_equal 2, code
      assert_includes stderr, "cannot read canonical JSON"
    end
  end

  def test_evidence_tool_binds_w1_w3_commands_digests_expectations_and_unmet_items
    Dir.mktmpdir("rf39-w3-evidence-") do |dir|
      output = File.join(dir, "report.json")
      artifacts = File.join(dir, "artifacts")
      stdout, stderr, code = run_tool(
        EVIDENCE_TOOL, "--root", ROOT, "--output", output, "--execute",
        "--timeout", "120", "--repository", "rf39-w3-neutral",
        "--artifacts-dir", artifacts
      )
      assert_equal 0, code, "#{stdout}\n#{stderr}"
      report = JSON.parse(File.read(output))
      assert_same report, RailsFormal::Validation.spec_views_evidence!(report)
      assert_equal "valid", report.fetch("status")
      assert_equal 39, report.fetch("issue_id")
      assert_equal "RF39.W3", report.fetch("task_id")
      assert_equal "RF.39.C1", report.fetch("feature_id")
      %w[RF39.W1 RF39.W2 RF39.W3 RF.39.C1].sort.each { |criterion| assert_includes report.fetch("criteria"), criterion }
      %w[#84 #95 #198 #43].each { |issue| assert_includes report.fetch("related_issues"), issue }
      %w[RF39.W1 RF39.W2 RF39.W3].each do |task|
        assert report.dig("bindings", "targets").key?(task)
        rows = report.dig("bindings", "targets", task)
        refute_empty rows
        rows.each do |row|
          assert row.fetch("exists"), row.fetch("path")
          assert_equal Digest::SHA256.file(File.join(ROOT, row.fetch("path"))).hexdigest, row.fetch("sha256")
        end
      end
      assert_equal "test/fixtures/spec_views/rf39_w3/independent_expectations.json",
                   report.dig("bindings", "independent_expectations", 0, "path")
      assert_equal false, report.dig("bindings", "independent_expectations", 0, "generated_by_implementation")

      assert_equal "passed", report.dig("canonical_json", "status")
      assert_equal true, report.dig("canonical_json", "deterministic_rerender")
      assert_equal "passed", report.dig("independent_expectations_check", "status")
      assert_empty report.dig("independent_expectations_check", "mismatches")
      assert_empty report.dig("independent_expectations_check", "empty_domains")

      observations = report.fetch("observations")
      assert_equal 72, observations.fetch("permission_question_count")
      assert_equal 3, observations.fetch("permission_action_count")
      assert_equal 24, observations.fetch("permission_actor_count")
      assert_equal 24, observations.fetch("unknown_permission_answers")
      assert_equal 2, observations.fetch("transition_question_count")
      assert_equal 1, observations.fetch("unverified_transition_answers")
      assert_equal true, observations.fetch("all_answers_have_source")
      assert_empty observations.fetch("empty_domains")
      assert_empty observations.fetch("self_declared_promotions")
      assert_includes observations.fetch("source_paths"), "#{W2}/authorization_ir.json"
      assert_includes observations.fetch("source_paths"), "#{W2}/missing_transition.qnt"
      assert_includes observations.fetch("source_paths"), "#{W2}/missing_transition_model.json"

      execution = report.fetch("execution")
      assert_equal "executed", execution.fetch("mode")
      assert_equal true, execution.fetch("all_executed")
      assert_equal true, execution.fetch("all_passed")
      assert_equal "passed", execution.fetch("status")
      assert_operator execution.fetch("commands").length, :>=, 5
      execution.fetch("commands").each do |command|
        assert_equal "passed", command.fetch("status"), command.inspect
        assert_equal 0, command.fetch("exit_code")
        assert_match(/\A[0-9a-f]{64}\z/, command.fetch("stdout_sha256"))
        assert_match(/\A[0-9a-f]{64}\z/, command.fetch("stderr_sha256"))
        if command["test_summary"]
          assert_operator command.dig("test_summary", "runs"), :>, 0
          assert_equal 0, command.dig("test_summary", "failures")
          assert_equal 0, command.dig("test_summary", "errors")
          assert_equal 0, command.dig("test_summary", "skips")
        end
      end
      assert(execution.fetch("commands").any? { |command| command["id"] == "RF39.W1.regression" })
      assert(execution.fetch("commands").any? { |command| command["id"] == "RF39.W2.regression" })
      assert(execution.fetch("commands").any? { |command| command["id"] == "RF39.W3.cli_render" })

      report.fetch("artifacts").fetch("output_artifacts").each do |artifact|
        path = File.join(artifacts, artifact.fetch("path"))
        assert File.file?(path), "missing artifact #{artifact['path']}"
        assert_equal Digest::SHA256.file(path).hexdigest, artifact.fetch("sha256")
      end
      report.fetch("inputs").fetch("artifacts").each do |artifact|
        path = File.join(ROOT, artifact.fetch("path"))
        assert File.file?(path), "missing input artifact #{artifact['path']}"
        assert_equal Digest::SHA256.file(path).hexdigest, artifact.fetch("sha256")
      end

      proof = report.fetch("proof")
      assert_equal "not_proved", proof.fetch("proof_status")
      assert_empty proof.fetch("theorems")
      refute_empty proof.fetch("assumptions")
      refute_empty proof.fetch("tcb")
      refute_empty proof.fetch("unmet")
      assert proof.fetch("unmet").join("\n").include?("Lean")

      # No absolute developer/temp paths may leak into the evidence report.
      encoded = JSON.generate(report)
      refute_includes encoded, dir.tr("\\", "/")
      refute_includes encoded, ROOT.tr("\\", "/")
      assert_equal "bound", report.dig("criterion_status", "RF.39.C1", "status")
    end
  end

  def test_evidence_without_execute_is_not_success_and_mismatched_expectations_fail_closed
    Dir.mktmpdir("rf39-w3-evidence-negative-") do |dir|
      output = File.join(dir, "not-executed.json")
      _stdout, stderr, code = run_tool(EVIDENCE_TOOL, "--root", ROOT, "--output", output)
      assert_equal 1, code, stderr
      report = JSON.parse(File.read(output))
      assert_equal "not_executed", report.fetch("status")
      assert_equal "not_run", report.dig("execution", "mode")
      assert_equal false, report.dig("execution", "all_executed")
      assert_equal "not_run", report.dig("criterion_status", "RF39.W3", "status")
      assert_equal "incomplete", report.dig("criterion_status", "RF.39.C1", "status")
      assert_same report, RailsFormal::Validation.spec_views_evidence!(report)

      bad_expectations = read_json("#{W3}/independent_expectations.json")
      bad_expectations.fetch("permission").fetch("representative_answers").first["answer"] = "denied"
      bad_path = File.join(dir, "bad_expectations.json")
      File.write(bad_path, JSON.pretty_generate(bad_expectations) + "\n")
      bad_output = File.join(dir, "bad.json")
      _stdout, stderr, code = run_tool(
        EVIDENCE_TOOL, "--root", ROOT, "--output", bad_output, "--execute",
        "--timeout", "120", "--expectations", bad_path
      )
      assert_equal 1, code, stderr
      bad = JSON.parse(File.read(bad_output))
      assert_equal "invalid", bad.fetch("status")
      assert_equal "failed", bad.dig("independent_expectations_check", "status")
      assert(bad.dig("independent_expectations_check", "mismatches").any? { |m| m.include?("tenant-a/admin/non-owner/active:approve") })

      tampered_expectations = read_json("#{W3}/independent_expectations.json")
      tampered_expectations["kind"] = "wrong"
      tampered_path = File.join(dir, "wrong_kind.json")
      File.write(tampered_path, JSON.pretty_generate(tampered_expectations))
      _stdout, stderr, code = run_tool(
        EVIDENCE_TOOL, "--root", ROOT, "--output", File.join(dir, "wrong.json"), "--expectations", tampered_path
      )
      assert_equal 2, code
      assert_includes stderr, "expectations kind is invalid"
    end
  end

  def test_validation_rejects_tampered_status_failures_empty_domains_and_self_declared_promotion
    Dir.mktmpdir("rf39-w3-validation-") do |dir|
      output = File.join(dir, "report.json")
      _stdout, stderr, code = run_tool(
        EVIDENCE_TOOL, "--root", ROOT, "--output", output, "--execute", "--timeout", "120"
      )
      assert_equal 0, code, stderr
      good = JSON.parse(File.read(output))

      tampered = JSON.parse(JSON.generate(good))
      tampered["issues"] = ["self-declared issue"]
      assert_raises(ArgumentError) { RailsFormal::Validation.spec_views_evidence!(tampered) }

      tampered = JSON.parse(JSON.generate(good))
      tampered.fetch("execution").fetch("commands").first["exit_code"] = 1
      assert_raises(ArgumentError) { RailsFormal::Validation.spec_views_evidence!(tampered) }

      tampered = JSON.parse(JSON.generate(good))
      tampered.fetch("execution").fetch("commands").first["test_summary"]["skips"] = 1
      assert_raises(ArgumentError) { RailsFormal::Validation.spec_views_evidence!(tampered) }

      tampered = JSON.parse(JSON.generate(good))
      tampered.fetch("observations")["all_answers_have_source"] = false
      assert_raises(ArgumentError) { RailsFormal::Validation.spec_views_evidence!(tampered) }

      tampered = JSON.parse(JSON.generate(good))
      tampered.fetch("observations")["empty_domains"] = ["permission_actions"]
      assert_raises(ArgumentError) { RailsFormal::Validation.spec_views_evidence!(tampered) }

      tampered = JSON.parse(JSON.generate(good))
      tampered.fetch("observations")["self_declared_promotions"] = ["permission:x:y"]
      assert_raises(ArgumentError) { RailsFormal::Validation.spec_views_evidence!(tampered) }

      tampered = JSON.parse(JSON.generate(good))
      tampered.fetch("proof")["proof_status"] = "proved"
      assert_raises(ArgumentError) { RailsFormal::Validation.spec_views_evidence!(tampered) }

      tampered = JSON.parse(JSON.generate(good))
      tampered.dig("bindings", "targets", "RF39.W3").first["exists"] = false
      assert_raises(ArgumentError) { RailsFormal::Validation.spec_views_evidence!(tampered) }

      tampered = JSON.parse(JSON.generate(good))
      tampered.dig("artifacts", "output_artifacts").first["path"] = "C:/absolute/leak.json"
      assert_raises(ArgumentError) { RailsFormal::Validation.spec_views_evidence!(tampered) }

      tampered = JSON.parse(JSON.generate(good))
      tampered.fetch("execution")["all_passed"] = false
      assert_raises(ArgumentError) { RailsFormal::Validation.spec_views_evidence!(tampered) }
    end
  end

  def test_command_classification_never_treats_skips_failures_or_timeouts_as_passed
    with_failure = E.run_test_command(
      ROOT,
      { "id" => "fake_failure", "task" => "RF39.W3",
        "argv" => ["-e", "puts '1 runs, 1 assertions, 1 failures, 0 errors, 0 skips'"] },
      5
    )
    assert_equal 0, with_failure.fetch("exit_code")
    assert_equal "failed", with_failure.fetch("status")

    with_skip = E.run_test_command(
      ROOT,
      { "id" => "fake_skip", "task" => "RF39.W3",
        "argv" => ["-e", "puts '1 runs, 1 assertions, 0 failures, 0 errors, 1 skips'"] },
      5
    )
    assert_equal "failed", with_skip.fetch("status")

    previous_report = Thread.report_on_exception
    Thread.report_on_exception = false
    with_timeout = E.run_test_command(
      ROOT,
      { "id" => "fake_timeout", "task" => "RF39.W3",
        "argv" => ["-e", "sleep 3"] },
      1
    )
    assert_equal "timeout", with_timeout.fetch("status")
    assert_equal true, with_timeout.fetch("timed_out")
  ensure
    Thread.report_on_exception = previous_report unless previous_report.nil?
  end
end
