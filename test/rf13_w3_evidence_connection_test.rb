# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/evidence_connection"
require_relative "../lib/rails_formal/validation"

class Rf13W3EvidenceConnectionTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = File.join(ROOT, "test", "fixtures", "rf13_w3", "neutral_connection_app")
  TOOL = File.join(ROOT, "tools", "evidence_connection.rb")
  EXPECTATIONS = File.join(ROOT, "rails_formal", "assurance", "rf13_w3_evidence_connection_expectations.json")
  C = RailsFormal::EvidenceConnection

  def git(root, *arguments)
    stdout, stderr, status = Open3.capture3("git", "-C", root, *arguments)
    raise "git #{arguments.join(' ')} failed: #{stderr}" unless status.success?

    stdout.strip
  end

  def commit_all(root, message)
    git(root, "add", "-A")
    git(root, "commit", "-m", message)
  end

  def setup_repo(parent, name = "app")
    root = File.join(parent, name)
    FileUtils.mkdir_p(parent)
    FileUtils.cp_r(FIXTURE, root)
    git(root, "init")
    git(root, "config", "core.autocrlf", "false")
    git(root, "config", "user.email", "ci@example.test")
    git(root, "config", "user.name", "CI Test")
    commit_all(root, "initial neutral fixture")
    root
  end

  def run_cli(*arguments)
    Open3.capture3(RbConfig.ruby, TOOL, *arguments, chdir: ROOT)
  end

  def read_json(path)
    JSON.parse(File.binread(path))
  end

  def test_help_invalid_inputs_and_fail_closed_report_schema_validation
    stdout, stderr, status = run_cli("--help")
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "Issue #13 RF13.W3"
    assert_includes stdout, "RF.13.C1"
    assert_includes stdout, "route -> controller -> policy -> database"
    assert_includes stdout, "Exit codes: 0 valid, 1 invalid/counterexample, 2 invalid input/options, 124 timeout."

    Dir.mktmpdir("rf13-w3-invalid-") do |dir|
      root = setup_repo(dir)
      output = File.join(dir, "report.json")

      _out, err, status = run_cli("--root", root)
      assert_equal 2, status.exitstatus
      assert_includes err, "--output FILE is required"

      _out, err, status = run_cli("--root", root, "--output", output, "--timeout", "0")
      assert_equal 2, status.exitstatus
      assert_includes err, "timeout must be a positive integer"

      _out, err, status = run_cli("--root", File.join(dir, "missing"), "--output", output)
      assert_equal 2, status.exitstatus
      assert_includes err, "repository checkout does not exist"

      bad_expectations = File.join(dir, "bad-expectations.json")
      File.write(bad_expectations, "{ not json")
      _out, err, status = run_cli("--root", root, "--output", output, "--expectations", bad_expectations)
      assert_equal 2, status.exitstatus
      assert_includes err, "expectations JSON is invalid"

      invalid_expectations = File.join(dir, "invalid-expectations.json")
      File.write(invalid_expectations, JSON.generate("schema_version" => 1, "kind" => "wrong"))
      _out, err, status = run_cli("--root", root, "--output", output, "--expectations", invalid_expectations)
      assert_equal 2, status.exitstatus
      assert_includes err, "expectations kind is invalid"

      stdout, stderr, status = run_cli("--root", root, "--output", output, "--repository", "rf13-w3-schema")
      assert_equal 0, status.exitstatus, "#{stdout[0, 1000]}\n#{stderr}"
      report = read_json(output)
      assert_same report, RailsFormal::Validation.evidence_connection!(report)

      tampered_claim = JSON.parse(JSON.generate(report))
      tampered_claim["proof_status"] = "proved"
      assert_raises(ArgumentError) { RailsFormal::Validation.evidence_connection!(tampered_claim) }

      tampered_valid = JSON.parse(JSON.generate(report))
      tampered_valid["denominators"]["missing_files"] = 1
      assert_raises(ArgumentError) { RailsFormal::Validation.evidence_connection!(tampered_valid) }

      tampered_issues = JSON.parse(JSON.generate(report))
      tampered_issues["issues"] = ["self-declared issue"]
      assert_raises(ArgumentError) { RailsFormal::Validation.evidence_connection!(tampered_issues) }

      tampered_proof = JSON.parse(JSON.generate(report))
      tampered_proof["proof"]["theorems"] = ["axiom free pretend theorem"]
      assert_raises(ArgumentError) { RailsFormal::Validation.evidence_connection!(tampered_proof) }
    end
  end

  def test_neutral_fixture_route_controller_policy_database_spans_and_198_denominators
    Dir.mktmpdir("rf13-w3-positive-") do |dir|
      root = setup_repo(dir)
      head = git(root, "rev-parse", "HEAD")
      output = File.join(dir, "report.json")
      evidence_output = File.join(dir, "evidence.json")
      stdout, stderr, status = run_cli(
        "--root", root, "--output", output, "--evidence-output", evidence_output,
        "--repository", "rf13-w3-neutral", "--timeout", "60"
      )
      assert_equal 0, status.exitstatus, "#{stdout[0, 1500]}\n#{stderr}"
      report = read_json(output)
      assert_same report, RailsFormal::Validation.evidence_connection!(report)

      assert_equal "valid", report.fetch("status")
      assert_equal "verified", report.fetch("connection_status")
      assert_equal "partial", report.fetch("extraction_completeness_status")
      assert_equal "not_proved", report.fetch("proof_status")
      assert_equal "#13", report.fetch("issue")
      assert_equal "RF13.W3", report.fetch("task")
      assert_equal "RF.13.C1", report.fetch("feature")
      assert_equal %w[RF13.W1 RF13.W2 RF13.W3 RF.13.C1].sort, report.fetch("criteria").sort
      assert_equal %w[13.R1 13.R2 13.R3 13.R4 13.R5].sort, report.fetch("evidence_criteria").sort
      %w[#198 #84 #95].each { |issue| assert_includes report.fetch("related_issues"), issue }
      %w[RF13.W1 RF13.W2 RF13.W3].each do |task|
        assert report.dig("bindings", "targets").key?(task), "missing binding for #{task}"
      end
      assert_includes report.dig("bindings", "regression_commands").join("\n"), "rf13_w1_rails_inventory_test.rb"
      assert_includes report.dig("bindings", "regression_commands").join("\n"), "rf13_w2_evidence_verification_test.rb"
      assert_includes report.dig("bindings", "regression_commands").join("\n"), "evidence_audit_r1_r5_test.rb"

      assert_equal head, report.dig("repository", "commit")
      assert_equal "valid", report.dig("repository", "commit_verification", "status")
      assert_equal "fresh_extraction", report.dig("observations", "evidence_bundle_origin")
      assert_equal false, report.dig("observations", "native_runtime_executed")
      assert_equal false, report.dig("observations", "runtime_observation_present")
      assert_equal "static_evidence_inspection", report.dig("observations", "mode")
      assert_equal 0, report.dig("execution", "exit_code")
      assert_includes report.dig("execution", "command").join(" "), "tools/evidence_connection.rb"
      assert_equal Digest::SHA256.file(EXPECTATIONS).hexdigest, report.dig("inputs", "expectations_sha256")
      assert_equal Digest::SHA256.file(EXPECTATIONS).hexdigest, report.dig("expectations", "sha256")
      assert_equal Digest::SHA256.file(evidence_output).hexdigest, report.dig("artifacts", "evidence", "sha256")
      assert_equal File.basename(evidence_output), report.dig("artifacts", "evidence", "path")
      refute_includes JSON.generate(report), root, "report must not embed the absolute temp checkout path"
      report.fetch("tool_versions").each_value { |value| assert value.is_a?(String) && !value.empty? }

      assert_includes report.dig("expectations", "scope", "include"), "app/**/*.rb"
      assert_includes report.dig("expectations", "scope", "include"), "db/**/*.rb"
      expected_files = C.load_expectations(EXPECTATIONS).first.fetch("expected_files")
      assert_equal expected_files.sort, report.dig("source_files", "expected")
      assert_equal expected_files.sort, report.dig("source_files", "inventory")
      assert_empty report.dig("source_files", "missing_expected")
      assert_empty report.dig("source_files", "added")
      assert_empty report.dig("source_files", "hash_mismatches")
      assert_equal "filesystem", report.dig("independent_inventory", "origin")
      assert_equal expected_files.length, report.dig("independent_inventory", "file_count")
      report.dig("inputs", "files").each do |entry|
        path = File.join(root, entry.fetch("path"))
        assert_equal Digest::SHA256.file(path).hexdigest, entry.fetch("sha256"), entry.fetch("path")
      end

      roles = report.dig("chain", "roles").to_h { |role| [role.fetch("id"), role] }
      expected_roles = {
        "route_create" => ["config/routes.rb", 4, 2, "route", "requests#create"],
        "controller_create" => ["app/controllers/requests_controller.rb", 6, 2, "method_source", "create"],
        "policy_can_request" => ["app/policies/approval_policy.rb", 4, 2, "method_source", "can_request?"],
        "database_approval_requests" => ["db/schema.rb", 4, 2, "table", "approval_requests"]
      }
      expected_roles.each do |id, (path, line, column, kind, data_value)|
        role = roles.fetch(id)
        assert_equal "resolved", role.fetch("status"), role.fetch("reason").to_s
        assert_equal path, role.fetch("path")
        assert_equal line, role.dig("span", "line")
        assert_equal column, role.dig("span", "column")
        assert_equal head, role.dig("span", "commit")
        assert_equal Digest::SHA256.file(File.join(root, path)).hexdigest, role.dig("span", "sha256")
        assert_equal kind, role.fetch("evidence_kind")
        assert_match(/\A[0-9a-f]{24}\z/, role.fetch("evidence_id"))
        expected_key = id == "route_create" ? "target" : (id == "database_approval_requests" ? "table" : "name")
        assert_equal data_value, role.dig("expected", "evidence_data", expected_key)
      end

      edges = report.dig("chain", "edges").to_h { |edge| [edge.fetch("id"), edge] }
      assert_equal "verified", edges.fetch("route_to_controller").fetch("status")
      assert_equal "requests#create", edges.dig("route_to_controller", "evidence", "route_target", "target")
      assert_equal "verified", edges.fetch("controller_to_policy").fetch("status")
      assert_equal "app/controllers/requests_controller.rb", edges.dig("controller_to_policy", "evidence", "reference_span", "path")
      assert_equal 7, edges.dig("controller_to_policy", "evidence", "reference_span", "line")
      assert_equal "verified", edges.fetch("policy_to_database").fetch("status")
      assert_equal "app/models/approval_request.rb", edges.dig("policy_to_database", "evidence", "model_span", "path")
      assert_equal 4, edges.dig("policy_to_database", "evidence", "model_span", "line")
      assert_equal "approval_requests", edges.dig("policy_to_database", "evidence", "table")
      assert_includes edges.dig("policy_to_database", "evidence", "policy_table_span", "line_text"), "approval_requests"

      helper = report.dig("helper_resolution", "references").first
      assert_equal "resolved", helper.fetch("status")
      assert_equal "uninterpreted_or_unsupported", helper.fetch("semantic_status")
      refute_equal "supported", helper.fetch("semantic_status")
      assert_equal "app/controllers/requests_controller.rb", helper.dig("caller_span", "path")
      assert_equal "app/helpers/requests_helper.rb", helper.dig("helper_module_span", "path")
      assert_equal 3, helper.dig("helper_module_span", "line")
      assert_equal 4, helper.dig("helper_method_span", "line")
      assert_equal "partial", helper.fetch("coverage_status")
      assert_equal "uninterpreted", helper.fetch("coverage_disposition")

      denominators = report.fetch("denominators")
      assert_equal expected_files.length, denominators.fetch("expected_file_denominator")
      assert_equal expected_files.length, denominators.fetch("independent_file_denominator")
      assert_equal expected_files.length, denominators.fetch("submitted_file_count")
      assert_equal 0, denominators.fetch("missing_files")
      assert_equal 0, denominators.fetch("added_files")
      assert_equal 0, denominators.fetch("hash_mismatches")
      assert_equal 4, denominators.fetch("expected_chain_roles")
      assert_equal 4, denominators.fetch("resolved_chain_roles")
      assert_equal 0, denominators.fetch("unresolved_chain_roles")
      assert_equal 3, denominators.fetch("expected_edges")
      assert_equal 3, denominators.fetch("verified_edges")
      assert_equal 1, denominators.fetch("expected_helper_references")
      assert_equal 1, denominators.fetch("resolved_helpers")
      assert_equal 0, denominators.fetch("unresolved_helpers")
      assert_equal 2, denominators.fetch("independent_assertion_denominator")
      assert_equal 2, denominators.fetch("extracted_assertions")
      assert_equal 0, denominators.fetch("missing_assertions")
      assert_equal 0, denominators.fetch("misattributed_assertions")
      assert_equal 0, denominators.fetch("fragment_mismatches")
      assert_equal false, denominators.fetch("runtime_observation_present")
      assert_operator denominators.fetch("coverage_partial"), :>, 0
      assert_operator denominators.fetch("unsupported_constructs"), :>, 0
      assert_operator denominators.fetch("uninterpreted_constructs"), :>, 0

      consumer = report.fetch("consumer")
      assert_equal "#198", consumer.fetch("issue")
      assert_equal "W-RF01.3", consumer.fetch("task")
      assert_equal "RF01.C2", consumer.fetch("feature")
      assert_equal denominators, consumer.fetch("denominators")
      assert_equal 4, consumer.fetch("source_spans").length
      assert_empty consumer.fetch("unresolved_helpers")

      proof = report.fetch("proof")
      assert_equal "not_proved", proof.fetch("proof_status")
      assert_empty proof.fetch("theorems")
      refute_empty proof.fetch("assumptions")
      refute_empty proof.fetch("tcb")
      refute_empty proof.fetch("unmet")
      assert_includes proof.fetch("unmet").join("\n"), "No native Rails runtime execution"
      assert_equal "valid", report.dig("audit", "status")
      assert_equal "partial", report.dig("audit", "completeness_status")
      assert_equal "not_proved", report.dig("proof", "proof_status")

      evidence = read_json(evidence_output)
      assert_same evidence, RailsFormal::Validation.evidence!(evidence)
      expected_files.each do |path|
        assert_equal Digest::SHA256.file(File.join(root, path)).hexdigest,
                     evidence.fetch("sources").find { |source| source.fetch("path") == path }.fetch("sha256")
      end
    end
  end

  def test_missing_and_added_files_remain_in_denominators_and_fail_closed
    Dir.mktmpdir("rf13-w3-scope-") do |dir|
      missing_root = setup_repo(dir, "missing")
      FileUtils.rm(File.join(missing_root, "app/policies/approval_policy.rb"))
      commit_all(missing_root, "remove policy file")
      missing_output = File.join(dir, "missing.json")
      _stdout, stderr, status = run_cli("--root", missing_root, "--output", missing_output, "--repository", "rf13-w3-missing")
      assert_equal 1, status.exitstatus, stderr
      missing = read_json(missing_output)
      assert_same missing, RailsFormal::Validation.evidence_connection!(missing)
      assert_equal "invalid", missing.fetch("status")
      assert_equal "unverified", missing.fetch("connection_status")
      assert_equal 13, missing.dig("denominators", "expected_file_denominator")
      assert_equal 12, missing.dig("denominators", "independent_file_denominator")
      assert_equal 1, missing.dig("denominators", "missing_expected_files")
      assert_equal 1, missing.dig("denominators", "missing_files")
      assert_equal 4, missing.dig("denominators", "expected_chain_roles")
      assert_equal 3, missing.dig("denominators", "resolved_chain_roles")
      assert_equal 1, missing.dig("denominators", "unresolved_chain_roles")
      assert_equal 2, missing.dig("denominators", "unverified_edges")
      policy_role = missing.dig("chain", "roles").find { |role| role.fetch("id") == "policy_can_request" }
      assert_equal "unresolved", policy_role.fetch("status")
      assert_nil policy_role.fetch("evidence_id")
      assert_includes missing.fetch("issues").join("\n"), "expected source file app/policies/approval_policy.rb is missing"
      assert_includes missing.fetch("issues").join("\n"), "chain role policy_can_request"
      assert_equal 1, missing.dig("consumer", "denominators", "missing_files")
      assert_equal ["app/policies/approval_policy.rb"], missing.dig("source_files", "missing_expected")

      added_root = setup_repo(dir, "added")
      File.write(File.join(added_root, "app/policies/extra_policy.rb"), <<~RUBY)
        class ExtraPolicy
          def allowed?
            true
          end
        end
      RUBY
      commit_all(added_root, "add unexpected policy file")
      added_output = File.join(dir, "added.json")
      _stdout, stderr, status = run_cli("--root", added_root, "--output", added_output, "--repository", "rf13-w3-added")
      assert_equal 1, status.exitstatus, stderr
      added = read_json(added_output)
      assert_same added, RailsFormal::Validation.evidence_connection!(added)
      assert_equal "invalid", added.fetch("status")
      assert_equal "unverified", added.fetch("connection_status")
      assert_equal 13, added.dig("denominators", "expected_file_denominator")
      assert_equal 14, added.dig("denominators", "independent_file_denominator")
      assert_equal 1, added.dig("denominators", "added_files")
      assert_equal 4, added.dig("denominators", "resolved_chain_roles")
      assert_equal 3, added.dig("denominators", "verified_edges")
      assert_equal ["app/policies/extra_policy.rb"], added.dig("source_files", "added")
      assert_includes added.fetch("issues").join("\n"), "added/unexpected source file app/policies/extra_policy.rb"
      assert_equal 1, added.dig("consumer", "denominators", "added_files")
    end
  end

  def test_altered_hash_dirty_worktree_and_fabricated_commit_are_rejected
    Dir.mktmpdir("rf13-w3-hash-") do |dir|
      root = setup_repo(dir)
      output = File.join(dir, "report.json")
      evidence_output = File.join(dir, "evidence.json")
      _stdout, stderr, status = run_cli(
        "--root", root, "--output", output, "--evidence-output", evidence_output,
        "--repository", "rf13-w3-hash"
      )
      assert_equal 0, status.exitstatus, stderr

      policy_path = File.join(root, "app/policies/approval_policy.rb")
      original = File.read(policy_path)
      File.write(policy_path, original.sub('"member"', '"admin"'))

      stale_output = File.join(dir, "stale.json")
      _stdout, stderr, status = run_cli(
        "--root", root, "--output", stale_output, "--evidence-input", evidence_output,
        "--repository", "rf13-w3-stale"
      )
      assert_equal 1, status.exitstatus, stderr
      stale = read_json(stale_output)
      assert_same stale, RailsFormal::Validation.evidence_connection!(stale)
      assert_equal "invalid", stale.fetch("status")
      assert_operator stale.dig("denominators", "hash_mismatches"), :>=, 1
      assert_includes stale.fetch("issues").join("\n"), "stale or altered source"
      assert_includes stale.fetch("issues").join("\n"), "evidence hash differs from the independent inventory"
      assert_includes stale.fetch("issues").join("\n"), "evidence source hash does not match independent source"
      assert_includes stale.dig("source_files", "hash_mismatches"), "app/policies/approval_policy.rb"

      dirty_output = File.join(dir, "dirty.json")
      _stdout, stderr, status = run_cli(
        "--root", root, "--output", dirty_output, "--repository", "rf13-w3-dirty"
      )
      assert_equal 1, status.exitstatus, stderr
      dirty = read_json(dirty_output)
      assert_equal "invalid", dirty.fetch("status")
      assert_includes dirty.fetch("issues").join("\n"), "does not match git blob"

      fake_root = setup_repo(dir, "fake")
      fake_evidence_output = File.join(dir, "fake-evidence.json")
      fake_clean_output = File.join(dir, "fake-clean.json")
      _stdout, stderr, status = run_cli(
        "--root", fake_root, "--output", fake_clean_output, "--evidence-output", fake_evidence_output,
        "--repository", "rf13-w3-fake-clean"
      )
      assert_equal 0, status.exitstatus, stderr
      fake_commit = "deadbeef" * 5
      tampered = read_json(fake_evidence_output)
      tampered["repository"]["commit"] = fake_commit
      tampered["evidence"].each do |item|
        item["source"]["commit"] = fake_commit
        without_id = item.reject { |key, _value| key == "id" }
        item["id"] = Digest::SHA256.hexdigest(JSON.generate(without_id))[0, 24]
      end
      tampered_bundle = File.join(dir, "fake-commit-evidence.json")
      File.write(tampered_bundle, JSON.generate(tampered))
      fake_output = File.join(dir, "fake-commit.json")
      _stdout, stderr, status = run_cli(
        "--root", fake_root, "--output", fake_output, "--evidence-input", tampered_bundle,
        "--repository", "rf13-w3-fake-commit"
      )
      assert_equal 1, status.exitstatus, stderr
      fake = read_json(fake_output)
      assert_same fake, RailsFormal::Validation.evidence_connection!(fake)
      assert_equal "invalid", fake.fetch("status")
      assert_equal "invalid", fake.dig("repository", "commit_verification", "status")
      assert_includes fake.fetch("issues").join("\n"), "does not exist in git history"
      assert_equal 4, fake.dig("denominators", "resolved_chain_roles")
      assert_equal 4, fake.dig("denominators", "expected_chain_roles")
    end
  end

  def test_unresolved_helper_method_and_missing_helper_file_fail_closed
    Dir.mktmpdir("rf13-w3-helper-") do |dir|
      method_root = setup_repo(dir, "method")
      File.write(File.join(method_root, "app/helpers/requests_helper.rb"), <<~RUBY)
        # frozen_string_literal: true

        module RequestsHelper
          def other_method
            "pending"
          end
        end
      RUBY
      commit_all(method_root, "remove helper method")
      method_output = File.join(dir, "helper-method.json")
      _stdout, stderr, status = run_cli(
        "--root", method_root, "--output", method_output, "--repository", "rf13-w3-helper-method"
      )
      assert_equal 1, status.exitstatus, stderr
      method_report = read_json(method_output)
      assert_same method_report, RailsFormal::Validation.evidence_connection!(method_report)
      assert_equal "invalid", method_report.fetch("status")
      assert_equal "unverified", method_report.fetch("connection_status")
      assert_equal 1, method_report.dig("denominators", "unresolved_helpers")
      assert_equal 0, method_report.dig("denominators", "resolved_helpers")
      helper = method_report.dig("helper_resolution", "references").first
      assert_equal "unresolved", helper.fetch("status")
      assert_equal "uninterpreted_or_unsupported", helper.fetch("semantic_status")
      assert_nil helper.fetch("helper_method_evidence_id")
      assert_includes method_report.fetch("issues").join("\n"), "unresolved helper reference request_status_helper"
      assert_equal 1, method_report.dig("consumer", "unresolved_helpers").length
      assert_equal 4, method_report.dig("denominators", "resolved_chain_roles")

      file_root = setup_repo(dir, "file")
      FileUtils.rm(File.join(file_root, "app/helpers/requests_helper.rb"))
      commit_all(file_root, "remove helper file")
      file_output = File.join(dir, "helper-file.json")
      _stdout, stderr, status = run_cli(
        "--root", file_root, "--output", file_output, "--repository", "rf13-w3-helper-file"
      )
      assert_equal 1, status.exitstatus, stderr
      file_report = read_json(file_output)
      assert_same file_report, RailsFormal::Validation.evidence_connection!(file_report)
      assert_equal "invalid", file_report.fetch("status")
      assert_equal 1, file_report.dig("denominators", "missing_files")
      assert_equal 1, file_report.dig("denominators", "unresolved_helpers")
      assert_includes file_report.dig("source_files", "missing_expected"), "app/helpers/requests_helper.rb"
      assert_includes file_report.fetch("issues").join("\n"), "unresolved helper reference request_status_helper"
    end
  end

  def test_dynamic_assertion_and_unsupported_matcher_regressions_stay_unsupported_with_denominators
    Dir.mktmpdir("rf13-w3-assertions-") do |dir|
      root = setup_repo(dir)
      File.write(File.join(root, "spec/approval_spec.rb"), <<~RUBY)
        RSpec.describe "Neutral approval connection" do
          it "keeps unsupported and failure-preserved expectations" do
            expect(1).to eq(1)
            expect(2).to match(2)
          end
        end
      RUBY
      File.write(File.join(root, "test/approval_test.rb"), <<~RUBY)
        class ApprovalTest
          def test_dynamic_assertion_stays_unknown
            send(:assert_equal, 1, 1)
            assert_equal 1, 1
          end
        end
      RUBY
      commit_all(root, "add unsupported matcher and dynamic assertion")
      output = File.join(dir, "assertions.json")
      _stdout, stderr, status = run_cli("--root", root, "--output", output, "--repository", "rf13-w3-assertions")
      assert_equal 0, status.exitstatus, stderr
      report = read_json(output)
      assert_same report, RailsFormal::Validation.evidence_connection!(report)
      assert_equal "valid", report.fetch("status")
      assert_equal "partial", report.fetch("extraction_completeness_status")
      denominators = report.fetch("denominators")
      assert_equal 3, denominators.fetch("independent_assertion_denominator")
      assert_equal 3, denominators.fetch("extracted_assertions")
      assert_operator denominators.fetch("unsupported_assertions"), :>=, 1
      assert_operator denominators.fetch("dynamic_unknown_assertions"), :>=, 1
      assert_equal 0, denominators.fetch("missing_assertions")
      assert_equal 0, denominators.fetch("fragment_mismatches")
      assert_equal false, denominators.fetch("runtime_observation_present")
      source_classes = report.dig("audit", "source_classes")
      assert_equal 1, source_classes.fetch("rspec").fetch("sources")
      assert_equal 1, source_classes.fetch("rspec").fetch("unsupported")
      assert report.fetch("issues").empty?
    end
  end
end
