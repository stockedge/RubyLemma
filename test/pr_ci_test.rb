# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/pr_ci"
require_relative "../lib/rails_formal/stable_digest"
require_relative "../lib/rails_formal/validation"

# RF01.W4 / RF01.C3: static PR verification over independent base/head
# checkouts. Expected permission/state/effect results below are hand-authored
# from the neutral contract, not derived from the implementation under test.
class PrCiTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  TOOL = File.join(ROOT, "tools", "rails_pr_ci.rb")
  PARENT_TOOL = File.join(ROOT, "tools", "rails_formal.rb")
  P = RailsFormal::PrCi

  BASE_CONTRACT = {
    "schema_version" => 1,
    "expressions" => [
      { "id" => "within_limit", "source" => "amount <= 100" }
    ],
    "invariants" => [
      { "id" => "not_self_approved", "source" => "actor_id != owner_id" }
    ],
    "operations" => [
      {
        "id" => "approve", "from" => "pending", "to" => "approved",
        "guard" => "role == \"admin\" and tenant_id == 1",
        "updates" => { "status" => "\"approved\"", "used" => "used + 1" }
      }
    ]
  }.freeze

  CHANGED_CONTRACT = {
    "schema_version" => 1,
    "expressions" => [
      { "id" => "within_limit", "source" => "amount < 100" }
    ],
    "invariants" => [
      { "id" => "not_self_approved", "source" => "actor_id != owner_id" }
    ],
    "operations" => [
      {
        "id" => "approve", "from" => "pending", "to" => "approved_final",
        "guard" => "role == \"admin\"",
        "updates" => { "status" => "\"approved\"", "used" => "used + 1",
                       "approved_by" => "actor_id" }
      }
    ]
  }.freeze

  DOMAINS = {
    "within_limit" => { "amount" => [99, 100, 101] },
    "not_self_approved" => { "actor_id" => [1, 7], "owner_id" => [2] },
    "approve" => {
      "role" => %w[admin member], "tenant_id" => [1, 2],
      "used" => [0], "actor_id" => [3, 7]
    }
  }.freeze

  PROPERTIES = [
    { "id" => "approve", "kind" => "operation", "paths" => ["app/policies/approval_policy.rb"] },
    { "id" => "within_limit", "kind" => "expression", "paths" => ["app/services/approval_service.rb"] },
    { "id" => "not_self_approved", "kind" => "invariant", "paths" => ["app/models/approval_request.rb"] }
  ].freeze

  def setup
    @temp_dirs = []
  end

  def teardown
    @temp_dirs.reverse_each { |dir| FileUtils.rm_rf(dir) if File.exist?(dir) }
  end

  def git(dir, *args)
    stdout, stderr, status = Open3.capture3("git", "-C", dir, *args)
    raise "git #{args.join(' ')} failed: #{stderr}" unless status.success?

    stdout.strip
  end

  def write(path, relative_or_content, content = nil)
    if content.nil?
      content = relative_or_content
    else
      path = File.join(path, relative_or_content)
    end
    FileUtils.mkdir_p(File.dirname(path))
    File.write(path, content)
    path
  end

  def write_json(path, document)
    write(path, JSON.pretty_generate(document) + "\n")
  end

  def populate_checkout(dir, contract: BASE_CONTRACT)
    write(dir, "Gemfile", "source \"https://rubygems.org\"\ngem \"rails\"\n")
    write(dir, "Gemfile.lock", <<~LOCK)
      GEM
        remote: https://rubygems.org/
        specs:
          rails (8.0.5.2)

      PLATFORMS
        ruby

      DEPENDENCIES
        rails
    LOCK
    write(dir, "config/routes.rb", <<~RUBY)
      Rails.application.routes.draw do
        post "/approvals", to: "approvals#create"
      end
    RUBY
    write(dir, "app/policies/approval_policy.rb", <<~RUBY)
      class ApprovalPolicy
        def approve?(role, tenant_id)
          role == "admin" && tenant_id == 1
        end
      end
    RUBY
    write(dir, "app/services/approval_service.rb", <<~RUBY)
      class ApprovalService
        def within_limit?(amount)
          amount <= 100
        end
      end
    RUBY
    write(dir, "app/models/approval_request.rb", <<~RUBY)
      class ApprovalRequest
        def self.distinct?(actor_id, owner_id)
          actor_id != owner_id
        end
      end
    RUBY
    write(dir, "spec/approval_spec.rb", "RSpec.describe ApprovalPolicy do\nend\n")
    write(dir, "README.md", "# Neutral PR CI fixture\n")
    write_json(File.join(dir, "formal/contract.json"), contract)
  end

  def init_git(dir)
    git(dir, "init")
    git(dir, "config", "core.autocrlf", "false")
    git(dir, "config", "user.email", "ci@example.test")
    git(dir, "config", "user.name", "CI Test")
  end

  def commit_all(dir, message)
    git(dir, "add", ".")
    git(dir, "commit", "-m", message)
    git(dir, "rev-parse", "HEAD")
  end

  def with_checkouts
    parent = Dir.mktmpdir("rf01-pr-ci")
    @temp_dirs << parent
    base = File.join(parent, "base")
    head = File.join(parent, "head")
    FileUtils.mkdir_p(base)
    init_git(base)
    populate_checkout(base)
    base_commit = commit_all(base, "neutral base")
    FileUtils.cp_r(base, head)
    [parent, base, head, base_commit]
  end

  def run_cli(*args, tool: TOOL)
    Open3.capture3(RbConfig.ruby, tool, *args, chdir: ROOT)
  end

  def json(path)
    JSON.parse(File.binread(path))
  end

  def write_common_files(parent)
    config_dir = File.join(parent, "config")
    domains = write_json(File.join(config_dir, "domains.json"), DOMAINS)
    properties = write_json(File.join(config_dir, "properties.json"), PROPERTIES)
    [domains, properties]
  end

  def run_verify(base, head, workspace, *extra)
    run_cli(
      "verify", "--base-checkout", base, "--head-checkout", head,
      "--workspace", workspace, "--timeout", "60", *extra
    )
  end

  def test_help_forbidden_options_invalid_inputs_and_independent_checkout_rejection
    stdout, stderr, status = run_cli("--help")
    assert_equal 0, status.exitstatus, stderr
    assert_includes stdout, "Issue #198 W-RF01.4, RF01.C3"
    assert_includes stdout, "--output-private"
    assert_includes stdout, "anonymous summary"
    assert_includes stdout, "3 not merge safe/rejected"
    assert_includes stdout, "124 timeout"

    stdout, stderr, status = run_cli("pr-ci", "--help", tool: PARENT_TOOL)
    assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
    assert_includes stdout, "Static PR verification"

    parent, base, head, _base_commit = with_checkouts
    workspace = File.join(parent, "workspace")

    stdout, stderr, status = run_cli("--workspace", workspace, "--llm")
    assert_equal 3, status.exitstatus, stderr
    assert_empty stdout
    assert_includes stderr, "forbidden_option"

    _out, stderr, status = run_verify(base, head, workspace, "--timeout", "0")
    assert_equal 2, status.exitstatus
    assert_includes stderr, "timeout must be a positive integer"

    _out, stderr, status = run_verify(base, head, workspace, "--contract", "formal/contract.json",
                                      "--format", "xml")
    assert_equal 2, status.exitstatus
    assert_includes stderr, "unknown format"

    inside = File.join(head, "ci-workspace")
    stdout, stderr, status = run_verify(base, head, inside, "--contract", "formal/contract.json")
    assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
    assert_includes stderr, "workspace must be outside both scanned checkouts"
    refute File.exist?(inside)

    stdout, stderr, status = run_verify(base, base, workspace, "--contract", "formal/contract.json")
    assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
    assert_includes stderr, "distinct independent"
  end

  def test_safe_change_is_merge_safe_and_separates_private_and_anonymous_outputs
    parent, base, head, base_commit = with_checkouts
    write(File.join(head, "README.md"), "# Neutral PR CI fixture\n\nDocumentation-only update.\n")
    write(File.join(head, "spec/approval_spec.rb"), "RSpec.describe ApprovalPolicy do\n  it \"is documented\" do\n  end\nend\n")
    head_commit = commit_all(head, "safe docs and spec change")
    domains, properties = write_common_files(parent)
    workspace = File.join(parent, "workspace")

    base_status_before = git(base, "status", "--porcelain")
    head_status_before = git(head, "status", "--porcelain")

    stdout, stderr, status = run_verify(
      base, head, workspace,
      "--contract", "formal/contract.json",
      "--domains", domains, "--properties", properties,
      "--base-revision", base_commit, "--head-revision", head_commit
    )
    assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
    assert_equal base_status_before, git(base, "status", "--porcelain")
    assert_equal head_status_before, git(head, "status", "--porcelain")

    anonymous = json(File.join(workspace, "anonymous-summary.json"))
    private_report = json(File.join(workspace, "private-report.json"))
    stdout_anonymous = JSON.parse(stdout)
    assert_equal anonymous, stdout_anonymous
    RailsFormal::Validation.pr_ci_report!(private_report)
    RailsFormal::Validation.pr_ci_anonymous_summary!(anonymous)

    assert_equal "safe_change", private_report.fetch("classification")
    assert_equal true, private_report.fetch("merge_safe")
    assert_equal "passed", private_report.fetch("status")
    assert_equal "merge_safe", private_report.fetch("gate_decision")
    assert_equal "not_proved", private_report.fetch("proof_status")
    assert_empty private_report.fetch("proved_specifications")
    assert_equal base_commit, private_report.dig("base", "revision")
    assert_equal head_commit, private_report.dig("head", "revision")
    assert_equal false, private_report.dig("checkout_policy", "target_ruby_executed")
    assert_equal true, private_report.dig("checkout_policy", "separate_checkout_directories")
    assert_equal 2, private_report.dig("changed_file_counts", "total")
    assert_equal false, private_report.fetch("dependency_change")
    assert_empty private_report.fetch("permission_changes")
    assert_empty private_report.fetch("state_changes")
    assert_empty private_report.fetch("effect_changes")
    assert_empty private_report.fetch("unverified_dependencies")
    assert_empty private_report.fetch("analysis_blockers")
    assert private_report.fetch("gates").fetch("all_required_passed")
    assert private_report.fetch("semantic_diff_pr_report").fetch("semantic_diff").fetch("status") == "no_observed_difference"

    assert_equal true, anonymous.fetch("merge_safe")
    assert_equal "safe_change", anonymous.fetch("classification")
    assert_equal 2, anonymous.dig("counts", "changed_files")
    assert_equal 0, anonymous.dig("counts", "permission_changes")
    assert_equal 0, anonymous.dig("counts", "unverified_dependencies")
    assert_equal 4, anonymous.dig("counts", "required_gates")
    assert_equal 4, anonymous.dig("counts", "passed_required_gates")
    assert_equal private_report.fetch("anonymous_summary_sha256"),
                 RailsFormal::StableDigest.sha256(anonymous)

    # Privacy separation: private identifiers/commits/paths/commands must not
    # appear anywhere in the anonymous aggregate.
    anonymous_text = File.read(File.join(workspace, "anonymous-summary.json"), encoding: "utf-8")
    [base, head, base_commit, head_commit, "README.md", "formal/contract.json",
     "approve", "within_limit", "rerun_semantic_diff"].each do |needle|
      refute_includes anonymous_text, needle, "anonymous summary leaked #{needle.inspect}"
    end

    commands = private_report.fetch("reproduction_commands")
    assert commands.any? { |row| row["id"] == "rerun_semantic_diff" && row["command"].include?("--pr-report") }
    assert commands.any? { |row| row["id"] == "rerun_pr_ci" }
    assert_equal 2, commands.length
  end

  def test_unintended_change_reports_permission_state_effect_and_independent_witnesses
    parent, base, head, _base_commit = with_checkouts
    populate_checkout(head, contract: CHANGED_CONTRACT)
    write(File.join(head, "app/policies/approval_policy.rb"), <<~RUBY)
      class ApprovalPolicy
        def approve?(role, _tenant_id)
          role == "admin"
        end
      end
    RUBY
    write(File.join(head, "app/services/approval_service.rb"), <<~RUBY)
      class ApprovalService
        def within_limit?(amount)
          amount < 100
        end
      end
    RUBY
    head_commit = commit_all(head, "unintended semantic change")
    domains, properties = write_common_files(parent)
    workspace = File.join(parent, "workspace")

    stdout, stderr, status = run_verify(
      base, head, workspace,
      "--contract", "formal/contract.json",
      "--domains", domains, "--properties", properties,
      "--head-revision", head_commit
    )
    assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
    report = json(File.join(workspace, "private-report.json"))
    anonymous = json(File.join(workspace, "anonymous-summary.json"))
    assert_equal "unintended_change", report.fetch("classification")
    assert_equal false, report.fetch("merge_safe")
    assert_equal "review_required", report.fetch("status")
    assert_equal "review_required_semantic_change", report.fetch("gate_decision")
    assert_empty report.fetch("analysis_blockers")

    # Independent hand-authored expectation: boundary 100 turns allow->deny,
    # deleting tenant guard turns admin@tenant2 deny->allow.
    permission = report.fetch("permission_changes")
    boundary = permission.find { |row| row["property"] == "within_limit" }
    refute_nil boundary
    assert_equal "allow_to_deny", boundary.fetch("change")
    assert_equal({ "amount" => 100 }, boundary.fetch("environment"))
    assert_equal true, boundary.fetch("old")
    assert_equal false, boundary.fetch("new")

    tenant = permission.find { |row| row["property"] == "approve" }
    refute_nil tenant
    assert_equal "deny_to_allow", tenant.fetch("change")
    assert_equal({ "role" => "admin", "tenant_id" => 2 },
                 tenant.fetch("environment").slice("role", "tenant_id"))
    assert_equal false, tenant.fetch("old")
    assert_equal true, tenant.fetch("new")
    assert_equal false, tenant.fetch("replay_verified")
    assert_equal 1, anonymous.dig("counts", "allow_to_deny")
    assert_equal 1, anonymous.dig("counts", "deny_to_allow")

    state = report.fetch("state_changes")
    target = state.find { |row| row["change"] == "target_state_changed" }
    refute_nil target, state.inspect
    assert_equal "approved", target.fetch("old_to")
    assert_equal "approved_final", target.fetch("new_to")

    effect = report.fetch("effect_changes")
    update = effect.find { |row| row["change"] == "state_update_changed" }
    refute_nil update, effect.inspect
    fields = update.fetch("witness").map { |item| item.fetch("field") }
    assert_includes fields, "approved_by"
    assert_equal "actor_id", update.fetch("new_updates").fetch("approved_by")
    assert_equal 1, anonymous.dig("counts", "effect_changes")

    affected = report.fetch("affected_properties").to_h { |row| [row["id"], row] }
    assert_equal "mapped_by_changed_paths", affected.fetch("approve").fetch("mapping_status")
    assert_equal %w[app/policies/approval_policy.rb], affected.fetch("approve").fetch("changed_paths")
    assert_equal "mapped_by_changed_paths", affected.fetch("within_limit").fetch("mapping_status")
    assert_equal "differences_found", affected.fetch("within_limit").fetch("semantic_status")

    commands = report.fetch("reproduction_commands")
    assert commands.any? { |row| row["id"].start_with?("inspect_change_") }
    assert commands.length >= 4
    assert_equal "unintended_change", anonymous.fetch("classification")
    assert_equal false, anonymous.fetch("merge_safe")
  end

  def test_analysis_incomplete_for_unmapped_source_unparsed_file_and_dirty_checkout
    parent, base, head, _base_commit = with_checkouts
    domains, properties = write_common_files(parent)
    workspace = File.join(parent, "workspace-unmapped")
    write(File.join(head, "app/services/unmapped_service.rb"), "class UnmappedService; end\n")
    write(File.join(head, "lib/utility.rb"), "module Utility; end\n")
    commit_all(head, "unmapped source change")

    stdout, stderr, status = run_verify(
      base, head, workspace,
      "--contract", "formal/contract.json", "--domains", domains, "--properties", properties
    )
    assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
    report = json(File.join(workspace, "private-report.json"))
    assert_equal "analysis_incomplete", report.fetch("classification")
    assert_equal false, report.fetch("merge_safe")
    assert report.fetch("analysis_blockers").any? { |row| row["code"] == "unmapped_changed_source_file" }
    assert report.fetch("analysis_blockers").any? { |row| row["code"] == "out_of_scope_code_change" }

    # Unparsable changed Ruby file is analysis-incomplete, not safe.
    parent2, base2, head2, _ = with_checkouts
    write(File.join(head2, "app/policies/approval_policy.rb"), "class ApprovalPolicy\n  def broken(\n")
    commit_all(head2, "broken ruby syntax")
    workspace2 = File.join(parent2, "workspace-unparsed")
    stdout, stderr, status = run_verify(
      base2, head2, workspace2,
      "--contract", "formal/contract.json",
      "--domains", write_json(File.join(parent2, "domains.json"), DOMAINS),
      "--properties", write_json(File.join(parent2, "properties.json"), PROPERTIES)
    )
    assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
    report2 = json(File.join(workspace2, "private-report.json"))
    assert_equal "analysis_incomplete", report2.fetch("classification")
    assert_equal false, report2.fetch("merge_safe")
    assert report2.fetch("analysis_blockers").any? { |row| row["code"] == "changed_file_unparsed" }

    # Dirty checkout invalidates merge safety even for an otherwise safe delta.
    parent3, base3, head3, _ = with_checkouts
    write(File.join(head3, "README.md"), "# Neutral PR CI fixture\n\nDirty edit.\n")
    workspace3 = File.join(parent3, "workspace-dirty")
    domains3 = write_json(File.join(parent3, "domains.json"), DOMAINS)
    properties3 = write_json(File.join(parent3, "properties.json"), PROPERTIES)
    stdout, stderr, status = run_verify(
      base3, head3, workspace3,
      "--contract", "formal/contract.json", "--domains", domains3, "--properties", properties3
    )
    assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
    report3 = json(File.join(workspace3, "private-report.json"))
    assert_equal "analysis_incomplete", report3.fetch("classification")
    assert_equal false, report3.fetch("merge_safe")
    assert report3.fetch("analysis_blockers").any? { |row| row["code"] == "checkout_dirty" }
  end

  def test_missing_contract_and_revision_mismatch_fail_closed
    parent, base, head, _base_commit = with_checkouts
    domains, properties = write_common_files(parent)

    # Revision mismatch must block merge safety, not be reported as safe.
    workspace = File.join(parent, "workspace-revision")
    stdout, stderr, status = run_verify(
      base, head, workspace,
      "--contract", "formal/contract.json", "--domains", domains,
      "--properties", properties, "--head-revision", "0" * 40
    )
    assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
    revision_report = json(File.join(workspace, "private-report.json"))
    assert_equal "analysis_incomplete", revision_report.fetch("classification")
    assert_equal false, revision_report.fetch("merge_safe")
    assert revision_report.fetch("analysis_blockers").any? { |row| row["code"] == "checkout_revision_mismatch" }

    # A missing contract on head is an analysis blocker, not no-change.
    File.delete(File.join(head, "formal/contract.json"))
    commit_all(head, "missing contract")
    workspace2 = File.join(parent, "workspace-missing-contract")
    stdout, stderr, status = run_verify(
      base, head, workspace2,
      "--contract", "formal/contract.json", "--domains", domains, "--properties", properties
    )
    assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
    manifest = json(File.join(workspace2, "private-report.json"))
    assert_equal "analysis_incomplete", manifest.fetch("classification")
    assert_equal false, manifest.fetch("merge_safe")
    assert manifest.fetch("analysis_blockers").any? do |row|
      %w[checkout_comparison_not_complete semantic_diff_incomplete].include?(row["code"])
    end
  end

  def test_dependency_change_distinguishes_unverified_and_verified_lockfile_changes
    parent, base, head, _base_commit = with_checkouts
    write(File.join(head, "Gemfile.lock"), <<~LOCK)
      GEM
        remote: https://rubygems.org/
        specs:
          rails (8.0.5.2)
          rack (3.2.9)

      PLATFORMS
        ruby

      DEPENDENCIES
        rails
    LOCK
    commit_all(head, "dependency bump")
    domains, properties = write_common_files(parent)
    workspace = File.join(parent, "workspace-unverified")

    stdout, stderr, status = run_verify(
      base, head, workspace,
      "--contract", "formal/contract.json", "--domains", domains, "--properties", properties
    )
    assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
    report = json(File.join(workspace, "private-report.json"))
    assert_equal "dependency_change", report.fetch("classification")
    assert_equal false, report.fetch("merge_safe")
    assert_equal true, report.fetch("dependency_change")
    assert_includes report.fetch("dependency_files_changed"), "Gemfile.lock"
    assert report.fetch("unverified_dependencies").any? { |row| row["path"] == "Gemfile.lock" }
    assert_equal false, report.dig("gates", "all_required_passed")

    dependencies = write_json(File.join(parent, "dependencies.json"), [
      { "id" => "rails-lock", "path" => "Gemfile.lock", "verified" => true }
    ])
    workspace2 = File.join(parent, "workspace-verified")
    stdout, stderr, status = run_verify(
      base, head, workspace2,
      "--contract", "formal/contract.json", "--domains", domains, "--properties", properties,
      "--dependencies", dependencies
    )
    assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
    verified = json(File.join(workspace2, "private-report.json"))
    assert_equal "dependency_change", verified.fetch("classification")
    assert_equal true, verified.fetch("merge_safe")
    assert_empty verified.fetch("unverified_dependencies")
    assert_equal 1, verified.fetch("dependencies").count { |row| row["verified"] == true }
  end

  def test_required_gate_missing_or_unverified_blocks_merge_safe_and_matching_evidence_allows_it
    parent, base, head, _base_commit = with_checkouts
    write(File.join(head, "README.md"), "# Neutral PR CI fixture\n\nGate test.\n")
    commit_all(head, "gate test safe change")
    config_dir = File.join(parent, "config")
    domains = write_json(File.join(config_dir, "domains.json"), DOMAINS)
    properties = write_json(File.join(config_dir, "properties.json"), PROPERTIES)
    input_path = write_json(File.join(config_dir, "input.json"), {
      "schema_version" => 1,
      "kind" => "rails_formal_pr_ci_input",
      "contract_path" => "formal/contract.json",
      "domains_file" => "domains.json",
      "properties" => PROPERTIES,
      "required_gates" => ["proof_gate"],
      "reproduction_commands" => ["ruby test/proof_gate_replay.rb"]
    })

    workspace = File.join(parent, "workspace-missing-gate")
    stdout, stderr, status = run_verify(
      base, head, workspace, "--input", input_path
    )
    assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
    missing = json(File.join(workspace, "private-report.json"))
    assert_equal "safe_change", missing.fetch("classification")
    assert_equal false, missing.fetch("merge_safe")
    assert_equal "blocked_missing_required_gate", missing.fetch("gate_decision")
    assert_includes missing.dig("gates", "missing_required_gate_ids"), "proof_gate"
    assert_equal false, missing.dig("gates", "all_required_passed")
    assert missing.fetch("reproduction_commands").any? { |row| row["source"] == "input" }

    # A self-declared passed gate without matching evidence digest is rejected.
    no_evidence_input = write_json(File.join(config_dir, "input-self-report.json"), {
      "schema_version" => 1,
      "kind" => "rails_formal_pr_ci_input",
      "contract_path" => "formal/contract.json",
      "domains_file" => "domains.json",
      "properties" => PROPERTIES,
      "required_gates" => ["proof_gate"],
      "gates" => [{ "id" => "proof_gate", "status" => "passed" }]
    })
    workspace2 = File.join(parent, "workspace-unverified-gate")
    stdout, stderr, status = run_verify(base, head, workspace2, "--input", no_evidence_input)
    assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
    unverified = json(File.join(workspace2, "private-report.json"))
    assert_equal false, unverified.fetch("merge_safe")
    assert_includes unverified.dig("gates", "unverified_required_gate_ids"), "proof_gate"

    # A supplied gate counts only with a matching local evidence digest.
    evidence_path = write(File.join(parent, "parent-gate-evidence.json"),
                          "{\"status\":\"passed\",\"test\":\"neutral-proof-gate\"}\n")
    evidence_sha = Digest::SHA256.file(evidence_path).hexdigest
    verified_input = write_json(File.join(config_dir, "input-verified-gate.json"), {
      "schema_version" => 1,
      "kind" => "rails_formal_pr_ci_input",
      "contract_path" => "formal/contract.json",
      "domains_file" => "domains.json",
      "properties" => PROPERTIES,
      "required_gates" => ["proof_gate"],
      "gates" => [{
        "id" => "proof_gate", "status" => "passed",
        "evidence_file" => "../parent-gate-evidence.json",
        "evidence_sha256" => evidence_sha
      }]
    })
    workspace3 = File.join(parent, "workspace-verified-gate")
    stdout, stderr, status = run_verify(base, head, workspace3, "--input", verified_input)
    assert_equal 0, status.exitstatus, "#{stdout}\n#{stderr}"
    verified = json(File.join(workspace3, "private-report.json"))
    assert_equal true, verified.fetch("merge_safe")
    assert_equal true, verified.dig("gates", "all_required_passed")
    gate_row = verified.dig("gates", "rows").find { |row| row["id"] == "proof_gate" }
    assert_equal "passed", gate_row.fetch("status")
    assert_equal true, gate_row.fetch("evidence_verified")
    assert_equal evidence_sha, gate_row.fetch("evidence_sha256")
  end

  def test_anonymous_summary_strips_all_identifiers_even_when_private_report_has_them
    parent, base, head, base_commit = with_checkouts
    secretish_property = "internal-customer-rule-42"
    secretish_dependency = "internal-dependency-42"
    contract = {
      "schema_version" => 1,
      "expressions" => [{ "id" => secretish_property, "source" => "x <= 1" }],
      "invariants" => [],
      "operations" => []
    }
    populate_checkout(base, contract: contract)
    git(base, "add", ".")
    base_commit = commit_all(base, "identifier fixture base")
    FileUtils.rm_rf(head)
    FileUtils.cp_r(base, head)
    write(File.join(head, "README.md"), "# Neutral PR CI fixture\n\nIdentifier test.\n")
    head_commit = commit_all(head, "identifier fixture head")
    config_dir = File.join(parent, "config")
    domains = write_json(File.join(config_dir, "domains.json"),
                         { secretish_property => { "x" => [0, 1, 2] } })
    input_path = write_json(File.join(config_dir, "input.json"), {
      "schema_version" => 1,
      "kind" => "rails_formal_pr_ci_input",
      "contract_path" => "formal/contract.json",
      "domains_file" => "domains.json",
      "properties" => [{ "id" => secretish_property, "paths" => ["app/policies/approval_policy.rb"] }],
      "dependencies" => [{ "id" => secretish_dependency, "verified" => false }],
      "reproduction_commands" => ["ruby private/#{secretish_property}/reproduce.rb"]
    })
    workspace = File.join(parent, "workspace")
    stdout, stderr, status = run_verify(base, head, workspace, "--input", input_path)
    assert_equal 3, status.exitstatus, "#{stdout}\n#{stderr}"
    anonymous = json(File.join(workspace, "anonymous-summary.json"))
    private_report = json(File.join(workspace, "private-report.json"))
    anonymous_text = File.read(File.join(workspace, "anonymous-summary.json"), encoding: "utf-8")
    [secretish_property, secretish_dependency, base_commit, head_commit,
     base, head, workspace, "reproduce.rb"].each do |needle|
      refute_includes anonymous_text, needle, "anonymous summary leaked #{needle.inspect}"
    end
    assert_equal 1, anonymous.dig("counts", "unverified_dependencies")
    assert_equal false, anonymous.fetch("merge_safe")
    assert_includes private_report.fetch("unverified_dependencies").map { |row| row["id"] }, secretish_dependency
    assert private_report.fetch("reproduction_commands").any? { |row| row["command"].to_s.include?(secretish_property) }
  end
end
