# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"
require "digest"
require_relative "../tools/assurance_proposal_review"

class AssuranceProposalReviewTest < Minitest::Test
  P = RailsFormal::AssuranceProposalReview

  def test_binding_requires_both_scope_and_exact_request_identity
    review = P.baseline
    original = Marshal.load(Marshal.dump(review))
    plans = P.plans
    result = P.compare(review, plans, original)
    assert_empty result.fetch(:drift)
    assert_equal 244, result.fetch(:conditions)
    refute result.fetch(:close_allowed)
    assert_equal "not_run", result.fetch(:execution)

    rows = review.fetch(:issues).to_h { |row| [row.fetch(:number), row] }
    rows.fetch(33)[:revision] += "-changed"
    rows.fetch(36)[:body_sha256] = "0" * 64
    rows.fetch(95)[:contract_requests].values.first["depends_on"] = [9999]
    rows.fetch(55)[:contract_requests].fetch("55.C1")["mandatory"] = false
    rows.fetch(56)[:contract_requests].clear
    rows.fetch(57)[:contract_requests]["57.EXTRA"] = {}
    plans.fetch("rails").fetch("issues").delete("64")
    drift = P.compare(review, plans, original).fetch(:drift)
    assert_equal [33, 36, 55, 56, 57, 64, 95], drift.keys.sort
    assert_includes drift.fetch(55), "55.C1"
    assert_includes drift.fetch(57), "57.EXTRA"
    plans.fetch("priority")["repository_id"] = "wrong"
    assert_raises(ArgumentError) { P.compare(review, plans, original) }
  end

  def test_rails_55_to_57_conditions_reference_existing_check_commands
    criteria = P.plans.fetch("rails").fetch("issues")
    expected = {
      "55" => {
        "55.C1" => %w[policy_expression_backends policy_expression],
        "55.C2" => %w[policy_expression_backends policy_expression_typing],
        "55.C3" => %w[policy_expression_backends],
        "55.C4" => %w[policy_expression_backends],
        "55.U1" => %w[policy_expression_translation_validation policy_expression_backends],
        "55.U2" => %w[policy_expression_translation_validation]
      },
      "56" => {
        "56.C1" => %w[issue56_semantic_diff],
        "56.C2" => %w[issue56_semantic_diff],
        "56.C3" => %w[issue56_semantic_diff],
        "56.C4" => %w[issue56_semantic_diff],
        "56.U1" => %w[semantic_diff_incomparable],
        "56.U2" => %w[semantic_diff_incomparable]
      },
      "57" => {
        "57.C1" => %w[issue57_semantic_diff],
        "57.C2" => %w[issue57_semantic_diff],
        "57.C3" => %w[issue57_semantic_diff],
        "57.U1" => %w[issue57_semantic_diff],
        "57.U2" => %w[issue57_semantic_diff]
      }
    }
    commands = P.plans.fetch("rails").fetch("commands")

    expected.each do |issue, conditions|
      issue_criteria = criteria.fetch(issue).fetch("criteria")
      assert_equal conditions.keys.sort, issue_criteria.keys.sort
      conditions.each do |id, checks|
        criterion = issue_criteria.fetch(id)
        assert_equal checks, criterion.fetch("checks"), id
        checks.each do |check|
          command = commands.fetch(check)
          match = %r{\Aruby test/(.+?)\.rb(?:\s|\z)}.match(command)
          assert match, "#{id} check #{check} is not a Ruby test command: #{command}"
          assert File.file?(File.expand_path("../test/#{match[1]}.rb", __dir__)),
                 "#{id} check #{check} references missing test file: #{command}"
        end
      end
    end
    assert_equal 17, expected.values.sum(&:size)
  end

  def test_priority_contract_proposals_bind_pending_expectations_and_real_test_commands
    plan = P.plans.fetch("priority")
    assert P.validate_priority_contracts!(plan)
    refute plan.fetch("close_allowed")

    expected_checks = {
      "33.RF.33.C1" => %w[rf33_portfolio rf33_gate_binding rf33_request_replay rf33_concurrent rf33_mutation rf33_independent_contract],
      "36.RF.36.C1" => %w[rf36_gem_replay rf36_negative rf36_native_cli rf36_effects_cli rf36_real_rails_d11],
      "95.G101" => %w[ml50_contract ml50_boundary ml50_boundary_evidence ml50_recheck],
      "95.G102" => %w[ml50_packets ml50_summary ml50_recheck]
    }

    expected_checks.each do |id, checks|
      entry = plan.fetch("issues").values.flat_map { |issue| issue.fetch("criteria").to_a }.to_h.fetch(id)
      assert_equal checks, entry.fetch("checks"), id
      assert_operator entry.fetch("evidence_requirements").size, :>=, 3, id
      assert entry.fetch("expected_proposition").include?("independent") || id == "95.G102", id
      refute entry.keys.any? { |key| key.match?(/approval|approved|signature/i) }, id
      checks.each do |command_id|
        command = plan.fetch("commands").fetch(command_id)
        if command_id == "rf36_real_rails_d11"
          assert_equal "bundle exec ruby rails_example/test/active_record_request_test.rb", command
          assert File.file?(File.expand_path("../rails_example/test/active_record_request_test.rb", __dir__)), command
        else
          assert_match(%r{\Aruby test/[A-Za-z0-9_]+_test\.rb --seed [1-9][0-9]*\z}, command)
          assert File.file?(File.expand_path("../#{command.split[1]}", __dir__)), command
        end
      end
    end
  end

  def test_rf36_proposal_keeps_synthetic_probe_and_real_rails_oracles_separate
    plan = P.plans.fetch("priority")
    entry = plan.fetch("issues").fetch("36").fetch("criteria").fetch("36.RF.36.C1")
    expectation = entry.fetch("acceptance_expectation")
    policy = expectation.fetch("policy_decision_oracle")
    assert_equal "test/fixtures/rf36/independent_expectation.json", policy.fetch("file")
    synthetic = expectation.fetch("synthetic_installed_gem_database_probe")
    assert_equal "test/fixtures/rf36/database_probe.rb", synthetic.fetch("probe_file")
    assert_equal "test/fixtures/rf36/leave_service.rb", synthetic.fetch("service_file")
    assert_equal "lib/rails_formal/leave_database_effects.rb", synthetic.fetch("row_and_sql_oracle_file")
    assert_equal "test/fixtures/rf36/database_expectation.json", synthetic.fetch("database_expectation_file")
    assert_equal "e6a2b5551aee8b4855587ee6cc96c30d722f31ecbabb76b5e6ff16d321a7fde0",
                 synthetic.fetch("database_expectation_sha256")
    assert_equal "rf36_effects_cli", synthetic.fetch("independent_oracle_test_command_id")
    assert_equal plan.fetch("commands").fetch("rf36_effects_cli"), synthetic.fetch("independent_oracle_test_command")
    assert_equal [[17, 42], [17, 43], [18, 42], [18, 43]], synthetic.fetch("request_employee_pairs")
    assert_equal %w[request_id approved], synthetic.fetch("audit_columns")
    refute synthetic.fetch("audit_columns").include?("actor_id")

    rails = expectation.fetch("real_rails_d11_observation")
    assert_equal "rf36_real_rails_d11", rails.fetch("command_id")
    assert_equal plan.fetch("commands").fetch("rf36_real_rails_d11"), rails.fetch("command")
    assert_equal "rails_example/Gemfile", rails.dig("environment", "BUNDLE_GEMFILE")
    assert_equal "rails_example/test/active_record_request_test.rb", rails.fetch("harness_and_assertions_file")
    assert_equal "test/fixtures/rf36/RailsD03.lean", rails.fetch("lean_finite_model_file")
    assert_equal [[17001, 42001], [17002, 42002], [17003, 42001], [17004, 42002]],
                 rails.fetch("request_owner_pairs")
    assert_equal %w[event actor_id employee_id request_id], rails.fetch("audit_identity_fields")
    assert_includes rails.fetch("policy_rejection_effect"), "commits"
    assert_includes rails.fetch("injected_exception_effect"), "snapshots restore"
    [policy.fetch("file"), synthetic.fetch("probe_file"), synthetic.fetch("service_file"),
     synthetic.fetch("row_and_sql_oracle_file"), synthetic.fetch("database_expectation_file"),
     "test/rf36_effects_cli_test.rb", rails.fetch("harness_and_assertions_file"),
     rails.fetch("lean_finite_model_file")].each do |path|
      assert File.file?(File.expand_path("../#{path}", __dir__)), path
    end
    assert_operator expectation.fetch("limits").length, :>=, 3
  end

  def test_rf36_database_expectation_is_present_and_byte_bound
    source = File.expand_path("../test/fixtures/rf36/database_expectation.json", __dir__)
    bytes = File.binread(source)
    assert_equal P::PRIORITY_RF36_DATABASE_EXPECTATION_SHA256, Digest::SHA256.hexdigest(bytes)

    Dir.mktmpdir do |root|
      error = assert_raises(ArgumentError) { P.validate_priority_rf36_database_expectation!(root) }
      assert_match(/missing independent RF36 database expectation/, error.message)

      target = File.join(root, P::PRIORITY_RF36_DATABASE_EXPECTATION_PATH)
      FileUtils.mkdir_p(File.dirname(target))
      File.binwrite(target, bytes)
      assert P.validate_priority_rf36_database_expectation!(root)

      File.binwrite(target, bytes.sub("\"schema_version\": 1", "\"schema_version\": 2"))
      error = assert_raises(ArgumentError) { P.validate_priority_rf36_database_expectation!(root) }
      assert_match(/digest mismatch/, error.message)
    end
  end

  def test_rf36_database_expectation_rejects_a_linked_fixture
    Dir.mktmpdir do |root|
      target = File.join(root, P::PRIORITY_RF36_DATABASE_EXPECTATION_PATH)
      FileUtils.mkdir_p(File.dirname(target))
      backing = File.join(root, "elsewhere.json")
      File.binwrite(backing, File.binread(File.expand_path("../test/fixtures/rf36/database_expectation.json", __dir__)))
      begin
        File.symlink(backing, target)
      rescue NotImplementedError, SystemCallError => error
        skip "symlink creation unavailable: #{error.class}: #{error.message}"
      end

      error = assert_raises(ArgumentError) { P.validate_priority_rf36_database_expectation!(root) }
      assert_match(/must not resolve through a link/, error.message)
    end
  end

  def test_priority_contract_proposals_reject_missing_evidence_and_untracked_commands
    plan = Marshal.load(Marshal.dump(P.plans.fetch("priority")))
    plan.fetch("issues").fetch("33").fetch("criteria").fetch("33.RF.33.C1")["evidence_requirements"] = []
    assert_raises(ArgumentError) { P.validate_priority_contracts!(plan) }

    plan = Marshal.load(Marshal.dump(P.plans.fetch("priority")))
    plan.fetch("commands")["rf33_concurrent"] = "ruby test/not_tracked_test.rb --seed 33"
    assert_raises(ArgumentError) { P.validate_priority_contracts!(plan) }

    plan = Marshal.load(Marshal.dump(P.plans.fetch("priority")))
    plan.fetch("commands")["unused"] = "ruby test/rf33_request_replay_test.rb --seed 33"
    assert_raises(ArgumentError) { P.validate_priority_contracts!(plan) }
  end

  def test_priority_contracts_reject_missing_or_altered_independent_expectations
    ids = %w[33.RF.33.C1 36.RF.36.C1 95.G101 95.G102]
    ids.each do |id|
      plan = Marshal.load(Marshal.dump(P.plans.fetch("priority")))
      entry = plan.fetch("issues").values.flat_map { |issue| issue.fetch("criteria").to_a }.to_h.fetch(id)
      entry.delete("acceptance_expectation")
      assert_raises(ArgumentError) { P.validate_priority_contracts!(plan) }
    end

    mutations = {
      "33.RF.33.C1" => ->(expectation) { expectation.fetch("status_counts")["409"] = 65 },
      "36.RF.36.C1" => ->(expectation) { expectation.fetch("synthetic_installed_gem_database_probe").fetch("request_employee_pairs")[1][1] = 44 },
      "95.G101" => ->(expectation) { expectation.fetch("fee_rule")["threshold"] = 374 },
      "95.G102" => ->(expectation) { expectation.fetch("required_packet_fields").delete("next_work_id") }
    }
    mutations.each do |id, mutate|
      plan = Marshal.load(Marshal.dump(P.plans.fetch("priority")))
      entry = plan.fetch("issues").values.flat_map { |issue| issue.fetch("criteria").to_a }.to_h.fetch(id)
      mutate.call(entry.fetch("acceptance_expectation"))
      error = assert_raises(ArgumentError) { P.validate_priority_contracts!(plan) }
      assert_match(/independent acceptance expectation/, error.message)
    end

    plan = Marshal.load(Marshal.dump(P.plans.fetch("priority")))
    entry = plan.fetch("issues").fetch("36").fetch("criteria").fetch("36.RF.36.C1")
    entry.fetch("acceptance_expectation").fetch("real_rails_d11_observation")["command"] =
      "bundle exec ruby rails_example/test/different_test.rb"
    error = assert_raises(ArgumentError) { P.validate_priority_contracts!(plan) }
    assert_match(/independent acceptance expectation/, error.message)
  end

  def test_priority_contract_command_identity_and_seed_cannot_be_changed
    plan = Marshal.load(Marshal.dump(P.plans.fetch("priority")))
    plan.fetch("commands")["rf33_independent_contract"] =
      "ruby test/rf33_independent_contract_test.rb --seed 34"
    error = assert_raises(ArgumentError) { P.validate_priority_contracts!(plan) }
    assert_match(/command catalog differs/, error.message)

    plan = Marshal.load(Marshal.dump(P.plans.fetch("priority")))
    plan.fetch("commands").delete("ml50_recheck")
    assert_raises(ArgumentError) { P.validate_priority_contracts!(plan) }

    plan = Marshal.load(Marshal.dump(P.plans.fetch("priority")))
    plan.fetch("commands")["rf36_real_rails_d11"] = "bundle exec ruby rails_example/test/other.rb"
    error = assert_raises(ArgumentError) { P.validate_priority_contracts!(plan) }
    assert_match(/invalid priority proposal test commands/, error.message)
  end

  def test_priority_criterion_contract_drafts_match_active_shape_and_survive_fresh_capture
    snapshot = P::R::S.catalog_file(File.join(P::R::ROOT, "github_issue_state.json"))
    first_review = P.bindings(snapshot, now: Time.iso8601(snapshot.fetch("captured_at")))
    plan = P.plans.fetch("priority")
    draft = P.plans.fetch("priority_drafts")
    assert P.validate_priority_criterion_contract_drafts!(draft, plan)
    assert_equal %w[33.RF.33.C1 36.RF.36.C1 95.G101 95.G102], draft.fetch("contracts").keys.sort
    draft.fetch("contracts").each do |id, contract|
      assert_equal P::PRIORITY_DRAFT_CONTRACT_FIELDS, contract.keys.sort, id
      RailsFormal::Assurance.validate_contract!(id, contract)
      assert_equal "not_reviewed", contract.dig("provenance", "review_state"), id
      assert_equal false, draft.dig("authority", "active_ledger_write"), id
      assert_equal true, contract.fetch("awaiting_evidence"), id
      assert_equal plan.fetch("issues").fetch(id.split(".").first).fetch("criteria").fetch(id)
                          .fetch("acceptance_expectation"), contract.fetch("acceptance_expectation"), id
      assert_equal contract.fetch("expected_executions").first.fetch("input"),
                   contract.dig("check_method", "input"), id
      assert_equal contract.fetch("provenance").fetch("criterion_request").fetch("normalized_sha256"),
                   contract.fetch("normalized_sha256"), id
    end

    fresh_snapshot = snapshot.merge("captured_at" => Time.now.utc.iso8601)
    fresh_review = P.bindings(fresh_snapshot, now: Time.now.utc)
    refute_equal first_review.fetch(:snapshot_sha256), fresh_review.fetch(:snapshot_sha256)
    assert P.validate_priority_criterion_contract_drafts!(draft, plan)
    fresh_result = P.compare(fresh_review, P.plans, P.baseline)
    assert_empty fresh_result.fetch(:drift)

    altered = Marshal.load(Marshal.dump(draft))
    altered.fetch("contracts").fetch("95.G101").fetch("required_evidence").delete("artifact")
    assert_raises(ArgumentError) do
      P.validate_priority_criterion_contract_drafts!(altered, plan)
    end
    missing = Marshal.load(Marshal.dump(draft))
    missing.fetch("contracts").fetch("33.RF.33.C1").delete("check_method")
    assert_raises(ArgumentError) do
      P.validate_priority_criterion_contract_drafts!(missing, plan)
    end
    provenance_drift = Marshal.load(Marshal.dump(draft))
    provenance_drift.fetch("contracts").fetch("36.RF.36.C1").fetch("provenance")["issue_body_sha256"] = "0" * 64
    assert_raises(ArgumentError) do
      P.validate_priority_criterion_contract_drafts!(provenance_drift, plan)
    end

    changed_snapshot = Marshal.load(Marshal.dump(fresh_snapshot))
    changed_snapshot.fetch("issues").find { |issue| issue.fetch("number") == 33 }["revision"] += "-changed"
    changed_review = P.bindings(changed_snapshot, now: Time.now.utc)
    changed_result = P.compare(changed_review, P.plans, P.baseline)
    assert_includes changed_result.fetch(:drift).keys, 33
  end

  def test_priority_draft_cli_emits_separate_candidate_and_refuses_active_ledger_path
    original_snapshot = P::R::S.catalog_file(File.join(P::R::ROOT, "github_issue_state.json"))
    repository_root = File.expand_path("..", __dir__)
    Dir.mktmpdir do |dir|
      snapshot = File.join(dir, "fresh-issues.json")
      captured_at = Time.now.utc.iso8601
      File.write(snapshot, JSON.generate(original_snapshot.merge("captured_at" => captured_at)))
      output = File.join(dir, "drafts.json")
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, "tools/assurance_proposal_review.rb",
                                               snapshot, "--emit-drafts", output, chdir: repository_root)
      assert status.success?, stderr
      summary = JSON.parse(stdout)
      assert_equal "not_reviewed", summary.fetch("review_state")
      assert_equal false, summary.fetch("close_allowed")
      assert_equal "rails_formal_criterion_contract_drafts", JSON.parse(File.read(output)).fetch("kind")

      original_bytes = File.binread(output)
      _, existing_error, existing_status = Open3.capture3(RbConfig.ruby, "tools/assurance_proposal_review.rb",
                                                            snapshot, "--emit-drafts", output, chdir: repository_root)
      assert_equal 2, existing_status.exitstatus
      assert_match(/exist/, existing_error)
      assert_equal original_bytes, File.binread(output)

      _, option_error, option_status = Open3.capture3(RbConfig.ruby, "tools/assurance_proposal_review.rb",
                                                       snapshot, "--unknown", File.join(dir, "bad.json"),
                                                       chdir: repository_root)
      assert_equal 2, option_status.exitstatus
      assert_match(/unknown option/, option_error)

      changed_snapshot = Marshal.load(Marshal.dump(original_snapshot))
      changed_snapshot.fetch("issues").find { |issue| issue.fetch("number") == 33 }["revision"] += "-changed"
      changed_snapshot["captured_at"] = Time.now.utc.iso8601
      changed_path = File.join(dir, "changed-issues.json")
      File.write(changed_path, JSON.generate(changed_snapshot))
      rejected_output = File.join(dir, "must-not-exist.json")
      _, drift_error, drift_status = Open3.capture3(RbConfig.ruby, "tools/assurance_proposal_review.rb",
                                                     changed_path, "--emit-drafts", rejected_output,
                                                     chdir: repository_root)
      assert_equal 2, drift_status.exitstatus
      assert_match(/drift/, drift_error)
      refute File.exist?(rejected_output)

      protected_output = File.join(P::R::ROOT, "criterion_contracts.json")
      _, error, refused = Open3.capture3(RbConfig.ruby, "tools/assurance_proposal_review.rb",
                                          snapshot, "--emit-drafts", protected_output, chdir: repository_root)
      assert_equal 2, refused.exitstatus
      assert_match(/cannot replace an active ledger/, error)
    end
  end
end
