# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/approval_cli"
require_relative "../lib/rails_formal/spec_answerability_gate"

class G1DiscountEndToEndTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  CLI = File.join(REPO_ROOT, "tools", "spec_workflow.rb")
  IMPL_FIXTURE = File.join(REPO_ROOT, "test", "fixtures", "g1_discount", "discount_pricing.rb")

  def run_cli(*args)
    out, err, st = Open3.capture3("ruby", CLI, *args, chdir: REPO_ROOT)
    assert st.success?, "CLI failed: #{args.join(' ')}\nstderr: #{err}\nstdout: #{out}"
    JSON.parse(out)
  end

  def test_missing_example_is_reported_and_candidate_without_training_coverage_is_rejected
    missing = run_cli("generalize", "--domain", "discount", "--training-examples", "[]")
    assert_equal "missing_example", missing["status"]
    assert_empty missing["candidates"]
    assert_empty missing["surviving_candidate_ids"]

    narrowed_by_training = run_cli(
      "generalize", "--domain", "discount",
      "--training-examples", '[{"price":101,"rate":10,"output":90}]'
    )
    assert_equal "candidates_generated", narrowed_by_training["status"]
    assert_equal ["discount_A_floor_after"], narrowed_by_training["surviving_candidate_ids"]
    rejected = narrowed_by_training["rejected_candidates"].find { |c| c["candidate_id"] == "discount_B_floor_discount" }
    refute_nil rejected
    assert rejected["rejection_reasons"].any? { |r| r.include?("missing_training_example_coverage") }
  end

  def test_g1_discount_training_approval_narrowing_mutation_invalidation_and_counterexample
    Dir.mktmpdir("g1-discount-e2e") do |dir|
      state = File.join(dir, "state.json")
      temp_impl = File.join(dir, "discount_pricing.rb")
      FileUtils.cp(IMPL_FIXTURE, temp_impl)

      # 1. Extract the mandatory training example (100 JPY, 10%) -> 90 JPY.
      extracted = run_cli("extract", "--domain", "discount", "--state", state)
      training = extracted["expectations"].select { |e| e.dig("operation", "args") == [100, 10] }
      assert_equal 1, training.length
      assert_equal 90, training.first["expected_value"]
      assert_equal 90, training.first["observed_value"]
      assert_equal "passed", training.first["execution_status"]

      # 2. Both rounding candidates survive and include the training example.
      generalized = run_cli("generalize", "--domain", "discount", "--state", state)
      assert_equal "candidates_generated", generalized["status"]
      assert_equal %w[discount_A_floor_after discount_B_floor_discount], generalized["surviving_candidate_ids"].sort
      generalized["candidates"].each do |candidate|
        assert_equal true, candidate["includes_training_examples"], "#{candidate['id']} must include the training example"
        row = candidate["training_example_coverage"].find { |r| r["input"] == { "price" => 100, "rate" => 10 } }
        refute_nil row
        assert_equal 90, row["expected"]
        assert_equal 90, row["observed"]
      end

      # 3. Ask (101, 10): candidates disagree -> underspecified with 90 vs 91 and clarification.
      asked = run_cli("ask", "--domain", "discount", "--state", state, "--price", "101", "--rate", "10")
      assert_equal "underspecified", asked["status"]
      assert_equal "未規定", asked["status_label_ja"]
      assert_nil asked["answer"]
      assert_equal 90, asked.dig("distinguishing_example", "candidate_outputs", 0, "output")
      assert_equal 91, asked.dig("distinguishing_example", "candidate_outputs", 1, "output")
      assert_equal "101円を10%引きにした結果は90円と91円のどちらか。端数はどの段階で処理するか", asked["clarification_prompt_ja"]

      # 4a. Narrowing without an independent signed approval is refused.
      refused = run_cli(
        "ask", "--domain", "discount", "--state", state,
        "--approve-example", '{"price":101,"rate":10}', "--approved-output", "90",
        "--decision-kind", "single_point_answer",
        "--approver", "ci", "--rationale", "automated approval is not independent"
      )
      assert_equal "approval_required", refused["status"]
      assert_equal false, refused["approval_verified"]

      unsigned_human = run_cli(
        "ask", "--domain", "discount", "--state", state,
        "--approve-example", '{"price":101,"rate":10}', "--approved-output", "90",
        "--decision-kind", "single_point_answer",
        "--approver", "domain_owner", "--approved-at", "2026-12-18T00:00:00Z",
        "--rationale", "Unsigned typed CLI metadata must not narrow candidates"
      )
      assert_equal "approval_required", unsigned_human["status"]
      assert_includes unsigned_human["reason"], "externally signed Ed25519 approval is required"
      assert_equal false, unsigned_human["approval_verified"]

      # 4b. Narrow using an externally signed Ed25519 approval for (101,10)->90.
      keypair = RailsFormal::ApprovalCli.generate_keypair
      wrong_keypair = RailsFormal::ApprovalCli.generate_keypair
      public_key_path = File.join(dir, "approval_public_key.pem")
      wrong_public_key_path = File.join(dir, "wrong_public_key.pem")
      File.write(public_key_path, keypair["public_key_pem"], encoding: "utf-8")
      File.write(wrong_public_key_path, wrong_keypair["public_key_pem"], encoding: "utf-8")
      state_snapshot = JSON.parse(File.read(state, encoding: "utf-8"))
      approval_binding = RailsFormal::ApprovalCli.approval_binding(domain: "discount", state: state_snapshot)
      approval_record = RailsFormal::ApprovalCli.build_record(
        approver: "domain_owner",
        rationale: "Independent business approval: round after discount using floor",
        approved_at: "2026-12-18T00:00:00Z",
        decision_kind: "single_point_answer",
        domain: "discount",
        subject_binding: approval_binding,
        approved_input: { "price" => 101, "rate" => 10 },
        approved_output: 90
      )
      signed_approval = RailsFormal::ApprovalCli.sign_record(
        approval_record, private_key: keypair["private_key"], key_id: "e2e-test-domain-owner"
      )
      signed_approval_path = File.join(dir, "signed_approval.json")
      File.write(signed_approval_path, JSON.generate(signed_approval), encoding: "utf-8")

      approval_args = [
        "ask", "--domain", "discount", "--state", state,
        "--approve-example", '{"price":101,"rate":10}', "--approved-output", "90",
        "--decision-kind", "single_point_answer",
        "--approver", "domain_owner",
        "--approved-at", "2026-12-18T00:00:00Z",
        "--rationale", "Independent business approval: round after discount using floor",
        "--approval-public-key", public_key_path
      ]

      # Negative: forged signature, wrong key, altered payload, stale binding.
      forged = JSON.parse(JSON.generate(signed_approval))
      forged["signature"]["signature_hex"] = (forged["signature"]["signature_hex"].start_with?("0") ? "1" : "0") +
                                             forged["signature"]["signature_hex"][1..]
      forged_path = File.join(dir, "forged_approval.json")
      File.write(forged_path, JSON.generate(forged), encoding: "utf-8")
      forged_result = run_cli(*approval_args, "--approval-record", forged_path)
      assert_equal "approval_rejected", forged_result["status"]
      assert_equal false, forged_result["approval_verified"]

      wrong_key_result = run_cli(
        *approval_args[0..-2], wrong_public_key_path, "--approval-record", signed_approval_path
      )
      assert_equal "approval_rejected", wrong_key_result["status"]

      altered = JSON.parse(JSON.generate(signed_approval))
      altered["approved_example"]["output"] = 91
      altered_path = File.join(dir, "altered_approval.json")
      File.write(altered_path, JSON.generate(altered), encoding: "utf-8")
      altered_result = run_cli(*approval_args, "--approval-record", altered_path)
      assert_equal "approval_rejected", altered_result["status"]

      stale_record = RailsFormal::ApprovalCli.build_record(
        approver: "domain_owner",
        rationale: "Independent business approval: round after discount using floor",
        approved_at: "2026-12-18T00:00:00Z",
        decision_kind: "single_point_answer",
        domain: "discount",
        subject_binding: approval_binding.merge("active_candidate_ids" => ["discount_A_floor_after"]),
        approved_input: { "price" => 101, "rate" => 10 },
        approved_output: 90
      )
      stale_signed = RailsFormal::ApprovalCli.sign_record(
        stale_record, private_key: keypair["private_key"], key_id: "e2e-test-domain-owner"
      )
      stale_path = File.join(dir, "stale_approval.json")
      File.write(stale_path, JSON.generate(stale_signed), encoding: "utf-8")
      stale_result = run_cli(*approval_args, "--approval-record", stale_path)
      assert_equal "approval_rejected", stale_result["status"]
      assert_includes stale_result["reason"], "stale or mismatched"

      narrowed = run_cli(*approval_args, "--approval-record", signed_approval_path)
      assert_equal "candidates_narrowed", narrowed["status"]
      assert_equal true, narrowed["approval_verified"]
      assert_equal ["discount_A_floor_after"], narrowed["surviving_candidate_ids"]
      assert_equal false, narrowed["general_rule_normatively_approved"]
      assert_equal "single_point_answer", narrowed["single_point_vs_general_rule"]
      assert_equal "domain_owner", narrowed.dig("approval_record", "approver")
      assert_equal true, narrowed.dig("approval_record", "signature_verified")
      assert_equal "ed25519", narrowed.dig("approval_record", "external_signature", "scheme")
      assert_equal "e2e-test-domain-owner", narrowed.dig("approval_record", "external_signature", "key_id")
      assert_equal ["discount_B_floor_discount"], narrowed["rejected_candidates"].map { |c| c["candidate_id"] }
      assert_includes narrowed["rejected_candidates"].first["rejection_reason"], "disagreed_on_approved_input"

      # 4c. Unified typed view + deterministic render + parent/child contract graph.
      view = run_cli("view", "--domain", "discount", "--state", state,
                     "--approval-public-key", public_key_path)
      assert_equal 1, view["unified_spec_schema_version"]
      assert_equal "SPEC-DISCOUNT-FLOOR-01", view.dig("unified_spec", "spec_id")
      assert_equal [], view.dig("unified_spec", "db_changes")
      assert_equal [], view.dig("unified_spec", "external_side_effects")
      assert_includes view["human_short_text_ja"], "支払額切捨て"
      render_check = RailsFormal::SpecAnswerabilityGate.verify_unified_render(
        spec: view["unified_spec"], rendered: view["unified_render"]
      )
      assert_equal true, render_check["valid"], render_check["errors"].inspect
      assert_equal "verified", view.dig("contract_graph_report", "status")
      assert_empty view.dig("contract_graph_report", "unlisted_side_effects")

      # 5. Correspondence for the original implementation (candidate A) succeeds.
      verified = run_cli(
        "correspond", "--domain", "discount", "--state", state, "--impl-file", temp_impl,
        "--approval-public-key", public_key_path
      )
      assert_equal "correspondence_verified_within_declared_tcb", verified["diagnosis"]
      assert_equal true, verified["impl_matches_spec_on_pbt_and_boundaries"]
      assert_equal true, verified.dig("ast_extraction", "extracted")
      assert_equal "floor_after", verified.dig("ast_extraction", "symbol")
      assert_equal true, verified["ast_mode_matches_candidate"]

      # Narrowed + corresponded implementation query is answerable for this input.
      impl_answer = run_cli(
        "ask", "--domain", "discount", "--state", state,
        "--price", "101", "--rate", "10", "--question-kind", "current_implementation",
        "--approval-public-key", public_key_path
      )
      assert_equal "answerable_from_spec", impl_answer["status"], impl_answer.inspect
      assert_equal 90, impl_answer["answer"]

      fresh = run_cli("reverify", "--state", state)
      assert_equal true, fresh["fresh"]
      assert_empty fresh["stale_artifacts"]

      # 6. Mutate the implementation to reversed rounding on disk.
      original_source = File.read(temp_impl, encoding: "utf-8")
      mutated_source = original_source.sub("ROUNDING_MODE = :floor_after", "ROUNDING_MODE = :floor_discount")
      refute_equal original_source, mutated_source
      File.write(temp_impl, mutated_source, encoding: "utf-8")

      # 7. Re-verification detects stale evidence and invalidates prior stages.
      stale = run_cli("reverify", "--state", state)
      assert_equal false, stale["fresh"]
      assert_includes stale["stale_artifacts"], "source_sha256"
      assert_includes stale["invalidated_stages"], "correspond"
      assert_includes stale["invalidated_stages"], "ask"

      stale_ask = run_cli("ask", "--domain", "discount", "--state", state,
                          "--price", "101", "--rate", "10", "--approval-public-key", public_key_path)
      assert_equal "evidence_stale", stale_ask["status"]
      assert_includes Array(stale_ask["stale_artifacts"]), "source_sha256"

      # 8. Correspondence reports an approved-spec violation with a concrete counterexample.
      violated = run_cli(
        "correspond", "--domain", "discount", "--state", state, "--impl-file", temp_impl,
        "--approval-public-key", public_key_path
      )
      assert_equal "impl_violates_approved_spec", violated["diagnosis"]
      assert_equal false, violated["impl_matches_spec_on_pbt_and_boundaries"]
      assert_equal true, violated["invalidates_prior_correspondence"]
      assert_equal false, violated["ast_mode_matches_candidate"]
      boundary = violated["boundary_mismatches"].find { |m| m["input"] == { "price" => 101, "rate" => 10 } }
      refute_nil boundary
      assert_equal 91, boundary["impl"]
      assert_equal 90, boundary["spec"]
      concrete = violated["concrete_counterexample"]
      refute_nil concrete
      assert concrete["input"].is_a?(Hash)
      refute_equal concrete["impl"], concrete["spec"]

      state_doc = JSON.parse(File.read(state, encoding: "utf-8"))
      assert_equal ["discount_A_floor_after"], state_doc["active_candidate_ids"]
      assert_equal 1, state_doc["approval_history"].length
      assert state_doc["stages"].key?("extract")
      assert state_doc["stages"].key?("generalize")
      assert state_doc["stages"].key?("ask")
      assert state_doc["stages"].key?("correspond")
    end
  end
end
