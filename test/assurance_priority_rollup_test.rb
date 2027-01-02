# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "rbconfig"
require_relative "../tools/assurance_priority_rollup"

class AssurancePriorityRollupTest < Minitest::Test
  S = RailsFormal::AssurancePriorityRollup
  O = RailsFormal::AssurancePriorityObserve
  P = RailsFormal::AssuranceProposalReview
  R = RailsFormal::AssuranceProposalRun

  def context
    plans = P.plans
    priority = plans.fetch("priority")
    drafts = plans.fetch("priority_drafts")
    root = O.repository_root
    proposal = File.join(P::R::ROOT, "priority_contract_proposals.json")
    draft = File.join(P::R::ROOT, "priority_criterion_contract_drafts.json")
    {
      head: R.git("rev-parse", "--verify", "HEAD^{commit}"), priority: priority, drafts: drafts,
      snapshot_file_sha256: "a" * 64, snapshot_semantic_sha256: "b" * 64,
      proposal_path: proposal, draft_path: draft,
      sources: O::COMMANDS.keys.to_h { |id| [id, O.parse_command!(id)[2]] }
    }
  end

  def observation_for(id, ctx)
    command, argv, source = O.parse_command!(id)
    environment = O.environment_overrides(id)
    input_hashes = {
      "snapshot_file_sha256" => ctx.fetch(:snapshot_file_sha256),
      "snapshot_semantic_sha256" => ctx.fetch(:snapshot_semantic_sha256),
      "proposal_sha256" => Digest::SHA256.file(ctx.fetch(:proposal_path)).hexdigest,
      "draft_sha256" => Digest::SHA256.file(ctx.fetch(:draft_path)).hexdigest,
      "command_source_sha256" => Digest::SHA256.file(source).hexdigest,
      "tool_sha256" => Digest::SHA256.file(File.join(O.repository_root, "tools/assurance_priority_observe.rb")).hexdigest,
      "environment_sha256" => O.environment_digest(environment),
      "additional_input_sha256" => O.command_source_inputs(id, source).reject { |path, _| path == source }
        .transform_keys { |path| Pathname.new(path).relative_path_from(Pathname.new(O.repository_root)).to_s.tr("\\", "/") }
    }
    counts = if id == "rf36_real_rails_d11"
               { "create_cases" => 168, "approval_cases" => 63, "lean_cases" => 294 }
             else
               { "runs" => 1, "assertions" => 1, "failures" => 0, "errors" => 0, "skips" => 0 }
             end
    input = { "checkout_head" => ctx.fetch(:head), "command_id" => id, "command" => command,
              "argv" => argv, "hashes" => input_hashes }
    {
      "kind" => "priority_command_execution_observation", "command_id" => id, "command" => command,
      "argv" => argv, "environment_overrides" => environment,
      "criterion_ids" => O.fixed_contract_bindings(id, ctx.fetch(:priority), ctx.fetch(:drafts), source),
      "checkout_head" => ctx.fetch(:head), "hashes" => input_hashes,
      "input_state_sha256" => Digest::SHA256.hexdigest(JSON.generate(input)), "exit_code" => 0,
      "counts" => counts, "stdout_sha256" => "c" * 64,
      "stderr_sha256" => id == "rf36_real_rails_d11" ? "d" * 64 : S::EMPTY_SHA256,
      "status" => "passed", "failure_reason" => nil, "execution" => "local_observation_only",
      "authority" => S::AUTHORITY.dup
    }
  end

  def test_validates_every_fixed_observation_and_rejects_bad_scope_counts_and_authority
    ctx = context
    assert_equal 17, O::COMMANDS.size
    observations = O::COMMANDS.keys.to_h { |id| [id, observation_for(id, ctx)] }
    observations.each { |id, value| assert S.validate_observation!(value, id, ctx), id }

    bad = Marshal.load(Marshal.dump(observations.fetch("rf33_portfolio")))
    bad["criterion_ids"] = ["36.RF.36.C1"]
    assert_raises(ArgumentError) { S.validate_observation!(bad, "rf33_portfolio", ctx) }

    bad = Marshal.load(Marshal.dump(observations.fetch("rf33_portfolio")))
    bad["counts"]["skips"] = 1
    assert_raises(ArgumentError) { S.validate_observation!(bad, "rf33_portfolio", ctx) }

    bad = Marshal.load(Marshal.dump(observations.fetch("rf36_real_rails_d11")))
    bad["counts"]["lean_cases"] = 294.0
    assert_raises(ArgumentError) { S.validate_observation!(bad, "rf36_real_rails_d11", ctx) }

    bad = Marshal.load(Marshal.dump(observations.fetch("rf36_effects_cli")))
    bad["authority"]["promotion_allowed"] = true
    assert_raises(ArgumentError) { S.validate_observation!(bad, "rf36_effects_cli", ctx) }
  end

  def test_observation_directory_requires_exact_nonduplicated_command_set
    Dir.mktmpdir do |directory|
      ctx = context
      O::COMMANDS.each_key do |id|
        File.write(File.join(directory, "#{id}.json"), JSON.generate(observation_for(id, ctx)))
      end
      assert_equal O::COMMANDS.keys.sort, S.read_observation_set!(directory).keys.sort
      File.delete(File.join(directory, "ml50_summary.json"))
      error = assert_raises(ArgumentError) { S.read_observation_set!(directory) }
      assert_match(/missing=ml50_summary.json/, error.message)
    end
  end

  def test_rejects_duplicate_json_keys_duplicate_ids_and_malformed_roots
    Dir.mktmpdir do |directory|
      ctx = context
      O::COMMANDS.each_key do |id|
        File.write(File.join(directory, "#{id}.json"), JSON.generate(observation_for(id, ctx)))
      end
      path = File.join(directory, "rf33_portfolio.json")
      File.write(path, '{"command_id":"rf33_portfolio","command_id":"rf33_portfolio"}')
      assert_raises(ArgumentError) { S.read_observation_set!(directory) }

      File.write(path, JSON.generate(observation_for("rf36_effects_cli", ctx)))
      error = assert_raises(ArgumentError) { S.read_observation_set!(directory) }
      assert_match(/duplicate observation command ID|filename\/ID mismatch/, error.message)

      File.write(path, "[]")
      error = assert_raises(ArgumentError) { S.read_observation_set!(directory) }
      assert_match(/root must be an object/, error.message)
    end
  end

  def test_rejects_stale_hash_and_head_even_when_counts_pass
    ctx = context
    observation = observation_for("rf33_portfolio", ctx)
    stale = Marshal.load(Marshal.dump(observation))
    stale.fetch("hashes")["draft_sha256"] = "0" * 64
    assert_raises(ArgumentError) { S.validate_observation!(stale, "rf33_portfolio", ctx) }

    stale = Marshal.load(Marshal.dump(observation))
    stale["checkout_head"] = "f" * 40
    assert_raises(ArgumentError) { S.validate_observation!(stale, "rf33_portfolio", ctx) }
  end
end
