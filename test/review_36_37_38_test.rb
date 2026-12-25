# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "time"
require "tmpdir"
require_relative "../lib/rails_formal/verification_portfolio"
require_relative "../lib/rails_formal/stateful_harness"
require_relative "../lib/rails_formal/review_requirement_gate"

class Review363738Test < Minitest::Test
  P = RailsFormal::VerificationPortfolio
  H = RailsFormal::StatefulHarness
  ROOT = File.expand_path("..", __dir__)
  REVIEW = "test/fixtures/review"
  RUBY = RbConfig.ruby
  QUINT = (ENV["QUINT_BIN"].to_s.empty? ? P.quint_executable : ENV["QUINT_BIN"])
  LEAN = (ENV["LEAN_BIN"].to_s.empty? ? P.lean_executable : ENV["LEAN_BIN"])
  PBT_RUNNER = "#{REVIEW}/run_neutral_pbt.rb"
  ORACLE_SCRIPT = "#{REVIEW}/neutral_oracle.rb"
  SPEC_CAP = "#{REVIEW}/expectation_cap.json"
  SPEC_EFFECTS = "#{REVIEW}/expectation_effects.json"
  SPEC_CONVERTER = "#{REVIEW}/expectation_converter.json"
  TARGET = "#{REVIEW}/neutral_leave.rb"
  TARGET_TEST = "#{REVIEW}/neutral_leave_test.rb"
  QUINT_MODEL = "#{REVIEW}/neutral_leave.qnt"
  LEAN_PROOF = "#{REVIEW}/NeutralLeave.lean"
  HEAD = `git -C "#{ROOT}" rev-parse HEAD`.strip

  def sha(path)
    Digest::SHA256.file(File.expand_path(path, ROOT)).hexdigest
  end

  def rel(path)
    File.expand_path(path, ROOT).sub("#{ROOT}/", "").tr("\\", "/")
  end

  def binding(seed: 42)
    {
      "seed" => seed,
      "input_sha256" => Digest::SHA256.hexdigest("input:#{seed}"),
      "state_sha256" => Digest::SHA256.hexdigest("state:#{seed}"),
      "actions_sha256" => Digest::SHA256.hexdigest("actions:#{seed}")
    }
  end

  def spec_ref(path)
    { "path" => path, "sha256" => sha(path) }
  end

  def cap_oracles(target: TARGET, test: TARGET_TEST, pbt_target: TARGET, model: QUINT_MODEL, lean: LEAN_PROOF)
    {
      "normal_test" => {
        "kind" => "implementation", "adapter" => "minitest",
        "command" => [RUBY, rel(test)], "target" => target,
        "provenance" => { "files" => [target, test] }
      },
      "property_based" => {
        "kind" => "implementation", "adapter" => "pbt_json",
        "command" => [RUBY, PBT_RUNNER, rel(pbt_target)],
        "target" => pbt_target,
        "provenance" => { "files" => [pbt_target, "#{REVIEW}/neutral_leave_pbt_contract.json"] }
      },
      "quint_model" => {
        "kind" => "model", "adapter" => "quint",
        "command" => [QUINT, "verify", rel(model), "--backend=tlc", "--invariant=balance_safe", "--verbosity=3"],
        "target" => model,
        "provenance" => { "files" => [model] }
      },
      "lean_proof" => {
        "kind" => "proof", "adapter" => "lean",
        "command" => [LEAN, rel(lean)], "target" => lean,
        "provenance" => { "files" => [lean] }
      }
    }
  end

  def cap_plan(commit: HEAD, oracles: nil, spec: SPEC_CAP, target: TARGET, test: TARGET_TEST,
               pbt_target: TARGET, model: QUINT_MODEL, lean: LEAN_PROOF)
    {
      "commit" => commit,
      "binding" => binding,
      "properties" => [{
        "id" => "leave_cap",
        "spec" => spec_ref(spec),
        "oracles" => oracles || cap_oracles(target: target, test: test, pbt_target: pbt_target,
                                            model: model, lean: lean)
      }]
    }
  end

  def run_adapter(plan, timeout: 150)
    adapter = P::OracleAdapter.new(root: ROOT)
    report = adapter.run(plan, timeout_seconds: timeout)
    if report.fetch("status") != "agree" &&
       report.fetch("executions").any? { |item| item["oracle"] == "quint_model" && item["status"] == 1 }
      sleep 1
      report = adapter.run(plan, timeout_seconds: timeout)
    end
    report
  end

  def write(path, content)
    FileUtils.mkdir_p(File.dirname(path))
    File.write(path, content)
  end

  # ---------------------------------------------------------------
  # #36 R1/R2/R3/R5: real independent adapters and evidence
  # ---------------------------------------------------------------
  def test_36_r5_positive_real_four_methods_agree_with_evidence
    skip "Quint CLI is unavailable" if QUINT.nil? || QUINT.empty?
    report = run_adapter(cap_plan)
    assert_equal "agree", report.fetch("status"), report.fetch("evidence_problems").inspect
    property = report.fetch("properties").first
    assert_equal "agree", property.fetch("status")
    assert_equal %w[lean_proof normal_test property_based quint_model].sort,
                 property.fetch("oracles").keys.sort
    assert_equal 4, report.dig("counts", "executions")
    assert_equal 0, report.dig("counts", "incomplete")
    assert_equal 4, report.dig("counts", "agreeing_oracles")
    property.fetch("oracles").each do |name, oracle|
      assert_equal "agrees", oracle.fetch("outcome"), name
      execution = oracle.fetch("execution")
      assert_equal 0, execution.fetch("exit_status"), name
      assert_equal HEAD, execution.fetch("commit"), name
      assert_equal "local_process", execution.dig("environment", "runner"), name
      assert P.artifact_valid?(execution.fetch("artifact"), ROOT), name
      assert_match(/\A[0-9a-f]{64}\z/, execution.fetch("target_sha256").to_s, name)
    end
    assert_match(/\A[0-9a-f]{64}\z/, report.fetch("binding_sha256"))
    assert_equal binding, report.fetch("binding")

    # Self-reported status/value without a command never agrees.
    fake = cap_plan(oracles: {
      "a" => { "kind" => "implementation", "status" => "ok", "value" => true },
      "b" => { "kind" => "model", "status" => "ok", "value" => true }
    })
    fake_report = run_adapter(fake)
    assert_equal "incomplete", fake_report.fetch("status")
    refute_equal "agree", fake_report.fetch("status")
    assert fake_report.fetch("evidence_problems").any? { |problem| problem.include?("execution") }

    # Removing one command is an omitted execution, not a pass.
    omitted = cap_plan
    omitted.fetch("properties").first.fetch("oracles").delete("lean_proof")
    omitted.fetch("properties").first.fetch("oracles")["lean_copy"] =
      { "kind" => "proof", "adapter" => "lean", "target" => LEAN_PROOF,
        "provenance" => { "files" => [LEAN_PROOF] } }
    omitted_report = run_adapter(omitted)
    assert_equal "incomplete", omitted_report.fetch("status")
  end

  def test_36_r3_rejects_reused_command_results_and_circular_provenance
    reused = cap_plan
    oracles = reused.fetch("properties").first.fetch("oracles")
    oracles["normal_copy"] = oracles.fetch("normal_test").merge(
      "provenance" => { "files" => [TARGET_TEST] }
    )
    report = run_adapter(reused)
    assert_equal "error", report.fetch("status")
    assert(report.fetch("evidence_problems").any? { |problem| problem.include?("reuses one command") })

    circular = cap_plan
    circular_oracles = circular.fetch("properties").first.fetch("oracles")
    circular_oracles["normal_test"]["depends_on"] = ["property_based"]
    circular_oracles["property_based"]["depends_on"] = ["normal_test"]
    circular_report = run_adapter(circular)
    assert_equal "error", circular_report.fetch("status")
    assert(circular_report.fetch("evidence_problems").any? { |problem| problem.include?("cycle") })

    Dir.mktmpdir("review-spec-shared-", ROOT) do |directory|
      spec = File.join(directory, "expectation_cap.json")
      document = JSON.parse(File.read(File.join(ROOT, SPEC_CAP), encoding: "UTF-8"))
      document["provenance"]["derived_from"] = ["normal_test"]
      write(spec, JSON.pretty_generate(document))
      shared = cap_plan(spec: rel(spec))
      shared_report = run_adapter(shared)
      assert_equal "error", shared_report.fetch("status")
      assert(shared_report.fetch("evidence_problems").any? { |problem| problem.include?("derived from compared oracle") })
    end

    inline = {
      "commit" => HEAD, "binding" => binding,
      "properties" => [{
        "id" => "leave_cap", "expectation" => true,
        "oracles" => cap_oracles
      }]
    }
    assert_raises(P::InvalidOracleReport) { P::OracleAdapter.new(root: ROOT).run(inline) }
  end

  def test_36_r4_real_ruby_converter_quint_lean_and_expectation_breaks_are_detected
    skip "Quint CLI is unavailable" if QUINT.nil? || QUINT.empty?

    Dir.mktmpdir("review-ruby-break-", ROOT) do |directory|
      target = File.join(directory, "neutral_leave.rb")
      test = File.join(directory, "neutral_leave_test.rb")
      FileUtils.cp(File.join(ROOT, TARGET), target)
      FileUtils.cp(File.join(ROOT, TARGET_TEST), test)
      text = File.read(target, encoding: "UTF-8").sub("used + requested > total", "used + requested >= total")
      File.write(target, text)
      report = run_adapter(cap_plan(target: rel(target), test: rel(test), pbt_target: rel(target)))
      assert_equal "disagree", report.fetch("status"), report.fetch("evidence_problems").inspect
      detecting = report.fetch("properties").first.fetch("detecting_oracles")
      assert_includes detecting, "normal_test"
      assert_includes detecting, "property_based"
      refute_includes detecting, "lean_proof"
    end

    Dir.mktmpdir("review-converter-break-", ROOT) do |directory|
      target = File.join(directory, "neutral_leave.rb")
      FileUtils.cp(File.join(ROOT, TARGET), target)
      text = File.read(target, encoding: "UTF-8").sub(
        "{ actor: actor_id, request: request_id }",
        "{ actor: request_id, request: actor_id }"
      )
      File.write(target, text)
      oracles = {
        "converter_call" => {
          "kind" => "converter", "adapter" => "converter",
          "command" => [RUBY, ORACLE_SCRIPT, "converter", rel(target)],
          "target" => rel(target), "provenance" => { "files" => [rel(target)] }
        },
        "converter_roundtrip" => {
          "kind" => "converter", "adapter" => "converter",
          "command" => [RUBY, ORACLE_SCRIPT, "converter_roundtrip", rel(target)],
          "target" => rel(target), "provenance" => { "files" => [rel(target)] }
        }
      }
      plan = cap_plan(oracles: oracles, spec: SPEC_CONVERTER, target: rel(target))
      plan.fetch("properties").first["id"] = "leave_converter"
      report = run_adapter(plan)
      assert_equal "disagree", report.fetch("status"), report.fetch("evidence_problems").inspect
      assert_equal %w[converter_call converter_roundtrip],
                   report.fetch("properties").first.fetch("detecting_oracles").sort
    end

    Dir.mktmpdir("review-quint-break-", ROOT) do |directory|
      model = File.join(directory, "neutral_leave.qnt")
      FileUtils.cp(File.join(ROOT, QUINT_MODEL), model)
      text = File.read(model, encoding: "UTF-8").sub(
        "submitted and not(approved) and used + 1 <= 2",
        "submitted and used + 1 >= 1"
      )
      File.write(model, text)
      report = run_adapter(cap_plan(model: rel(model)))
      assert_equal "disagree", report.fetch("status"), report.fetch("evidence_problems").inspect
      assert_includes report.fetch("properties").first.fetch("detecting_oracles"), "quint_model"
    end

    Dir.mktmpdir("review-lean-break-", ROOT) do |directory|
      proof = File.join(directory, "NeutralLeave.lean")
      FileUtils.cp(File.join(ROOT, LEAN_PROOF), proof)
      text = File.read(proof, encoding: "UTF-8").sub(": used <= total := by", ": used < total := by")
      File.write(proof, text)
      report = run_adapter(cap_plan(lean: rel(proof)))
      assert_equal "proof_failure", report.fetch("status"), report.fetch("evidence_problems").inspect
      assert_equal "proof_failure", report.dig("properties", 0, "oracles", "lean_proof", "outcome")
      assert_includes report.fetch("properties").first.fetch("detecting_oracles"), "lean_proof"
    end

    Dir.mktmpdir("review-expectation-break-", ROOT) do |directory|
      spec = File.join(directory, "expectation_cap.json")
      document = JSON.parse(File.read(File.join(ROOT, SPEC_CAP), encoding: "UTF-8"))
      document["expectation"]["value"] = false
      write(spec, JSON.pretty_generate(document))
      plan = cap_plan(spec: rel(spec))
      error = assert_raises(P::InvalidOracleReport) do
        P::OracleAdapter.new(root: ROOT).run(plan)
      end
      assert_includes error.message, "approval subject digest"
    end

    wrong_commit = run_adapter(cap_plan(commit: "d" * 40))
    assert_equal "error", wrong_commit.fetch("status")
    assert(wrong_commit.fetch("evidence_problems").any? { |problem| problem.include?("checked-out commit") })
  end

  # ---------------------------------------------------------------
  # #37 R1/R2/R5: real exploration strategies
  # ---------------------------------------------------------------
  def test_37_r5_exhaustive_simulation_and_bounded_are_distinct
    skip "Quint CLI is unavailable" if QUINT.nil? || QUINT.empty?

    Dir.mktmpdir("review-exploration-", ROOT) do |directory|
      simulation = P.quint_simulation(
        model: { "path" => "test/fixtures/quint/exploration_small.qnt" },
        property: { "name" => "committed_implies_active" },
        root: ROOT, quint_executable: QUINT, artifacts_dir: directory,
        seed: "0x2", max_steps: 4, max_samples: 30, traces: 2
      )
      assert_equal "safe", simulation.fetch("result"), simulation.fetch("execution").inspect
      assert_operator simulation.dig("coverage", "states"), :>, 0
      assert_operator simulation.dig("coverage", "transitions"), :>=, 0
      assert_operator simulation.dig("coverage", "branches"), :>=, 0
      assert_equal 2, simulation.dig("coverage", "action_sequences")
      assert_equal "sample_limit", simulation.fetch("termination")
      simulation_report = P.exploration_report(simulation, root: ROOT, reexecute: true)
      assert_equal "bounded_safe", simulation_report.fetch("status"), simulation_report.fetch("problems").inspect
      assert_equal false, simulation_report.dig("claims", "proof_of_all_states")
      assert_equal true, simulation_report.dig("claims", "bounded_only")
      assert_equal "verified", P.verify_exploration_execution(simulation, root: ROOT).fetch("status")

      bounded = P.quint_bounded_exploration(
        model: { "path" => "test/fixtures/quint/exploration_small.qnt" },
        property: { "name" => "committed_implies_active" },
        depth: 4, root: ROOT, quint_executable: QUINT, artifacts_dir: directory
      )
      assert_equal "safe", bounded.fetch("result"), bounded.fetch("execution").inspect
      assert_equal "depth_bound", bounded.fetch("termination")
      assert_operator bounded.dig("coverage", "states"), :>, 0
      bounded_report = P.exploration_report(bounded, root: ROOT, reexecute: false)
      assert_equal "unverified_safe", bounded_report.fetch("status"),
                   "a bounded result without independent verification evidence is not a proof"
      assert_equal false, bounded_report.dig("claims", "proof_of_all_states")

      exhaustive = P.quint_exploration(
        model: { "path" => "test/fixtures/quint/exploration_small.qnt" },
        property: { "name" => "committed_implies_active" },
        root: ROOT, quint_executable: QUINT, artifacts_dir: directory
      )
      exhaustive_report = P.exploration_report(exhaustive, root: ROOT, reexecute: true)
      assert_equal "exhaustively_safe", exhaustive_report.fetch("status"), exhaustive_report.fetch("problems").inspect
      assert_equal true, exhaustive_report.dig("claims", "proof_of_all_states")
      assert_equal "exhausted", exhaustive_report.fetch("termination")
      assert_operator exhaustive_report.dig("coverage", "transitions"), :>=, 0
      assert_operator exhaustive_report.dig("coverage", "branches"), :>=, 0
      assert_operator exhaustive_report.dig("coverage", "action_sequences"), :>=, 0

      violation = P.quint_exploration(
        model: { "path" => "test/fixtures/quint/exploration_small_violation.qnt" },
        property: { "name" => "committed_implies_active" },
        root: ROOT, quint_executable: QUINT, artifacts_dir: directory
      )
      assert_equal "violation", violation.fetch("result")
      assert_raises(P::InvalidExplorationReport) do
        P.exploration_report(violation, root: ROOT, reexecute: false)
      end
    end
  end

  def test_37_r5_fake_coverage_timeout_wrong_model_and_zero_exploration_are_not_proofs
    skip "Quint CLI is unavailable" if QUINT.nil? || QUINT.empty?

    Dir.mktmpdir("review-exploration-negative-", ROOT) do |directory|
      simulation = P.quint_simulation(
        model: { "path" => "test/fixtures/quint/exploration_small.qnt" },
        property: { "name" => "committed_implies_active" },
        root: ROOT, quint_executable: QUINT, artifacts_dir: directory,
        seed: "0x3", max_steps: 4, max_samples: 20, traces: 2
      )
      zero = Marshal.load(Marshal.dump(simulation))
      zero["coverage"]["states"] = 0
      assert_raises(P::InvalidExplorationReport) { P.exploration_report(zero, root: ROOT, reexecute: false) }

      fake = Marshal.load(Marshal.dump(simulation))
      fake["coverage"]["source"] = "caller"
      assert_raises(P::InvalidExplorationReport) { P.exploration_report(fake, root: ROOT, reexecute: false) }

      timeout = Marshal.load(Marshal.dump(simulation))
      timeout["execution"]["timed_out"] = true
      timed_out = P.exploration_report(timeout, root: ROOT, reexecute: false)
      assert_equal "unverified_safe", timed_out.fetch("status")
      assert_equal false, timed_out.dig("claims", "proof_of_all_states")

      wrong_model = P.exploration_report(simulation.merge("model_sha256" => "a" * 64), root: ROOT, reexecute: false)
      assert_equal "unverified_safe", wrong_model.fetch("status")
      assert(wrong_model.fetch("problems").any? { |problem| problem.include?("model digest") })

      wrong_property = P.exploration_report(simulation.merge("property_sha256" => "b" * 64), root: ROOT, reexecute: false)
      assert_equal "unverified_safe", wrong_property.fetch("status")

      self_declared = P.exploration_report(
        { "method" => "bounded", "result" => "safe", "bounds" => { "depth" => 2 },
          "coverage" => { "states" => 5, "transitions" => 4, "branches" => 2,
                          "action_sequences" => 3, "source" => "tool" },
          "execution_status" => "completed" },
        root: ROOT, reexecute: false
      )
      assert_equal "unverified_safe", self_declared.fetch("status")
      assert(self_declared.fetch("problems").any? { |problem| problem.include?("quint_run or quint_apalache_bounded") })
    end
  end

  def test_37_r3_minimization_preserves_signature_on_model_and_app_oracle
    replay = lambda do |actions:, values:|
      total = values.fetch("total", 10)
      used = values.fetch("used", 0)
      actions.each do |action|
        used += action.fetch("days", 0) if action["type"] == "approve" && action["bug"]
      end
      violated = used > total
      { "status" => violated ? "violation" : "safe", "violation_signature" => violated ? "used>total" : "ok",
        "used" => used, "total" => total }
    end
    oracle = lambda do |actions:, values:|
      total = values.fetch("total", 10)
      used = values.fetch("used", 0)
      actions.each do |action|
        used += action.fetch("days", 0) if action["type"] == "approve" && action["bug"]
      end
      violated = used > total
      { "status" => violated ? "violation" : "safe", "violation_signature" => violated ? "used>total" : "ok" }
    end
    minimized = P.minimize_counterexample(
      actions: [{ "type" => "reject" }, { "type" => "approve", "days" => 18, "bug" => true }, { "type" => "reject" }],
      values: { "total" => 10, "used" => 0 },
      replay: replay, oracle_replay: oracle, seed: 3,
      domain: { "total" => { "min" => 1, "max" => 10 }, "used" => { "min" => 0, "max" => 10 } },
      initial_state: { "used" => 0, "total" => 10 },
      property_sha256: "a" * 64, preconditions: ["used >= 0"]
    )
    assert_equal "minimized", minimized.fetch("status")
    assert_equal true, minimized.dig("minimization", "oracle_reverified")
    assert_equal "reproduced", minimized.dig("replay", "status")
    assert_equal "used>total", minimized.dig("replay", "violation_signature")
    assert_match(/\A[0-9a-f]{64}\z/, minimized.fetch("initial_state_sha256"))
    assert_equal "a" * 64, minimized.fetch("property_sha256")

    broken_oracle = lambda do |actions:, values:|
      _ = actions, values
      { "status" => "violation", "violation_signature" => "different_property" }
    end
    assert_raises(P::InvalidExplorationReport) do
      P.minimize_counterexample(actions: [{ "type" => "approve", "days" => 9, "bug" => true }],
                                values: { "total" => 10, "used" => 0 },
                                replay: replay, oracle_replay: broken_oracle, domain: {})
    end

    assert_raises(P::InvalidExplorationReport) do
      P.minimize_counterexample(actions: [{ "type" => "approve", "days" => 9, "bug" => true }],
                                values: { "total" => 10, "used" => 9 },
                                replay: replay, domain: { "used" => { "min" => 0, "max" => 5 } })
    end
  end

  def test_37_r4_registration_binds_target_input_command_and_promotes_replayable_asset
    Dir.mktmpdir("review-registry-", ROOT) do |directory|
      target = File.join(directory, "target.rb")
      input = File.join(directory, "input.json")
      artifact = File.join(directory, "artifact.json")
      File.write(target, "puts :ok\n")
      File.write(input, "{\"seed\":1}\n")
      File.write(artifact, "{\"measured\":true}\n")
      registry = P::ExplorationOracleRegistry.new(root: directory)
      registration = registry.register(
        {
          "name" => "neutral-counterexample", "kind" => "violation",
          "property_sha256" => "a" * 64, "model_sha256" => "b" * 64,
          "target" => { "path" => "target.rb", "sha256" => Digest::SHA256.file(target).hexdigest },
          "input_spec" => { "path" => "input.json", "sha256" => Digest::SHA256.file(input).hexdigest },
          "environment" => { "runner" => "local_process" }, "seed" => 3,
          "independent_expectation" => { "value" => false }, "measured" => { "states" => 1 },
          "artifact" => { "path" => "artifact.json", "sha256" => Digest::SHA256.file(artifact).hexdigest },
          "replay" => { "command" => [RUBY, "-e", "exit 1"], "expected_status" => "failed" }
        },
        require_binding: true
      )
      assert_equal "registered", registration.fetch("status")
      assert_equal true, registration.fetch("binding_complete")
      assert_match(/\A[0-9a-f]{64}\z/, registration.fetch("binding_sha256"))
      reproduction = registry.reproduce(registration)
      assert_equal "reproduced", reproduction.fetch("status")
      assert_equal 1, reproduction.fetch("exit_status")
      assert P.artifact_valid?(reproduction.fetch("artifact"), directory)
      assert_equal "local_process", reproduction.dig("environment", "runner")

      promotion = registry.promote(registration, fixture_path: "regression/counterexample.json")
      assert_equal "promoted", promotion.fetch("status"), promotion.inspect
      assert_equal "verified", promotion.dig("verification", "status")

      File.write(target, "puts :changed\n")
      changed = registry.verify_asset("regression/counterexample.json")
      assert_equal "failed", changed.fetch("status")
      assert(changed.fetch("problems").any? { |problem| problem.include?("target changed") })

      assert_raises(P::ExplorationOracleRegistry::RegistrationError) do
        registry.register(
          { "name" => "unbound", "kind" => "violation", "property_sha256" => "a" * 64,
            "model_sha256" => "b" * 64,
            "replay" => { "command" => [RUBY, "-e", "exit 1"], "expected_status" => "failed" } },
          require_binding: true
        )
      end
    end
  end

  def test_37_r1_r2_lean_inductive_obligations_are_required_and_reverified
    skip "Lean is unavailable" unless File.file?(LEAN)
    skip "Quint CLI is unavailable" if QUINT.nil? || QUINT.empty?

    Dir.mktmpdir("review-inductive-", ROOT) do |directory|
      proof = P.lean_inductive_proof(
        model: { "path" => QUINT_MODEL },
        property: { "name" => "balance_safe" },
        obligations: {
          "init" => { "path" => "#{REVIEW}/inductive/init.lean", "theorem" => "init" },
          "inductive_closure" => { "path" => "#{REVIEW}/inductive/closure.lean", "theorem" => "inductive_closure" },
          "safety_implication" => { "path" => "#{REVIEW}/inductive/implication.lean", "theorem" => "safety_implication" }
        },
        root: ROOT, artifacts_dir: directory, lean_bin: LEAN
      )
      initial = P.quint_initial_state_check(
        model: { "path" => QUINT_MODEL }, root: ROOT,
        quint_executable: QUINT, artifacts_dir: directory
      )
      proof["initial_state_check"] = initial
      document = {
        "method" => "inductive", "result" => "safe", "execution_status" => "completed",
        "model" => proof.fetch("model"), "property" => proof.fetch("property"),
        "model_sha256" => proof.dig("model", "sha256"), "property_sha256" => proof.dig("property", "sha256"),
        "tool" => "lean", "tool_version" => proof.fetch("tool_version"),
        "artifact" => proof.dig("certificate", "artifact"), "proof" => proof,
        "commit" => HEAD, "scope" => "quint_model",
        "unmodeled" => ["Rails/ActiveRecord refinement"]
      }
      report = P.exploration_report(document, root: ROOT, reexecute: true)
      assert_equal "inductively_safe", report.fetch("status"), report.fetch("problems").inspect
      assert_equal true, report.dig("claims", "proof_of_all_states")

      broken = Marshal.load(Marshal.dump(proof))
      broken.fetch("obligations").pop
      rejected = P.exploration_report(document.merge("proof" => broken), root: ROOT, reexecute: true)
      assert_equal "unverified_safe", rejected.fetch("status")
      assert(rejected.fetch("problems").any? { |problem| problem.include?("three obligations") })

      wrong_model = P.exploration_report(document.merge("model_sha256" => "a" * 64), root: ROOT, reexecute: true)
      assert_equal "unverified_safe", wrong_model.fetch("status")

      unsat = Marshal.load(Marshal.dump(proof))
      unsat["initial_state_check"]["initial_states"] = 0
      unsat_report = P.exploration_report(document.merge("proof" => unsat), root: ROOT, reexecute: true)
      assert_equal "unverified_safe", unsat_report.fetch("status")
      assert(unsat_report.fetch("problems").any? { |problem| problem.include?("no initial states") })
    end
  end

  # ---------------------------------------------------------------
  # #38 R1/R2/R3/R4/R5: mutation generation and detection
  # ---------------------------------------------------------------
  def test_38_r1_generator_emits_five_categories_and_rejects_ambiguous_duplicate_not_applied
    report = P::MutationGenerator.new(ROOT).generate(
      "seed" => 7, "cohort" => "known_defect",
      "targets" => P::REQUIRED_MUTATION_KINDS.map do |kind|
        { "file" => TARGET, "kind" => kind }
      end
    )
    assert_equal "complete", report.fetch("status"), report.inspect
    assert_equal P::REQUIRED_MUTATION_KINDS.sort, report.fetch("mutants").map { |mutant| mutant.fetch("kind") }.uniq.sort
    assert_operator report.fetch("mutants").length, :>=, 5
    report.fetch("mutants").each do |mutant|
      assert_equal 7, mutant.fetch("seed")
      assert_equal "known_defect", mutant.fetch("cohort")
      assert_match(/\A[0-9a-f]{64}\z/, mutant.fetch("target_sha256"))
      assert_match(/\A[0-9a-f]{64}\z/, mutant.fetch("mutant_sha256"))
      refute_nil mutant.fetch("operator")
      refute_nil mutant.dig("semantic_change", "description")
    end

    Dir.mktmpdir("review-generator-", ROOT) do |directory|
      duplicate = File.join(directory, "duplicate.rb")
      File.write(duplicate, "a = 1\na = 1\n")
      missing = File.join(directory, "missing.rb")
      File.write(missing, "a = 1\n")
      ambiguous = P::MutationGenerator.new(ROOT).generate(
        "targets" => [
          { "file" => rel(duplicate), "kind" => "boundary" },
          { "file" => rel(missing), "kind" => "authorization" }
        ]
      )
      assert_equal "incomplete", ambiguous.fetch("status")
      assert(ambiguous.fetch("rejected").any? { |item| item["reason"] == "not_applied" })
      assert(ambiguous.fetch("counts").fetch("not_applied").positive?)

      dup = P::MutationGenerator.new(ROOT).generate(
        "targets" => [
          { "file" => TARGET, "kind" => "authorization" },
          { "file" => TARGET, "kind" => "authorization" }
        ]
      )
      assert(dup.fetch("rejected").any? { |item| item["reason"] == "duplicate" })
    end
  end

  def test_38_r5_multi_edit_boundary_mutant_is_killed_by_all_four_methods
    skip "Quint CLI is unavailable" if QUINT.nil? || QUINT.empty?
    skip "Lean is unavailable" unless File.file?(LEAN)

    Dir.mktmpdir("review-multiedit-", ROOT) do |directory|
      ruby = File.join(directory, "neutral_leave.rb")
      test = File.join(directory, "neutral_leave_test.rb")
      model = File.join(directory, "neutral_leave.qnt")
      proof = File.join(directory, "NeutralLeave.lean")
      FileUtils.cp(File.join(ROOT, TARGET), ruby)
      FileUtils.cp(File.join(ROOT, TARGET_TEST), test)
      FileUtils.cp(File.join(ROOT, QUINT_MODEL), model)
      FileUtils.cp(File.join(ROOT, LEAN_PROOF), proof)
      mutant = {
        "id" => "boundary-off-by-one", "kind" => "boundary", "cohort" => "holdout",
        "edits" => [
          { "file" => rel(ruby), "from" => "used + requested > total", "to" => "used + requested >= total" },
          { "file" => rel(model), "from" => "submitted and not(approved) and used + 1 <= 2",
            "to" => "submitted and used + 1 >= 1" },
          { "file" => rel(proof), "from" => ": used <= total := by", "to" => ": used < total := by" }
        ]
      }
      methods = {
        "normal" => { "command" => [RUBY, rel(test)], "adapter" => "minitest" },
        "pbt" => { "command" => [RUBY, PBT_RUNNER, rel(ruby)], "adapter" => "pbt_json" },
        "quint" => { "command" => [QUINT, "verify", rel(model), "--backend=tlc", "--invariant=balance_safe", "--verbosity=3"],
                     "adapter" => "quint" },
        "lean" => { "command" => [LEAN, rel(proof)], "adapter" => "lean" }
      }
      report = P::MutationRunner.new(ROOT).run(mutant, methods: methods, timeout_seconds: 90)
      assert_equal "all_killed", report.fetch("status"), report.inspect
      assert_equal true, report.fetch("applied")
      methods.each_key do |method|
        assert_equal "killed", report.dig("methods", method, "classification"), "#{method}: #{report.dig('methods', method)}"
      end
      assert_equal "assertion_failure", report.dig("methods", "normal", "structured", "failure_kind")
      assert_equal "property_failure", report.dig("methods", "pbt", "structured", "failure_kind")
      assert_equal "property_failure", report.dig("methods", "quint", "structured", "failure_kind")
      assert_equal "proof_failure", report.dig("methods", "lean", "structured", "failure_kind")
      assert_equal 3, report.fetch("target").fetch("files").length
      refute_equal report.dig("target", "original_sha256"), report.dig("target", "mutant_sha256") if report.dig("target", "original_sha256")
      assert_equal File.read(File.join(ROOT, TARGET)), File.read(ruby), "the mutated file must be restored"
      assert_equal File.read(File.join(ROOT, QUINT_MODEL)), File.read(model)
      assert_equal File.read(File.join(ROOT, LEAN_PROOF)), File.read(proof)
    end
  end

  def test_38_r5_cohort_reports_known_and_holdout_denominators_and_incremental_detection
    skip "Quint CLI is unavailable" if QUINT.nil? || QUINT.empty?
    skip "Lean is unavailable" unless File.file?(LEAN)

    Dir.mktmpdir("review-cohort-", ROOT) do |directory|
      ruby = File.join(directory, "neutral_leave.rb")
      test = File.join(directory, "neutral_leave_test.rb")
      model = File.join(directory, "neutral_leave.qnt")
      proof = File.join(directory, "NeutralLeave.lean")
      FileUtils.cp(File.join(ROOT, TARGET), ruby)
      FileUtils.cp(File.join(ROOT, TARGET_TEST), test)
      FileUtils.cp(File.join(ROOT, QUINT_MODEL), model)
      FileUtils.cp(File.join(ROOT, LEAN_PROOF), proof)
      methods = {
        "normal" => { "command" => [RUBY, rel(test)], "adapter" => "minitest" },
        "pbt" => { "command" => [RUBY, PBT_RUNNER, rel(ruby)], "adapter" => "pbt_json" },
        "quint" => { "command" => [QUINT, "verify", rel(model), "--backend=tlc", "--invariant=balance_safe", "--verbosity=3"],
                     "adapter" => "quint" },
        "lean" => { "command" => [LEAN, rel(proof)], "adapter" => "lean" }
      }
      mutants = [
        { "id" => "known-auth", "kind" => "authorization", "cohort" => "known_defect",
          "file" => rel(ruby), "from" => "actor_id == owner_id", "to" => "actor_id != owner_id",
          "applicable_methods" => ["normal"] },
        { "id" => "known-state", "kind" => "state", "cohort" => "known_defect",
          "file" => rel(ruby), "from" => "state.merge(\"approved\" => true)", "to" => "state.merge(\"approved\" => false)",
          "applicable_methods" => ["normal"] },
        { "id" => "known-transaction", "kind" => "transaction", "cohort" => "known_defect",
          "file" => rel(ruby), "from" => "\"transaction_commit\"", "to" => "\"transaction_rollback\"",
          "applicable_methods" => ["normal"] },
        { "id" => "known-converter", "kind" => "converter", "cohort" => "known_defect",
          "file" => rel(ruby), "from" => "{ actor: actor_id, request: request_id }",
          "to" => "{ actor: request_id, request: actor_id }", "applicable_methods" => ["normal"] },
        { "id" => "holdout-boundary", "kind" => "boundary", "cohort" => "holdout",
          "edits" => [
            { "file" => rel(ruby), "from" => "used + requested > total", "to" => "used + requested >= total" },
            { "file" => rel(model), "from" => "submitted and not(approved) and used + 1 <= 2",
            "to" => "submitted and used + 1 >= 1" },
            { "file" => rel(proof), "from" => ": used <= total := by", "to" => ": used < total := by" }
          ],
          "applicable_methods" => %w[normal pbt quint lean] },
        { "id" => "holdout-quint", "kind" => "state", "cohort" => "holdout",
          "file" => rel(model), "from" => "submitted and not(approved) and used + 1 <= 2",
          "to" => "submitted", "applicable_methods" => ["quint"] },
        { "id" => "holdout-lean", "kind" => "state", "cohort" => "holdout",
          "file" => rel(proof), "from" => ": used <= total := by", "to" => ": used < total := by",
          "applicable_methods" => ["lean"] }
      ]
      catalog = P::MutationCatalog.expand(
        "mutants" => mutants,
        "required_kinds" => P::REQUIRED_MUTATION_KINDS,
        "allowed_missing_kinds" => P::REQUIRED_MUTATION_KINDS - mutants.map { |mutant| mutant["kind"] }.uniq
      )
      cohort = P::MutationCohort.new(ROOT, timeout_seconds: 90).run(
        mutants: catalog.fetch("mutants"), methods: methods
      )
      assert_equal "complete", cohort.fetch("status"), cohort.fetch("mutants").inspect
      assert_equal "killed", cohort.dig("detection_matrix", "normal", "known-auth")
      assert_equal "not_applicable", cohort.dig("detection_matrix", "quint", "known-auth")
      assert_equal "killed", cohort.dig("detection_matrix", "quint", "holdout-quint")
      assert_equal "killed", cohort.dig("detection_matrix", "lean", "holdout-lean")
      assert_equal 4, cohort.dig("metrics", "cohorts", "known_defect", "declared")
      assert_equal 4, cohort.dig("metrics", "cohorts", "known_defect", "scored")
      assert_equal 4, cohort.dig("metrics", "cohorts", "known_defect", "detected")
      assert_equal 3, cohort.dig("metrics", "cohorts", "holdout", "scored")
      assert_equal 3, cohort.dig("metrics", "cohorts", "holdout", "detected")
      assert_equal 5, cohort.dig("metrics", "methods", "normal", "detected")
      assert_equal 2, cohort.dig("metrics", "methods", "quint", "detected")
      assert_equal 2, cohort.dig("metrics", "methods", "lean", "detected")
      assert_operator cohort.dig("metrics", "methods", "quint", "not_applicable"), :>, 0
    end
  end

  def test_38_r3_r4_self_declared_equivalence_duplicate_holdout_and_forged_kills_are_rejected
    Dir.mktmpdir("review-mutation-negative-", ROOT) do |directory|
      File.write(File.join(directory, "target.rb"), "x = 1\n")
      File.write(File.join(directory, "test.rb"), <<~RUBY)
        require "minitest/autorun"
        class T < Minitest::Test
          def test_x
            assert true
          end
        end
      RUBY
      mutant = { "id" => "m", "kind" => "computation", "cohort" => "holdout",
                 "file" => "target.rb", "from" => "1", "to" => "2" }
      catalog = P::MutationCatalog.expand("mutants" => [mutant.merge("equivalent" => true)],
                                         "required_kinds" => ["computation"])
      assert_equal "complete_with_unproven_equivalence", catalog.fetch("status")
      assert_equal ["m"], catalog.dig("equivalence", "unproven")

      cohort = P::MutationCohort.new(directory, timeout_seconds: 10).run(
        mutants: catalog.fetch("mutants"),
        methods: { "normal" => { "command" => [RUBY, "test.rb"], "adapter" => "minitest" } }
      )
      assert_equal "gaps", cohort.fetch("status")
      assert_equal "equivalent_unproven", cohort.dig("mutants", 0, "classification")
      assert_equal 1, cohort.dig("metrics", "cohorts", "holdout", "scored")
      assert_equal 1, cohort.dig("metrics", "cohorts", "holdout", "equivalent_unproven")

      forged = P::MutationRunner.new(directory).run(
        mutant, methods: { "forged" => { "command" => [RUBY, "-e",
          "puts '1 runs, 1 assertions, 1 failures, 0 errors, 0 skips'; exit 0"], "adapter" => "minitest" } },
        timeout_seconds: 10
      )
      assert_equal "invalid_baseline", forged.fetch("status")
      assert_equal "invalid", forged.dig("baseline", "forged", "classification")

      unknown = P::MutationRunner.new(directory).run(
        mutant, methods: { "unknown" => { "command" => [RUBY, "-e", "exit 77"], "adapter" => "generic" } },
        timeout_seconds: 10
      )
      assert_equal "invalid_baseline", unknown.fetch("status")
      assert_equal "failed", unknown.dig("baseline", "unknown", "classification")

      environment = P::MutationRunner.new(directory).run(
        mutant, methods: { "missing" => { "command" => ["definitely-not-a-real-binary"], "adapter" => "generic" } },
        timeout_seconds: 10
      )
      assert_equal "environment_error", P::MutationCohort.new(directory).run(
        mutants: [mutant], methods: { "missing" => { "command" => ["definitely-not-a-real-binary"], "adapter" => "generic" } }
      ).dig("mutants", 0, "classification")
      assert_equal "invalid_baseline", environment.fetch("status")

      assert_raises(P::MutationError) do
        P::MutationRunner.new(directory).run(
          mutant.merge("from" => "not present"), methods: { "normal" => [RUBY, "test.rb"] }, timeout_seconds: 10
        )
      end
    end

    duplicate = { "id" => "dup", "kind" => "boundary", "file" => "x.rb", "from" => "a", "to" => "b" }
    assert_raises(P::MutationCatalog::CatalogError) do
      P::MutationCatalog.expand("mutants" => [
        duplicate,
        duplicate.merge("id" => "dup2", "cohort" => "known_defect")
      ], "required_kinds" => ["boundary"])
    end
  end

  # ---------------------------------------------------------------
  # S1: requirement sync/close eligibility via #84
  # ---------------------------------------------------------------
  def test_s1_current_issue_bodies_require_all_original_r_g_s_conditions
    issues = %w[36 37 38].map do |number|
      JSON.parse(File.read(File.join(ROOT, "test/fixtures/review/issue_#{number}.json"), encoding: "UTF-8"))
    end
    audit = RailsFormal::ReviewRequirementGate.audit(issues: issues)
    assert_equal "requirements_complete", audit.fetch("status")
    audit.fetch("issues").each do |report|
      assert_equal 14, report.fetch("criterion_count")
      %w[R1 R2 R3 R4 R5 G1 G2 G3 G4 S1].each do |suffix|
        assert_includes report.fetch("criterion_ids"), "#{report.fetch('number')}.#{suffix}"
      end
      assert_equal 4, report.dig("source_counts", "original")
      assert_equal 5, report.dig("source_counts", "reopen")
      assert_equal 4, report.dig("source_counts", "gate")
      assert_equal 1, report.dig("source_counts", "sync_gate")
    end

    stale_catalog = {
      "issues" => issues.map do |issue|
        parsed = RailsFormal::ReviewRequirementGate.parse_issue(issue)
        original = parsed.fetch("criteria").first(4)
        {
          "number" => issue.fetch("number"),
          "requirements" => {
            "body_sha256" => parsed.fetch("body_sha256"),
            "criteria" => original
          }
        }
      end
    }
    stale = RailsFormal::ReviewRequirementGate.audit(issues: issues, catalog: stale_catalog)
    assert_equal "incomplete", stale.fetch("status")
    stale.fetch("issues").each do |report|
      assert(report.fetch("blockers").any? { |blocker| blocker.include?("missing from the catalog") })
      assert_includes report.fetch("blockers").join(" "), report.fetch("criterion_ids").find { |id| id.include?(".R1") }
    end
  end

  def test_s1_close_eligibility_uses_the_assurance_sync_mechanism
    snapshot = JSON.parse(File.read(File.join(ROOT, "rails_formal/assurance/github_issue_state.json"), encoding: "UTF-8"))
    catalog = JSON.parse(File.read(File.join(ROOT, "rails_formal/assurance/issues.json"), encoding: "UTF-8"))
    resolution = JSON.parse(File.read(File.join(ROOT, "rails_formal/assurance/resolution.json"), encoding: "UTF-8"))
    contracts = JSON.parse(File.read(File.join(ROOT, "rails_formal/assurance/criterion_contracts.json"), encoding: "UTF-8"))
    audit = JSON.parse(File.read(File.join(ROOT, "rails_formal/assurance/audit_findings.json"), encoding: "UTF-8"))
    records = [7, 23].map { |number| snapshot.fetch("issues").find { |record| record.fetch("number") == number } }
    report = RailsFormal::ReviewRequirementGate.audit(
      issues: records, catalog: catalog, resolution: resolution, contracts: contracts,
      audit: audit, snapshot: snapshot,
      now: Time.iso8601(snapshot.fetch("captured_at")) + 3600, max_age_hours: 168
    )
    assert_equal "close_blocked", report.fetch("status")
    eligibility = report.fetch("close_eligibility")
    assert_equal false, eligibility.find { |item| item["number"] == 36 }["eligible"]
    assert(eligibility.find { |item| item["number"] == 36 }["blockers"].any? do |blocker|
      blocker.include?("36.G1") || blocker.include?("incomplete criteria")
    end)
    assert_equal false, eligibility.find { |item| item["number"] == 7 }["eligible"]
  end
end
