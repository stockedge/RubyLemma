# frozen_string_literal: true

require "digest"
require "fileutils"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/domain_synthesis"
require_relative "../lib/rails_formal/verification_portfolio"

# #31 Real Veil UPDR run. The test only claims `proved` when Veil prints a
# kernel-checked theorem on the standard axioms, a separate real Veil run
# checks init/closure/implication, and the reduced model has its own proof.
# CTI and reachable violations come from separate real Veil invocations and
# keep different classifications.
class UpdrVeilTest < Minitest::Test
  D = RailsFormal::DomainSynthesis
  P = RailsFormal::VerificationPortfolio
  ROOT = File.expand_path("..", __dir__)
  FULL = File.join(ROOT, "rails_example/quint/updr_strengthening.qnt")
  REDUCED = File.join(ROOT, "test/fixtures/quint/updr_strengthening_reduced.qnt")
  REFINED_REDUCED = File.join(ROOT, "test/fixtures/quint/updr_strengthening_reduced_refined.qnt")
  REACHABLE = File.join(ROOT, "test/fixtures/quint/updr_reachable_violation.qnt")
  QUINT_CLI = ENV["QUINT_CLI_WSL"].to_s
  WSL_PATH = ENV["VEIL_WSL_PATH"].to_s
  WSL_HOME = ENV["VEIL_WSL_HOME"].to_s

  def runner_path(path)
    absolute = File.expand_path(path)
    return absolute unless Gem.win_platform?
    "/mnt/#{absolute[0].downcase}/#{absolute[3..].tr('\\', '/')}"
  end

  def veil_environment
    unless Gem.win_platform?
      binary = ENV["QUINT_BIN"].to_s
      return binary.empty? ? nil : [binary]
    end
    return nil if QUINT_CLI.empty? || WSL_PATH.empty? || WSL_HOME.empty?

    ["wsl", "-e", "env", "HOME=#{WSL_HOME}", "PATH=#{WSL_PATH}", "node", QUINT_CLI]
  end

  def run_veil(path, *arguments)
    environment = veil_environment
    return [127, "set QUINT_CLI_WSL, VEIL_WSL_PATH and VEIL_WSL_HOME"] unless environment

    command = [*environment, "verify", runner_path(path), "--backend=veil", "--verbosity=3", *arguments]
    stdout, stderr, status = Open3.capture3(*command)
    [status.exitstatus, stdout + stderr]
  rescue Errno::ENOENT
    [127, "Veil runner is not available"]
  end

  def veil_ready?
    environment = veil_environment
    return false unless environment

    _stdout, _stderr, status = Open3.capture3(*environment, "veil", "status")
    status.success?
  rescue Errno::ENOENT
    false
  end

  def require_veil
    return if !ENV["QUINT_BIN"].to_s.empty? && veil_ready?

    message = "UPDR needs QUINT_BIN and a working Veil installation"
    flunk message if ENV["REQUIRE_VEIL"] == "1"
    skip message
  end

  def vei_runner(path, artifact_dir)
    D::UpdrSynthesis::VeilCliRunner.new(
      command: veil_environment, local_model_path: path, root: ROOT,
      artifact_dir: artifact_dir, path_mapper: ->(candidate) { runner_path(candidate) }, timeout_seconds: 300
    )
  end

  def sha(path) = Digest::SHA256.file(path).hexdigest

  def property(id, expression, name: id)
    { "id" => id, "name" => name, "kind" => "safety", "expression" => expression,
      "approval" => { "status" => "accepted", "reviewer" => "reviewer", "reason" => "approved safety property" } }
  end

  def full_model
    { "path" => "rails_example/quint/updr_strengthening.qnt", "sha256" => sha(FULL),
      "state_variables" => %w[active committed aborted], "actions" => %w[start commit cleanup abort],
      "properties" => %w[mutually_exclusive] }
  end

  def refined_reduced_model
    { "path" => "test/fixtures/quint/updr_strengthening_reduced_refined.qnt", "sha256" => sha(REFINED_REDUCED),
      "state_variables" => %w[committed aborted], "actions" => %w[commit cleanup abort],
      "properties" => %w[mutually_exclusive] }
  end

  def refined_reduced_mapping
    { "state_variables" => [%w[committed committed], %w[aborted aborted]],
      "erased" => %w[active],
      "erased_justification" => ["active only gates start/cleanup; the target property observes committed/aborted"],
      "actions" => [%w[commit commit], %w[cleanup cleanup], %w[abort abort]],
      "erased_actions" => %w[start],
      "erased_actions_justification" => ["start changes only the erased active variable and is a stutter on the abstract state"],
      "properties" => %w[mutually_exclusive] }
  end

  def legacy_reduced_model
    { "path" => "test/fixtures/quint/updr_strengthening_reduced.qnt", "sha256" => sha(REDUCED),
      "state_variables" => %w[active committed aborted], "actions" => %w[start commit abort],
      "properties" => %w[mutually_exclusive] }
  end

  def legacy_reduced_mapping
    { "state_variables" => [%w[active active], %w[committed committed], %w[aborted aborted]],
      "actions" => [%w[start start], %w[commit commit], %w[abort abort]],
      "erased" => [], "erased_justification" => [],
      "erased_actions" => %w[cleanup],
      "erased_actions_justification" => ["cleanup only resets after a commit and cannot make committed and aborted true together"],
      "properties" => %w[mutually_exclusive] }
  end

  def canonical(path)
    relative = path.start_with?("#{ROOT}/") ? path.sub("#{ROOT}/", "") : path
    D::UpdrSynthesis::CanonicalTransitionSystem.from_quint(File.read(path), path: relative)
  end

  def test_approval_must_have_a_named_reviewer_and_a_reason
    target = property("mutually_exclusive", "not(committed and aborted)")
    legacy = target.except("approval").merge("approved" => true)
    rejected = [legacy, legacy.merge("reviewer" => "reviewer"),
                legacy.merge("reviewer" => false, "reason" => "checked")]
    report = D::UpdrSynthesis.synthesize(properties: rejected, model: full_model,
                                         runner: ->(**) { flunk "unapproved synthesis" })
    assert_equal 3, report.dig("summary", "rejected")
    assert_empty report.fetch("results")
  end

  def test_runner_checks_source_digest_and_named_expression_before_execution
    Dir.mktmpdir do |dir|
      runner = D::UpdrSynthesis::VeilCliRunner.new(command: ["unused"], local_model_path: FULL, artifact_dir: dir)
      target = property("mutually_exclusive", "not(committed and aborted)")
      assert_equal File.binread(FULL), runner.verified_source(full_model, target).b
      assert_raises(ArgumentError) { runner.call(model: full_model.merge("sha256" => "0" * 64), property: target) }
      assert_raises(ArgumentError) { runner.call(model: full_model, property: target.merge("expression" => "true")) }
      assert_raises(ArgumentError) { runner.call(model: full_model, property: target.merge("name" => "other"), candidate: "true") }
      assert_empty Dir.children(dir)
    end
  end

  def test_conflicting_or_reordered_obligation_transcripts_are_not_proof
    text = File.read(File.join(ROOT, "test/fixtures/updr/veil_updr_obligations.txt"))
    lines = text.lines
    [lines.values_at(1, 0, 2, 3).join, lines.first + text, text + "timeout\n",
     text + "[ok] No violation found\n", "error: previous failure\n" + text].each do |log|
      parsed = D::UpdrSynthesis.parse_obligation_output(0, log)
      assert_equal "obligation_failed", parsed.fetch("classification")
      refute parsed.fetch("obligations").all? { |item| item.fetch("status") == "passed" }
    end
  end

  def test_real_veil_updr_proves_obligations_and_reduced_model_preservation
    require_veil
    scratch = File.join(ROOT, ".lake")
    FileUtils.mkdir_p(scratch)
    artifact_dir = Dir.mktmpdir("veil-updr-", scratch)
    begin
      property = property("mutually_exclusive", "not(committed and aborted)")
      report = D::UpdrSynthesis.synthesize(
        properties: [property], model: full_model,
        runner: vei_runner(FULL, artifact_dir), obligation_runner: vei_runner(FULL, artifact_dir),
        reduced_model: refined_reduced_model, reduced_runner: vei_runner(REFINED_REDUCED, artifact_dir),
        mapping: refined_reduced_mapping,
        full_ir: canonical(FULL), reduced_ir: canonical(REFINED_REDUCED)
      )
      result = report.fetch("results").first
      assert_equal "invariant_found", result.fetch("classification"), result.inspect
      assert_equal "proved", result.fetch("status"), result.inspect
      assert_equal "valid", result.dig("certificate", "status")
      assert_equal true, result.dig("certificate", "kernel_checked")
      assert_equal true, result.dig("certificate", "standard_axioms_only")
      assert_equal %w[propext Classical.choice Quot.sound], result.dig("certificate", "axioms")
      assert_equal true, result.dig("certificate", "bound_model")
      assert_equal true, result.dig("certificate", "bound_property")
      assert_equal true, result.dig("certificate", "binding_checked")
      assert_equal true, result.dig("certificate", "execution_bound")
      assert_equal "updr_strengthening.ic3_safe", result.dig("certificate", "theorem")
      assert_match(/\A[0-9a-f]{64}\z/, result.dig("proof", "certificate", "output_sha256"))
      assert_equal "passed", result.dig("obligations", "status")
      assert_equal %w[init inductive_closure safety_implication],
                   result.dig("obligations", "results").map { _1.fetch("name") }
      result.dig("obligations", "results").each do |obligation|
        assert_equal "passed", obligation.fetch("status")
        assert_equal "veil_inductive_check", obligation.fetch("basis")
        assert_match(/\A[0-9a-f]{64}\z/, obligation.fetch("output_sha256"))
        assert obligation.fetch("command").is_a?(Array), obligation.inspect
        assert P.artifact_valid?(obligation.fetch("artifact"), ROOT), obligation.inspect
      end
      preservation = result.fetch("preservation")
      assert_equal "preserved", preservation.fetch("status"), preservation.inspect
      assert_equal true, preservation.fetch("proof_checked")
      assert_equal false, preservation.fetch("structural_only")
      assert_equal "rails_formal_model_preservation_check", preservation.dig("semantic_check", "kind")
      assert_equal ["initial_correspondence", "simulation", "property_implication"],
                   preservation.dig("semantic_check", "obligations").keys
      assert preservation.dig("semantic_check", "obligations").values.all? { _1.fetch("status") == "passed" }
      assert_equal true, preservation.dig("proof_scope", "complete")
      assert_equal "exhaustive_finite_state", preservation.dig("proof_scope", "method")
      assert_match(/\A[0-9a-f]{64}\z/, preservation.dig("proof_binding", "mapping_sha256"))
      assert_match(/\A[0-9a-f]{64}\z/, preservation.dig("proof_binding", "reduced_property_sha256"))
      assert_equal result.dig("certificate", "bound_property_sha256"), preservation.fetch("full_property_sha256")
      assert_equal preservation.dig("proof_binding", "reduced_property_sha256"),
                   preservation.dig("semantic_check", "properties", "reduced", "sha256")
      assert_equal full_model.fetch("sha256"), preservation.dig("model_binding", "full", "sha256")
      assert_equal refined_reduced_model.fetch("sha256"), preservation.dig("model_binding", "reduced", "sha256")
      assert_equal "updr_strengthening_reduced_refined.ic3_safe",
                   preservation.dig("reduced_certificate", "theorem")
      assert_equal preservation.dig("reduced_certificate", "theorem"),
                   preservation.dig("proof_binding", "theorem")
      assert_equal "valid", preservation.dig("reduced_certificate", "status")
      assert_equal "valid", preservation.dig("proof_binding", "certificate_status")
      assert(preservation.dig("proof_binding", "assumptions").any? { _1.include?("simulated") })

      proof = result.fetch("proof")
      initial_check = P.quint_initial_state_check(
        model: { "path" => "rails_example/quint/updr_strengthening.qnt" },
        root: ROOT, quint_executable: ENV["QUINT_BIN"], artifacts_dir: artifact_dir
      )
      assert_operator initial_check.fetch("initial_states"), :>, 0, initial_check.inspect
      proof["initial_state_check"] = initial_check
      document = {
        "method" => "inductive", "result" => "safe", "execution_status" => "completed",
        "model" => proof.fetch("model"),
        "property" => { "name" => "mutually_exclusive", "expression" => "not(committed and aborted)",
                        "sha256" => proof.dig("property", "sha256"), "path" => proof.dig("model", "path") },
        "model_sha256" => proof.dig("model", "sha256"), "property_sha256" => proof.dig("property", "sha256"),
        "tool" => "veil", "tool_version" => proof.fetch("tool_version"),
        "artifact" => proof.dig("certificate", "artifact"), "proof" => proof,
        "scope" => "quint_model", "unmodeled" => ["Rails/ActiveRecord refinement"]
      }
      exploration = P.exploration_report(document, root: ROOT, reexecute: true)
      assert_equal "inductively_safe", exploration.fetch("status"), exploration.fetch("problems").inspect
      assert_equal true, exploration.dig("claims", "proof_of_all_states")
      assert_equal ["Rails/ActiveRecord refinement"], exploration.fetch("unmodeled")

      broken = Marshal.load(Marshal.dump(proof))
      broken.fetch("obligations").pop
      broken_document = document.merge("proof" => broken)
      rejected = P.exploration_report(broken_document, root: ROOT, reexecute: true)
      assert_equal "unverified_safe", rejected.fetch("status")
      assert_equal false, rejected.dig("claims", "proof_of_all_states")
      assert(rejected.fetch("problems").any? { |problem| problem.include?("three obligations") })

      wrong_model = P.exploration_report(document.merge("model_sha256" => "a" * 64), root: ROOT, reexecute: true)
      assert_equal "unverified_safe", wrong_model.fetch("status")
      wrong_property = P.exploration_report(document.merge("property_sha256" => "c" * 64), root: ROOT, reexecute: true)
      assert_equal "unverified_safe", wrong_property.fetch("status")
      unsat = Marshal.load(Marshal.dump(proof))
      unsat["initial_state_check"]["initial_states"] = 0
      unsat_report = P.exploration_report(document.merge("proof" => unsat), root: ROOT, reexecute: true)
      assert_equal "unverified_safe", unsat_report.fetch("status")
      assert(unsat_report.fetch("problems").any? { |problem| problem.include?("no initial states") })
    ensure
      FileUtils.remove_entry(artifact_dir)
    end
  end

  # #31 R3/R5 regression: the previously accepted structural mapping erased
  # `cleanup` while keeping `active`/`committed` in alpha. A full cleanup step
  # changes the abstract state, but the reduced model has no matching step.
  # The old checker called this preserved; the semantic checker must not.
  def test_legacy_erased_cleanup_mapping_is_not_preserved
    property = property("mutually_exclusive", "not(committed and aborted)")
    report = D::UpdrSynthesis::PreservationChecker.check(
      full: canonical(FULL), reduced: canonical(REDUCED),
      abstraction: legacy_reduced_mapping, property:
    )
    assert_equal "not_preserved", report.fetch("status"), report.inspect
    assert_equal "simulation_failure", report.fetch("failure_kind")
    assert_equal "failed", report.dig("obligations", "simulation", "status")
    assert(report.dig("obligations", "simulation", "failures").any? { |failure| failure.include?("cleanup") })
    refute_equal "preserved", report.fetch("status")
  end

  def test_real_veil_cti_and_reachable_violation_are_not_proved
    require_veil
    cti_status, cti_output = run_veil(FULL, "--inductive-invariant=mutually_exclusive")
    cti = D::UpdrSynthesis.parse_veil_output(cti_status, cti_output, model: full_model,
                                             property: property("mutually_exclusive", "not(committed and aborted)"))
    assert_equal "cti", cti.fetch("classification"), cti_output
    assert_nil cti["certificate"]
    cti_report = D::UpdrSynthesis.synthesize(properties: [property("mutually_exclusive", "not(committed and aborted)")],
                                             model: full_model, runner: ->(**) { cti })
    assert_equal "cti", cti_report.fetch("results").first.fetch("status")
    refute_equal "proved", cti_report.fetch("results").first.fetch("status")

    reachable_status, reachable_output = run_veil(REACHABLE, "--invariant=never_committed")
    reachable_model = { "path" => "test/fixtures/quint/updr_reachable_violation.qnt", "sha256" => sha(REACHABLE),
                        "state_variables" => %w[active committed aborted], "actions" => %w[start commit abort],
                        "properties" => %w[never_committed] }
    reachable = D::UpdrSynthesis.parse_veil_output(reachable_status, reachable_output, model: reachable_model,
                                                   property: property("never_committed", "not(committed)"))
    assert_equal "reachable_violation", reachable.fetch("classification"), reachable_output
    assert_nil reachable["certificate"]
    reachable_report = D::UpdrSynthesis.synthesize(properties: [property("never_committed", "not(committed)")],
                                                   model: reachable_model, runner: ->(**) { reachable })
    assert_equal "reachable_violation", reachable_report.fetch("results").first.fetch("status")
  end

  def test_captured_veil_output_parses_to_a_certificate_and_obligations
    output = File.read(File.join(ROOT, "test/fixtures/updr/veil_updr_success.txt"))
    parsed = D::UpdrSynthesis.parse_veil_output(0, output, model: full_model,
                                                property: property("mutually_exclusive", "not(committed and aborted)"),
                                                tool_version: "0.35.0")
    assert_equal "invariant_found", parsed.fetch("classification")
    assert_equal "updr_strengthening.ic3_safe", parsed.dig("certificate", "theorem")
    assert_equal %w[propext Classical.choice Quot.sound], parsed.dig("certificate", "axioms")
    assert_equal Digest::SHA256.hexdigest("not(committed and aborted)"), parsed.dig("certificate", "property_sha256")
    assert_match(/active/, parsed.fetch("inductive_invariant"))
    assert_equal 23, parsed.dig("resource_usage", "veil_solver_calls")
    assert_nil parsed["obligations"], "a synthesis certificate alone must not manufacture obligations"

    obligations = D::UpdrSynthesis.parse_obligation_output(
      0, File.read(File.join(ROOT, "test/fixtures/updr/veil_updr_obligations.txt"))
    )
    assert_equal "obligations_passed", obligations.fetch("classification")
    assert_equal %w[init inductive_closure safety_implication],
                 obligations.fetch("obligations").map { _1.fetch("name") }
    assert obligations.fetch("obligations").all? { _1.fetch("status") == "passed" }

    failed = D::UpdrSynthesis.parse_obligation_output(
      1, File.read(File.join(ROOT, "test/fixtures/updr/veil_updr_obligations_failure.txt"))
    )
    assert_equal "obligation_failed", failed.fetch("classification")
    assert_equal "failed", failed.fetch("obligations").find { _1.fetch("name") == "safety_implication" }.fetch("status")
    assert_equal "passed", failed.fetch("obligations").find { _1.fetch("name") == "init" }.fetch("status")
  end

  def test_captured_veil_cti_and_reachable_outputs_are_classified_separately
    cti = D::UpdrSynthesis.parse_veil_output(1, File.read(File.join(ROOT, "test/fixtures/updr/veil_updr_cti.txt")),
                                             model: full_model, property: property("mutually_exclusive", "not(committed and aborted)"))
    assert_equal "cti", cti.fetch("classification")
    assert_nil cti["certificate"]
    assert_match(/fails after/, cti.fetch("output"))

    reachable = D::UpdrSynthesis.parse_veil_output(1, File.read(File.join(ROOT, "test/fixtures/updr/veil_updr_reachable.txt")),
                                                   model: full_model, property: property("never_committed", "not(committed)"))
    assert_equal "reachable_violation", reachable.fetch("classification")
    assert_nil reachable["certificate"]
  end

  def test_unknown_and_unsupported_output_are_kept_separate
    model = full_model
    unknown = D::UpdrSynthesis.parse_veil_output(124, "timeout", model: model, property: property("p", "p"))
    assert_equal "unknown", unknown.fetch("classification")
    assert_nil unknown["certificate"]

    unsupported = D::UpdrSynthesis.parse_veil_output(1, "unsupported action form", model: model, property: property("p", "p"))
    assert_equal "unsupported", unsupported.fetch("classification")
    assert_nil unsupported["certificate"]
  end
end
