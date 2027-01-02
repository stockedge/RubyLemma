# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "time"
require "tmpdir"
require "shellwords"
require_relative "../lib/rails_formal/assurance"
require_relative "../lib/rails_formal/proof_carrying"
require_relative "../tools/assurance_attest"

# Regression tests for issue #53: S5/proved may not be earned by a proof JSON's
# self-declared proposition, strength, extraction, or kernel flag. The positive
# case is a real, neutral Lean business function whose theorem is elaborated by
# the pinned kernel; every negative case mutates one independently bound input.
class ProofIntegrityTest < Minitest::Test
  P = RailsFormal::ProofCarrying
  ROOT = File.expand_path("..", __dir__)
  FIXTURE = "test/fixtures/proof_integrity"
  COMMIT = "a" * 40

  def with_fixture
    Dir.mktmpdir("proof-integrity") do |root|
      %w[lean-toolchain lake-manifest.json].each do |path|
        FileUtils.mkdir_p(File.dirname(File.join(root, path)))
        FileUtils.cp(File.join(ROOT, path), File.join(root, path))
      end
      FileUtils.mkdir_p(File.join(root, "tools/quint"))
      %w[tools/quint/package.json tools/quint/package-lock.json].each do |path|
        FileUtils.cp(File.join(ROOT, path), File.join(root, path))
      end
      FileUtils.mkdir_p(File.join(root, "Examples"))
      FileUtils.cp(File.join(ROOT, "Examples/NeutralBusiness.lean"), File.join(root, "Examples/NeutralBusiness.lean"))
      FileUtils.mkdir_p(File.join(root, FIXTURE))
      Dir.glob(File.join(ROOT, FIXTURE, "*")).each do |path|
        FileUtils.cp(path, File.join(root, FIXTURE, File.basename(path)))
      end
      run_path = File.join(root, FIXTURE, "run.json")
      FileUtils.cp(run_path, File.join(root, FIXTURE, "saved_untrusted_run.json"))
      runtime_path = "#{FIXTURE}/neutral_business_runtime.lean"
      File.write(File.join(root, runtime_path), <<~LEAN)
        import Examples.NeutralBusiness
        open Examples.NeutralBusiness

        #eval [implTotal (Order.mk 2 3 1), implTotal (Order.mk 2 3 6), implTotal (Order.mk 2 3 7)]
        def main : IO Unit := pure ()
      LEAN
      test_path = "#{FIXTURE}/neutral_business_test.rb"
      File.write(File.join(root, test_path), <<~RUBY)
        require "minitest/autorun"
        require "open3"
        class NeutralBusinessSourceTest < Minitest::Test
          def test_lean_runtime_evaluates_independent_expected_cases
            lean_root = ENV.fetch("PROOF_INTEGRITY_LEAN_ROOT")
            path = File.expand_path("#{runtime_path}", Dir.pwd)
            stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--run", path, chdir: lean_root)
            assert status.success?, "Lean runtime failed:\\n\#{stdout}\\n\#{stderr}"
            assert_match(/\\[5, 0, 0\\]/, stdout)
          end
        end
      RUBY
      property = JSON.parse(File.read(File.join(root, FIXTURE, "proof_carrying.json"), encoding: "utf-8")).fetch("properties").first
      binding = P.compute_binding(property, root: root)
      key = OpenSSL::PKey.generate_key("ED25519")
      argv = [RbConfig.ruby, test_path]
      stdout, stderr, status = Open3.capture3({ "PROOF_INTEGRITY_LEAN_ROOT" => ROOT }, *argv, chdir: root)
      record = {
        "schema_version" => 1, "kind" => "rails_formal_run_evidence",
        "command" => Shellwords.join(argv), "argv" => argv,
        "result" => status.success? ? "passed" : "failed", "exit_code" => status.exitstatus,
        "commit" => COMMIT, "dirty_worktree" => false, "inputs_unchanged" => true,
        "input" => test_path, "input_sha256" => P.digest_file(File.join(root, test_path)),
        "binding_sha256" => binding.fetch("implementation_sha256"),
        "equivalence_claim_sha256" => binding.fetch("equivalence_claim_sha256"),
        "expected_proposition_sha256" => binding.fetch("expected_proposition_sha256"),
        "dependencies" => binding.fetch("implementation_files").merge(
          runtime_path => P.digest_file(File.join(root, runtime_path))
        ), "environment_artifacts" => nil,
        "stdout_tail" => stdout, "stderr_tail" => stderr
      }
      record["structured_result"] = RailsFormal::Assurance.structured_result(record)
      File.write(run_path, JSON.pretty_generate(record) + "\n")
      digest = P.digest_file(run_path)
      test_run_path = "#{FIXTURE}/run.json"
      key_path = File.join(root, FIXTURE, "fixture-private-key.pem")
      File.write(key_path, key.private_to_pem)
      attestation = AssuranceAttestCLI.attestation_for(
        root, run_path, "proof-integrity-test-runner", key_path
      )
      attestation_path = File.join(root, FIXTURE, "run.attestation.json")
      File.write(attestation_path, JSON.pretty_generate(attestation) + "\n")
      policy = { "schema_version" => 1, "kind" => "rails_formal_trusted_runners",
                 "runners" => [{ "id" => "proof-integrity-test-runner", "public_key" => key.public_to_pem,
                                 "allowed_evidence_kinds" => ["run"] }] }
      run_ref = property.fetch("implementation").fetch("run")
      run_ref["sha256"] = digest
      run_ref["attestation"] = { "path" => "#{FIXTURE}/run.attestation.json",
                                 "sha256" => P.digest_file(attestation_path) }
      doc_path = File.join(root, FIXTURE, "proof_carrying.json")
      doc = JSON.parse(File.read(doc_path, encoding: "utf-8"))
      doc.fetch("properties").first.fetch("implementation")["run"] = run_ref
      File.write(doc_path, JSON.pretty_generate(doc) + "\n")

      @fixture_root = root
      original_trust_loader = P.method(:project_trusted_runner_policy)
      P.define_singleton_method(:project_trusted_runner_policy) { policy }
      begin
        yield root
      ensure
        P.define_singleton_method(:project_trusted_runner_policy, original_trust_loader)
        @fixture_root = nil
      end
    end
  end

  def document
    source_root = @fixture_root || ROOT
    JSON.parse(File.read(File.join(source_root, FIXTURE, "proof_carrying.json"), encoding: "utf-8"))
  end

  def write_json(root, path, value)
    File.write(File.join(root, path), JSON.pretty_generate(value) + "\n")
    P.digest_file(File.join(root, path))
  end

  def read_json(root, path)
    JSON.parse(File.read(File.join(root, path), encoding: "utf-8"))
  end

  def build(root, doc = document, live: true)
    P.build(doc, root: root, live: live, lean_root: ROOT)
  end

  def test_positive_nontrivial_neutral_business_equivalence_reaches_s5_with_live_kernel
    with_fixture do |root|
      report = build(root)
      assert_equal "proved", report.fetch("status")
      assert_equal "S5", report.fetch("weakest_level")
      property = report.fetch("properties").first
      assert_equal "proved", property.fetch("status")
      assert_equal "proved", property.dig("model_safety", "status")
      assert_equal "full_equivalence", property.dig("proof", "strength")
      assert_equal true, property.dig("proof", "kernel_checked")
      assert_equal true, property.dig("proof", "live_kernel_replay")
      assert_equal true, property.dig("proof", "s5_eligible")
      assert_empty property.fetch("unverified_segments")
      assert_equal "Examples.NeutralBusiness.specTotal_eq_implTotal", property.dig("proof", "theorem")
      assert_match(/specTotal/, property.dig("proof", "kernel", "theorem_type"))
      refute_match(/\ATrue\z/, property.dig("proof", "kernel", "theorem_type"))

      expected = property.dig("proof", "equivalence_claim", "expected_proposition")
      refute_match(/\ATrue\z/, expected)
      assert_equal P.digest_file(File.join(ROOT, FIXTURE, "kernel_log.json")),
                   property.dig("proof", "kernel", "log", "sha256")
      assert_equal property.dig("proof", "equivalence_claim", "expected_proposition_sha256"),
                   property.dig("proof", "proposition_sha256")
      assert_equal %w[propext], property.dig("proof", "axioms")
      assert_equal true, property.dig("approval", "valid")
      assert_equal COMMIT, property.dig("approval", "commit")

      log = read_json(root, "#{FIXTURE}/kernel_log.json")
      assert_equal true, log.fetch("definitional_equality")
      assert_equal "lean4-kernel", log.fetch("runner")
      assert_equal COMMIT, log.fetch("target_commit")
      refute_match(/\ATrue\z/, log.fetch("theorem_type"))
    end
  end

  def test_saved_kernel_log_without_live_replay_is_only_s4
    with_fixture do |root|
      report = build(root, live: false)
      assert_equal "conditional", report.fetch("status")
      assert_equal "S4", report.fetch("weakest_level")
      property = report.fetch("properties").first
      assert_equal true, property.dig("proof", "kernel_checked")
      assert_equal false, property.dig("proof", "live_kernel_replay")
      assert_equal false, property.dig("proof", "s5_eligible")
      assert_includes property.fetch("unverified_segments").join(" "), "live kernel replay"
    end
  end

  def test_checked_in_self_declared_run_is_not_execution_evidence
    with_fixture do |root|
      doc = document
      saved = "#{FIXTURE}/saved_untrusted_run.json"
      doc.fetch("properties").first.fetch("implementation")["run"] = {
        "path" => saved, "sha256" => P.digest_file(File.join(root, saved))
      }
      error = assert_raises(P::InvalidSpec) { build(root, doc, live: false) }
      assert_match(/exact clean execution result/, error.message)
    end
  end

  def test_demo_true_with_synthetic_extraction_and_run_cannot_reach_s5
    Dir.mktmpdir("demo-true") do |root|
      FileUtils.mkdir_p(File.join(root, "tools/quint"))
      %w[lean-toolchain lake-manifest.json].each do |path|
        FileUtils.cp(File.join(ROOT, path), File.join(root, path))
      end
      %w[tools/quint/package.json tools/quint/package-lock.json].each do |path|
        FileUtils.cp(File.join(ROOT, path), File.join(root, path))
      end
      File.write(File.join(root, "Demo.lean"), "namespace Demo\ntheorem demo : True := trivial\nend Demo\n")
      File.write(File.join(root, "contract.json"), "{\"property\":\"demo\"}\n")
      File.write(File.join(root, "evidence.json"), "{\"observed\":true}\n")
      File.write(File.join(root, "theorem_evidence.json"), JSON.pretty_generate({
        "schema_version" => 1, "kind" => "rails_formal_theorem_evidence",
        "toolchain" => { "lean" => "4.36.0" },
        "theorems" => [{ "name" => "Demo.demo", "type" => "True", "axioms" => ["propext"],
                         "module" => "Demo", "user_written" => true }]
      }))
      File.write(File.join(root, "run.json"), JSON.pretty_generate({
        "command" => "ruby impl.rb", "result" => "passed", "exit_code" => 0,
        "commit" => COMMIT, "input_sha256" => "0" * 64
      }))
      property = {
        "id" => "demo_property",
        "descriptive_spec" => "a demo observation",
        "normative_spec" => "a demo business rule",
        "assumptions" => [],
        "evidence" => [{ "kind" => "test", "path" => "evidence.json",
                         "sha256" => P.digest_file(File.join(root, "evidence.json")), "commit" => COMMIT }],
        "contract" => "contract.json",
        "implementation" => { "status" => "passed", "files" => ["Demo.lean"],
                              "run" => { "path" => "run.json", "sha256" => nil } },
        "proof" => {
          "kind" => "generated", "generator" => "synthetic", "strength" => "full_equivalence",
          "theorem" => "Demo.demo", "source" => "Demo.lean",
          "source_sha256" => P.digest_file(File.join(root, "Demo.lean")),
          "proposition" => "True", "axioms" => ["propext"],
          "extraction" => { "path" => "theorem_evidence.json",
                            "sha256" => P.digest_file(File.join(root, "theorem_evidence.json")) },
          "commit" => COMMIT
        },
        "approval" => { "status" => "approved", "reviewer" => "test", "reason" => "test",
                        "expires_at" => (Time.now.utc + 3600).iso8601 },
        "binding" => { "commit" => COMMIT }
      }
      binding = P.compute_binding(property, root: root)
      property["implementation"]["run"]["sha256"] = begin
        path = File.join(root, "run.json")
        record = JSON.parse(File.read(path))
        record["input_sha256"] = binding.fetch("implementation_sha256")
        File.write(path, JSON.pretty_generate(record))
        P.digest_file(path)
      end
      %w[spec_sha256 implementation_sha256 contract_sha256 toolchain_sha256].each do |field|
        property["proof"][field] = binding.fetch(field)
        property["approval"][field] = binding.fetch(field)
      end
      property["approval"]["commit"] = COMMIT

      error = assert_raises(P::InvalidSpec) do
        build(root, { "workflow" => "demo", "properties" => [property] })
      end
      assert_match(/requires an approved equivalence claim/, error.message)
    end
  end

  def test_another_property_theorem_is_rejected
    with_fixture do |root|
      doc = document
      doc["properties"][0]["proof"]["theorem"] = "Examples.Authorization.leave_member_cannot_approve"
      error = assert_raises(P::InvalidSpec) { build(root, doc) }
      assert_match(/do not match the approved equivalence claim/, error.message)
    end
  end

  def test_proof_json_proposition_and_strength_are_not_sources_of_truth
    with_fixture do |root|
      doc = document
      doc["properties"][0]["proof"]["proposition"] = "True"
      error = assert_raises(P::InvalidSpec) { build(root, doc) }
      assert_match(/does not match the independently constructed expected proposition/, error.message)

      doc = document
      doc["properties"][0]["proof"]["strength"] = "refinement"
      error = assert_raises(P::InvalidSpec) { build(root, doc) }
      assert_match(/equivalence claim is only valid/, error.message)
    end
  end

  def test_type_and_extraction_tampering_is_rejected
    with_fixture do |root|
      extraction_path = "#{FIXTURE}/theorem_evidence.json"
      extraction = read_json(root, extraction_path)
      extraction["theorems"][0]["type"] = "True"
      new_extraction_digest = write_json(root, extraction_path, extraction)

      doc = document
      doc["properties"][0]["proof"]["extraction"]["sha256"] = new_extraction_digest
      error = assert_raises(P::InvalidSpec) { build(root, doc) }
      assert_match(/kernel log theorem type disagrees/, error.message)
    end
  end

  def test_simultaneous_extraction_and_kernel_log_type_tampering_is_caught_by_live_replay
    with_fixture do |root|
      extraction_path = "#{FIXTURE}/theorem_evidence.json"
      extraction = read_json(root, extraction_path)
      extraction["theorems"][0]["type"] = "True"
      new_extraction_digest = write_json(root, extraction_path, extraction)

      log_path = "#{FIXTURE}/kernel_log.json"
      log = read_json(root, log_path)
      log["theorem_type"] = "True"
      log["theorem_type_sha256"] = Digest::SHA256.hexdigest(P.normalize_proposition("True"))
      new_log_digest = write_json(root, log_path, log)

      doc = document
      proof = doc["properties"][0]["proof"]
      proof["extraction"]["sha256"] = new_extraction_digest
      proof["kernel"]["log"]["sha256"] = new_log_digest
      proof["kernel"]["theorem_type_sha256"] = log["theorem_type_sha256"]
      error = assert_raises(P::InvalidSpec) { build(root, doc) }
      assert_match(/live kernel replay disagrees about theorem_type/, error.message)
    end
  end

  def test_sorry_ax_and_disallowed_axioms_are_rejected
    with_fixture do |root|
      extraction_path = "#{FIXTURE}/theorem_evidence.json"
      extraction = read_json(root, extraction_path)
      extraction["theorems"][0]["axioms"] = ["propext", "sorryAx"]
      new_extraction_digest = write_json(root, extraction_path, extraction)

      doc = document
      proof = doc["properties"][0]["proof"]
      proof["extraction"]["sha256"] = new_extraction_digest
      proof["axioms"] = ["propext", "sorryAx"]
      error = assert_raises(P::InvalidSpec) { build(root, doc) }
      assert_match(/disallowed axioms/, error.message)
    end
  end

  def test_stale_approval_after_a_spec_change_is_rejected
    with_fixture do |root|
      doc = document
      doc["properties"][0]["normative_spec"] = "a weakened rule that must not keep the old approval"
      error = assert_raises(P::InvalidSpec) { build(root, doc) }
      assert_match(/not bound to the current spec_sha256/, error.message)
    end
  end

  def test_expired_approval_is_rejected
    with_fixture do |root|
      doc = document
      doc["properties"][0]["approval"]["expires_at"] = (Time.now.utc - 60).iso8601
      error = assert_raises(P::InvalidSpec) { build(root, doc) }
      assert_match(/stale/, error.message)
    end
  end

  def test_observed_assumption_cannot_promote_itself
    with_fixture do |root|
      doc = document
      doc["properties"][0]["assumptions"] = [{ "kind" => "observed", "text" => "seen once", "unconditional" => true }]
      error = assert_raises(P::InvalidSpec) { build(root, doc) }
      assert_match(/cannot promote itself/, error.message)
    end
  end

  def test_proof_reuse_after_spec_or_implementation_change_is_rejected
    with_fixture do |root|
      source_path = File.join(root, "Examples/NeutralBusiness.lean")
      text = File.read(source_path, encoding: "utf-8")
      File.write(source_path, text.sub("if o.discount ≤ gross o then gross o - o.discount else 0",
                                        "if o.discount ≤ gross o then gross o + o.discount else 0"))
      error = assert_raises(P::InvalidSpec) { build(root) }
      assert_match(/spec source digest is stale|implementation source digest is stale/, error.message)
    end

    with_fixture do |root|
      source_path = File.join(root, "Examples/NeutralBusiness.lean")
      text = File.read(source_path, encoding: "utf-8")
      File.write(source_path, text.sub("gross o - o.discount", "gross o + o.discount"))
      error = assert_raises(P::InvalidSpec) { build(root) }
      assert_match(/spec source digest is stale|implementation source digest is stale/, error.message)
    end
  end

  def test_live_kernel_rejects_a_mutated_spec_or_implementation
    with_fixture do |root|
      claim = read_json(root, "#{FIXTURE}/equivalence_claim.json")
      expected = P.equivalence_expected_proposition(claim)
      toolchain = P.toolchain_digest(root)

      source_path = File.join(root, "Examples/NeutralBusiness.lean")
      original = File.read(source_path, encoding: "utf-8")
      File.write(source_path, original.sub("if o.discount ≤ gross o then gross o - o.discount else 0",
                                          "if o.discount ≤ gross o then gross o + o.discount else 0"))
      mutated_digest = P.digest_file(source_path)
      claim["spec"]["sha256"] = mutated_digest
      claim["implementation"]["sha256"] = mutated_digest
      claim["theorem"]["sha256"] = mutated_digest
      error = assert_raises(P::InvalidSpec) do
        P.run_equivalence_kernel_check(
          claim: claim, claim_sha256: "b" * 64, expected: expected,
          theorem: claim.dig("theorem", "name"), root: root, lean_root: ROOT,
          commit: COMMIT, toolchain_sha256: toolchain
        )
      end
      assert_match(/live Lean kernel check failed/, error.message)

      File.write(source_path, original.sub("gross o - o.discount", "gross o + o.discount"))
      mutated_digest = P.digest_file(source_path)
      claim["spec"]["sha256"] = mutated_digest
      claim["implementation"]["sha256"] = mutated_digest
      claim["theorem"]["sha256"] = mutated_digest
      error = assert_raises(P::InvalidSpec) do
        P.run_equivalence_kernel_check(
          claim: claim, claim_sha256: "b" * 64, expected: expected,
          theorem: claim.dig("theorem", "name"), root: root, lean_root: ROOT,
          commit: COMMIT, toolchain_sha256: toolchain
        )
      end
      assert_match(/live Lean kernel check failed/, error.message)
    end
  end

  def test_stale_kernel_log_digest_is_rejected
    with_fixture do |root|
      log_path = "#{FIXTURE}/kernel_log.json"
      log = read_json(root, log_path)
      log["definitional_equality"] = false
      write_json(root, log_path, log)

      error = assert_raises(P::InvalidSpec) { build(root) }
      assert_match(/kernel log digest is stale/, error.message)
    end
  end

  def test_equivalence_kernel_cli_writes_a_real_kernel_log
    Dir.mktmpdir("equivalence-cli") do |directory|
      output = File.join(directory, "kernel_log.json")
      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby, File.join(ROOT, "tools/check_equivalence_claim.rb"),
        "--claim", File.join(ROOT, FIXTURE, "equivalence_claim.json"),
        "--root", ROOT, "--lean-root", ROOT, "--commit", COMMIT, "--output", output,
        chdir: ROOT
      )
      assert status.success?, "#{stdout}\n#{stderr}"
      log = JSON.parse(File.read(output, encoding: "utf-8"))
      assert_equal true, log.fetch("definitional_equality")
      assert_equal "Examples.NeutralBusiness.specTotal_eq_implTotal", log.fetch("theorem")
      assert_equal ["propext"], log.fetch("axioms")
      refute_match(/\ATrue\z/, log.fetch("theorem_type"))
    end
  end

  def test_implementation_run_bound_to_a_different_claim_is_rejected
    with_fixture do |root|
      run_path = "#{FIXTURE}/run.json"
      run = read_json(root, run_path)
      run["equivalence_claim_sha256"] = "f" * 64
      new_digest = write_json(root, run_path, run)
      doc = document
      doc["properties"][0]["implementation"]["run"]["sha256"] = new_digest
      error = assert_raises(P::InvalidSpec) { build(root, doc) }
      assert_match(/different equivalence claim/, error.message)
    end
  end
end
