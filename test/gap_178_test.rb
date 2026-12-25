# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/gap_178_verifier"

class Gap178Test < Minitest::Test
  V = RailsFormal::Gap178Verifier
  PC = RailsFormal::PolicyCertificate
  COMP = RailsFormal::PolicyComposition
  EV = RailsFormal::ExternalVerification
  PE = RailsFormal::PolicyExpression
  SM = RailsFormal::SharedMisconception
  ROOT = File.expand_path("..", __dir__)
  TYPES = { "a" => "bool", "b" => "bool" }.freeze
  STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze

  def load_default_catalog
    V.load_json(File.join(ROOT, V::DEFAULT_CATALOG_PATH), "pinned negative catalog")
  end

  def load_default_mapping
    V.load_json(File.join(ROOT, V::DEFAULT_MAPPING_PATH), "rejection mapping")
  end

  def test_gap_178_1_mapping_covers_all_issues_and_references_real_branches_and_premises
    catalog = load_default_catalog
    mapping = load_default_mapping
    result = V.verify_rejection_mapping(root: ROOT, catalog_document: catalog)
    assert_equal "verified", result.fetch("status"), result.inspect
    assert_equal V::ISSUES.sort, result.fetch("covered_issues")
    assert_equal V::LEAN_SOUNDNESS_THEOREM, result.fetch("soundness_theorem")
    assert_equal V.digest_json(mapping), result.fetch("mapping_sha256")
    assert_equal V.digest_json(catalog), result.fetch("catalog_sha256")
    assert_equal catalog.fetch("cases").length,
                 result.fetch("entries").flat_map { |entry| entry.fetch("negative_example_ids") }.uniq.length

    catalog_ids = catalog.fetch("cases").map { |entry| entry.fetch("id") }
    result.fetch("entries").each do |entry|
      assert_includes V::SOUNDNESS_PREMISES, entry.fetch("soundness_premise")
      assert_includes catalog_ids, entry.fetch("negative_example_ids").first
      assert File.file?(File.join(ROOT, entry.dig("implementation", "path")))
    end

    Dir.mktmpdir("gap178-mapping") do |directory|
      missing_issue = JSON.parse(JSON.generate(mapping))
      missing_issue["entries"] = missing_issue["entries"].reject { |entry| entry["issue_id"] == 52 }
      missing_path = File.join(directory, "missing_issue.json")
      File.write(missing_path, JSON.generate(missing_issue), encoding: "utf-8")
      rejected = V.verify_rejection_mapping(root: ROOT, mapping_path: missing_path,
                                            catalog_document: catalog)
      assert_equal "rejected", rejected.fetch("status"), rejected.inspect
      assert_equal "missing_issue_coverage", rejected.fetch("reason")

      wrong_symbol = JSON.parse(JSON.generate(mapping))
      wrong_symbol["entries"].first["implementation"]["symbol"] = "not_a_real_checker_branch"
      symbol_path = File.join(directory, "wrong_symbol.json")
      File.write(symbol_path, JSON.generate(wrong_symbol), encoding: "utf-8")
      rejected = V.verify_rejection_mapping(root: ROOT, mapping_path: symbol_path,
                                            catalog_document: catalog)
      assert_equal "rejected", rejected.fetch("status"), rejected.inspect
      assert_equal "implementation_symbol_missing", rejected.fetch("reason")

      wrong_premise = JSON.parse(JSON.generate(mapping))
      wrong_premise["entries"].first["soundness_premise"] = "undefined_premise"
      premise_path = File.join(directory, "wrong_premise.json")
      File.write(premise_path, JSON.generate(wrong_premise), encoding: "utf-8")
      rejected = V.verify_rejection_mapping(root: ROOT, mapping_path: premise_path,
                                            catalog_document: catalog)
      assert_equal "rejected", rejected.fetch("status"), rejected.inspect
      assert_equal "unknown_soundness_premise", rejected.fetch("reason")
    end
  end

  def test_gap_178_1_pinned_catalog_digest_and_old_negative_replay
    catalog = load_default_catalog
    assert_equal V::PINNED_CATALOG_SHA256, V.digest_json(catalog),
                 "pinned catalog digest constant must match the checked-in catalog"

    replay = V.verify_pinned_catalog(root: ROOT)
    assert_equal "verified", replay.fetch("status"), replay.inspect
    assert_equal true, replay.fetch("digest_match")
    assert_equal true, replay.fetch("payload_digests_verified")
    assert_equal catalog.fetch("cases").length, replay.dig("counts", "cases")
    assert_equal 0, replay.dig("counts", "mismatched")
    assert_empty replay.fetch("issues")

    # Old negatives keep their pinned rejection verdict even when a target PR
    # supplies a changed expectation; overrides are recorded and ignored.
    override_replay = V.verify_pinned_catalog(
      root: ROOT,
      current_expectation_overrides: { "NEG178-179-02" => "accepted" }
    )
    assert_equal "verified", override_replay.fetch("status"), override_replay.inspect
    row = override_replay.fetch("observations").find { |entry| entry.fetch("id") == "NEG178-179-02" }
    assert_equal "rejected", row.fetch("expected_verdict")
    assert_equal "rejected", row.fetch("observed_verdict")
    assert_equal true, row.fetch("target_expectation_override_ignored")
    assert_includes override_replay.fetch("ignored_target_expectation_overrides"), "NEG178-179-02"

    tampered = JSON.parse(JSON.generate(catalog))
    tampered["cases"].first["payload"]["operation"] = "proof_carrying_unqualified_theorem"
    digest_mismatch = V.verify_pinned_catalog(catalog: tampered, root: ROOT)
    assert_equal "rejected", digest_mismatch.fetch("status")
    assert_equal "catalog_digest_mismatch", digest_mismatch.fetch("reason")

    recomputed_anchor = V.verify_pinned_catalog(
      catalog: tampered, root: ROOT, expected_catalog_sha256: V.digest_json(tampered)
    )
    assert_equal "rejected", recomputed_anchor.fetch("status")
    assert_equal "payload_digest_mismatch", recomputed_anchor.fetch("reason")

    changed_verdict = JSON.parse(JSON.generate(catalog))
    changed_verdict["cases"].first["expected_verdict"] = "accepted"
    changed_replay = V.verify_pinned_catalog(
      catalog: changed_verdict, root: ROOT,
      expected_catalog_sha256: V.digest_json(changed_verdict)
    )
    assert_equal "rejected", changed_replay.fetch("status"), changed_replay.inspect
    assert_equal 1, changed_replay.dig("counts", "mismatched")
  end

  def test_gap_178_2_seven_negative_classes_rejected_and_positive_accepted
    result = V.verify_non_vacuity(root: ROOT)
    assert_equal "verified", result.fetch("status"), result.inspect
    assert_equal 7, result.fetch("required_class_count")
    assert_equal V::REQUIRED_NEGATIVE_CLASSES.sort,
                 result.fetch("classes").map { |row| row.fetch("class_id") }.sort
    result.fetch("classes").each do |row|
      assert_equal true, row.fetch("negative_rejected"), row.inspect
      assert_equal true, row.fetch("positive_accepted"), row.inspect
      assert_equal true, row.fetch("claim_model_negative_rejected"), row.inspect
      assert_equal true, row.fetch("claim_model_positive_accepted"), row.inspect
      refute_empty row.fetch("negative_examples")
    end
    assert_equal true, result.fetch("reference_checker_qualifies")
    assert_equal true, result.fetch("always_rejecting_checker_disqualified")

    positive = V.check_guarantee_claim(V.positive_guarantee_claim)
    assert_equal "accepted", positive.fetch("status")
    assert_equal true, positive.fetch("guarantee")
    assert_equal true, V.qualifying_checker?(V.method(:check_guarantee_claim))
    refute V.qualifying_checker?(V.always_rejecting_checker)

    V::REQUIRED_NEGATIVE_CLASSES.each do |class_id|
      negative = V.check_guarantee_claim(V.negative_guarantee_claim(class_id))
      assert_equal "rejected", negative.fetch("status"), "#{class_id}: #{negative.inspect}"
      assert_equal false, negative.fetch("guarantee")
    end
  end

  def test_gap_178_2_real_ruby_negative_cases_and_positive_controls
    catalog = load_default_catalog
    catalog.fetch("cases").each do |entry|
      observed = V.evaluate_payload(entry.fetch("payload"), root: ROOT)
      assert_equal entry.fetch("expected_verdict"), observed.fetch("verdict"),
                   "#{entry['id']}: #{observed.inspect}"
      assert_includes observed.fetch("reason"), entry.fetch("expected_indicator"),
                      "#{entry['id']}: #{observed.inspect}"
    end

    # Corresponding normal/non-vacuous proofs and artifacts are accepted.
    assert_equal "accepted", PC.check_document(PC.build("a and b", types: TYPES)).fetch("status")
    assert_equal true, SM.precondition_analysis(SM.parse_predicate("a or not a")).fetch("satisfiable")
    assert_equal true, PE.evaluate(PE.parse("a == a"), { "a" => 1 })

    path = COMP.build_path("not(not(a)) and b", types: TYPES)
    bundle = COMP.build_evidence_bundle(path)
    baseline = COMP.invalidate_evidence(bundle)
    assert_equal "evaluated", baseline.fetch("status")
    assert_equal 0, baseline.dig("counts", "invalidated")
    assert_equal "closed",
                 EV.compute_tcb([V.tcb_node("closed_node", axioms: STANDARD_AXIOMS.dup)]).fetch("status")

    model = EV.build_invalidation_model(path, toolchain: ["lean=4.36.0", "ruby=4.0.10"])
    tcb = EV.compute_tcb(model.fetch("nodes"), toolchain: model.fetch("toolchain"))
    assert_equal "closed", tcb.fetch("status")
    EV.ensure_tcb_closed!(tcb)

    # Positive policy expression validation over a non-empty domain is not
    # reported as the empty-domain incomplete failure.
    nonempty = RailsFormal::PolicyExpressionBackends.validate(
      "x > 0", variables: ["x"], domains: { "x" => [1, 2] },
      required_backends: ["ruby"]
    )
    refute_equal "incomplete", nonempty.fetch("status"), nonempty.inspect
  end

  def test_cli_help_verify_and_tampered_catalog_exit_code
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, "tools/gap_178.rb", "--help", chdir: ROOT)
    assert status.success?, stderr
    assert_includes stdout, "Usage:"
    assert_includes stdout, "non-vacuity"

    verify_out, verify_err, verify_status =
      Open3.capture3(RbConfig.ruby, "tools/gap_178.rb", "verify", chdir: ROOT)
    assert verify_status.success?, verify_err
    verify_report = JSON.parse(verify_out)
    assert_equal "verified", verify_report.fetch("status")
    assert_equal 178, verify_report.fetch("issue_id")
    assert_equal %w[GAP.178.1 GAP.178.2], verify_report.fetch("work_ids")

    replay_out, replay_err, replay_status = Open3.capture3(
      RbConfig.ruby, "tools/gap_178.rb", "replay",
      "--override-expectations", '{"NEG178-179-02":"accepted"}', chdir: ROOT
    )
    assert replay_status.success?, replay_err
    replay_report = JSON.parse(replay_out)
    assert_equal "verified", replay_report.fetch("status")
    assert_equal V::PINNED_CATALOG_SHA256, replay_report.fetch("catalog_sha256")

    Dir.mktmpdir("gap178-cli") do |directory|
      tampered = load_default_catalog
      tampered["cases"].first["expected_indicator"] = "tampered"
      path = File.join(directory, "tampered_catalog.json")
      File.write(path, JSON.generate(tampered), encoding: "utf-8")
      out, _err, rejected_status = Open3.capture3(
        RbConfig.ruby, "tools/gap_178.rb", "replay", "--catalog", path, chdir: ROOT
      )
      assert_equal 1, rejected_status.exitstatus
      report = JSON.parse(out)
      assert_equal "rejected", report.fetch("status")
      assert_equal "catalog_digest_mismatch", report.fetch("reason")

      invalid_out, invalid_err, invalid_status = Open3.capture3(
        RbConfig.ruby, "tools/gap_178.rb", "mapping",
        "--mapping", File.join(directory, "missing.json"), chdir: ROOT
      )
      assert_equal 2, invalid_status.exitstatus
      assert_empty invalid_out
      assert_includes invalid_err, "missing_file"
    end
  end

  def test_lean_kernel_checks_soundness_and_non_trivial_checker_theorems
    skip "lake is not installed" unless system("lake --version", out: File::NULL, err: File::NULL)

    names = %w[
      Rails.SoundnessGap178.checkClaim_sound
      Rails.SoundnessGap178.positive_reference_accepted
      Rails.SoundnessGap178.same_name_different_proposition_rejected
      Rails.SoundnessGap178.unsatisfiable_premise_rejected
      Rails.SoundnessGap178.both_sides_none_rejected
      Rails.SoundnessGap178.unchecked_external_proof_rejected
      Rails.SoundnessGap178.upstream_dependency_swap_rejected
      Rails.SoundnessGap178.empty_domain_or_evidence_rejected
      Rails.SoundnessGap178.unknown_timeout_unverified_rejected
      Rails.SoundnessGap178.all_negative_classes_rejected
      Rails.SoundnessGap178.reference_checker_qualifies
      Rails.SoundnessGap178.always_rejecting_checker_disqualified
    ]
    source = +"import Rails.SoundnessGap178\n"
    names.each do |name|
      source << "#check #{name}\n"
      source << "#print axioms #{name}\n"
    end
    output, status = PC.run_lean_source(source)
    assert status.success?, output
    refute_match(/sorry/i, output)
    names.each do |name|
      assert_includes output, name
      axioms = PC.axiom_closure(output, name)
      refute_nil axioms, "#{name}: #{output}"
      assert_empty axioms - STANDARD_AXIOMS, "#{name}: #{axioms.inspect}"
    end
  end

  def test_gap_178_evidence_record_and_ci_integration
    evidence_path = File.join(ROOT, "rails_formal/evidence/gap_178_evidence.json")
    evidence = JSON.parse(File.read(evidence_path, encoding: "utf-8"))
    assert_equal 178, evidence.fetch("issue_id")
    assert_equal "GAP.178.1", evidence.dig("criteria", "GAP.178.1", "work_id")
    assert_equal "GAP.178.2", evidence.dig("criteria", "GAP.178.2", "work_id")
    assert_equal V::PINNED_CATALOG_SHA256, evidence.dig("pinned_negative_catalog", "catalog_sha256")
    assert_includes %w[not_run verified_locally_pending_clean_checkout_and_independent_review verified], evidence.fetch("status")
    Array(evidence["commands"]).each do |command|
      next unless command["status"] == "not_run"

      assert_nil command["exit_code"], command.inspect
    end

    workflow = File.read(File.join(ROOT, ".github/workflows/lean_action_ci.yml"), encoding: "utf-8")
    verify_all = File.read(File.join(ROOT, "scripts/verify_all.sh"), encoding: "utf-8")
    [workflow, verify_all].each do |text|
      assert_includes text, "Rails.SoundnessGap178"
      assert_includes text, "test/gap_178_test.rb"
    end
  end
end
