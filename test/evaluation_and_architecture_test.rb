# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/evaluation_matrix"
require_relative "../lib/rails_formal/architecture"
require_relative "support/evaluation_fixture"

class EvaluationAndArchitectureTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  E = RailsFormal::EvaluationMatrix
  A = RailsFormal::Architecture
  ARTIFACT = {
    "path" => "ISSUE_RESOLUTION_GOAL.md",
    "sha256" => Digest::SHA256.file(File.join(ROOT, "ISSUE_RESOLUTION_GOAL.md")).hexdigest
  }.freeze
  NEUTRAL_SOURCE = {
    "kind" => "neutral_fixture",
    "name" => "neutral/authorization.rb",
    "path" => "test/fixtures/evaluation/neutral/authorization.rb",
    "sha256" => Digest::SHA256.file(File.join(ROOT, "test/fixtures/evaluation/neutral/authorization.rb")).hexdigest
  }.freeze
  MUTANTS = %w[m1 m2 m3 m4 m5].freeze

  def setup
    @root = EvaluationFixture.root
    @holdout = EvaluationFixture.holdout_bundle(
      root: @root,
      id: "legacy",
      prefix: "legacy",
      holdout_vectors: EvaluationFixture.default_vectors("holdout", 2),
      train_vectors: EvaluationFixture.default_vectors("train", 2)
    )
  end

  def teardown
    EvaluationFixture.cleanup
  end

  # ---------------------------------------------------------------- legacy matrix

  def test_evaluation_matrix_reports_incremental_defects_without_counting_unknown
    document = legacy_document(
      "normal" => { "status" => "passed", "killed" => 2, "total" => 5, "defects" => ["d1"] },
      "pbt" => { "status" => "passed", "killed" => 3, "total" => 5, "defects" => %w[d1 d2] },
      "model" => { "status" => "passed", "killed" => 4, "total" => 5, "defects" => ["d1"] },
      "theorem" => { "status" => "passed", "killed" => 5, "total" => 5, "defects" => ["d1"] }
    )
    report = E.evaluate(document, root: ROOT)
    assert_equal "valid", report.fetch("status")
    assert_equal ["d1"], report.dig("applications", 0, "methods", "normal", "defects")
    assert_equal %w[d1 d2], report.dig("applications", 0, "methods", "pbt", "defects")
    assert_equal ["d2"], report.fetch("applications").first.fetch("incremental_defects").fetch("pbt")
    assert_equal 1, report.dig("summary", "theorem", "defects")
    assert_equal 1, report.dig("denominators", "applications_counted")

    unknown = legacy_document(
      "normal" => { "status" => "passed", "killed" => 2, "total" => 5 },
      "pbt" => { "status" => "passed", "killed" => 3, "total" => 5, "unknown_ids" => ["m5"] },
      "model" => { "status" => "passed", "killed" => 4, "total" => 5 },
      "theorem" => { "status" => "passed", "killed" => 5, "total" => 5 }
    )
    unknown_report = E.evaluate(unknown, root: ROOT)
    assert_equal "incomplete", unknown_report.fetch("status")
    assert_equal 0, unknown_report.dig("applications", 0, "methods", "pbt", "defects").length
    assert_nil unknown_report.dig("applications", 0, "incremental_defects", "pbt")

    refused = legacy_document(
      "normal" => { "status" => "passed", "killed" => 2, "total" => 5 },
      "pbt" => { "status" => "passed", "killed" => 3, "total" => 5 },
      "model" => { "status" => "passed", "killed" => 4, "total" => 5 },
      "theorem" => { "status" => "passed", "killed" => 5, "total" => 5 }
    )
    refused["applications"][0]["known_counterexamples_only"] = true
    assert_raises(E::InvalidEvaluation) { E.evaluate(refused, root: ROOT) }
  end

  def test_evaluation_matrix_rejects_unknown_status_and_inconsistent_mutants
    document = executed_legacy_document
    assert_equal "incomplete", E.evaluate(document, root: ROOT).fetch("status")

    document = legacy_document(
      "normal" => { "status" => "passed", "killed" => 2, "total" => 5 },
      "pbt" => { "status" => "passed", "killed" => 2, "total" => 5 },
      "model" => { "status" => "passed", "killed" => 2, "total" => 5 },
      "theorem" => { "status" => "passed", "killed" => 2, "total" => 5 }
    )
    document["applications"][0]["methods"]["normal"]["mutants_killed"] = 6
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = legacy_document(
      "normal" => { "status" => "passed", "killed" => 2, "total" => 5 },
      "pbt" => { "status" => "passed", "killed" => 2, "total" => 5 },
      "model" => { "status" => "passed", "killed" => 2, "total" => 5 },
      "theorem" => { "status" => "passed", "killed" => 2, "total" => 5 }
    )
    document["applications"][0]["methods"]["normal"]["false_positives"] = 6
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = legacy_document(
      "normal" => { "status" => "passed", "killed" => 2, "total" => 5 },
      "pbt" => { "status" => "passed", "killed" => 2, "total" => 5 },
      "model" => { "status" => "passed", "killed" => 2, "total" => 5 },
      "theorem" => { "status" => "passed", "killed" => 2, "total" => 5 }
    )
    document["applications"][0]["methods"]["normal"].delete("artifact")
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }
  end

  def test_evaluation_matrix_never_counts_failed_not_run_or_synthetic
    %w[failed not_run synthetic].each do |status|
      document = legacy_document(
        "normal" => { "status" => status, "killed" => 1, "total" => 5 },
        "pbt" => { "status" => "passed", "killed" => 2, "total" => 5 },
        "model" => { "status" => "passed", "killed" => 2, "total" => 5 },
        "theorem" => { "status" => "passed", "killed" => 2, "total" => 5 }
      )
      report = E.evaluate(document, root: ROOT)
      assert_equal "incomplete", report.fetch("status"), status
      assert_equal 0, report.dig("applications", 0, "methods", "normal", "defects").length, status
      assert_equal 0, report.dig("summary", "normal", "defects"), status
      assert_nil report.dig("applications", 0, "incremental_defects", "pbt"), status
    end
  end

  # ---------------------------------------------------------------- schema 2

  def test_synthetic_neutral_fixture_covers_all_categories_and_modes
    document = JSON.parse(File.read(File.join(ROOT, "test/fixtures/evaluation/neutral_apps.json")))
    report = E.evaluate(document, root: ROOT)
    assert_equal "synthetic", report.fetch("status")
    assert_equal "synthetic_fixture", report.dig("provenance", "kind")
    assert_equal 6, report.fetch("applications").length
    assert_equal [20261208, 20261209, 20261210], document.fetch("seeds")
    assert_equal 3, document.fetch("repetitions")
    assert_equal E::CATEGORIES, report.dig("categories", "present")
    assert(report.dig("categories", "complete"))
    assert(report.fetch("applications").all? { |app| app.fetch("holdout") == true })
    assert(report.fetch("applications").all? { |app| app.fetch("status") == "synthetic" })
    assert_equal 0, report.dig("summary", "methods", "normal", "without_translation", "applications_counted")
    assert_equal false, report.dig("claims", "general_success")
    assert(report.fetch("applications").all? { |app| app.fetch("source").fetch("pin_verified") })
    # A fixture matrix must not pretend to be an executed holdout.
    assert_equal "synthetic", report.fetch("applications").first.fetch("status")
  end

  def test_executed_v2_matrix_reports_mutation_coverage_extraction_and_translation_delta
    document = executed_v2_document
    report = E.evaluate(document, root: ROOT)
    assert_equal "valid", report.fetch("status")
    assert_equal E::CATEGORIES, report.dig("categories", "present")
    assert_equal 2, report.dig("recorded", "repetitions")
    assert_equal [1, 2], report.dig("recorded", "seeds")
    cell = report.dig("summary", "methods", "pbt", "with_translation")
    assert_equal 6, cell.fetch("applications_counted")
    assert_equal 1.0, cell.fetch("mutation_score")
    assert_in_delta 0.75, cell.fetch("coverage_mean"), 0.0001
    assert_in_delta 0.93, cell.fetch("extraction_accuracy_mean"), 0.0001
    assert_equal 0, cell.fetch("unknown")
    assert_equal 12, cell.fetch("runs_expected")
    assert_equal 12, cell.fetch("runs_validated")
    effect = report.dig("summary", "translation_effect", "normal")
    assert_equal 0, effect.fetch("defect_delta")
    assert_equal 0.2, effect.fetch("mutation_score_delta")
    assert_equal false, report.dig("claims", "general_success")
    assert_equal "known_defect", report.fetch("applications").first.fetch("known_defects").first
    assert_equal ["novel-defect"], report.fetch("applications").first.fetch("methods").fetch("pbt").fetch("modes").fetch("with_translation").fetch("novel_defects")
    assert_equal "comparable", report.fetch("applications").first.fetch("comparison").fetch("status")
  end

  def test_executed_v2_requires_repetitions_and_matching_seeds
    document = executed_v2_document
    document["repetitions"] = 1
    document["seeds"] = [1]
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = executed_v2_document
    document["seeds"] = [1, 3]
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = executed_v2_document
    document["applications"].first["methods"]["normal"]["without_translation"]["runs"].pop
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }
  end

  def test_executed_v2_never_counts_timeout_unsupported_unknown_or_not_applicable
    %w[timeout unsupported unknown failed not_run].each do |status|
      document = executed_v2_document(run_status: status, status_app: "app-authorization", status_method: "pbt", status_mode: "with_translation")
      report = E.evaluate(document, root: ROOT)
      assert_equal "incomplete", report.fetch("status"), status
      assert_equal 5, report.dig("summary", "methods", "pbt", "with_translation", "applications_counted"), status
      assert_equal 0, report.dig("applications", 0, "methods", "pbt", "modes", "with_translation", "defects").length, status
    end
  end

  def test_executed_v2_rejects_missing_category_and_invalid_status
    document = executed_v2_document
    document["applications"].pop
    report = E.evaluate(document, root: ROOT)
    assert_equal "incomplete", report.fetch("status")
    assert_equal ["concurrency"], report.dig("categories", "missing")

    document = executed_v2_document
    document["applications"].first["category"] = "analytics"
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = executed_v2_document
    document["applications"].first["methods"]["pbt"]["with_translation"]["runs"].first["status"] = "mostly_passed"
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }
  end

  def test_executed_v2_rejects_known_counterexample_only_stale_sources_and_bad_metrics
    document = executed_v2_document
    document["applications"].first["known_counterexamples_only"] = true
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = executed_v2_document
    document["applications"].first["source"]["sha256"] = "0" * 64
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = executed_v2_document
    document["applications"].first["methods"]["pbt"]["with_translation"]["runs"].first["coverage"] = 1.2
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = executed_v2_document
    document["applications"].first["methods"]["pbt"]["with_translation"]["runs"].first["mutants_killed"] = 99
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = executed_v2_document
    document["applications"].first["holdout"] = false
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }
  end

  def test_v2_oss_revision_pin_is_required_but_not_claimed_as_a_checkout
    document = executed_v2_document(source: { "kind" => "oss", "name" => "neutral/upstream", "revision" => "88e51877fd10fe6c5c6818ecfaac07b315ec88de" })
    report = E.evaluate(document, root: ROOT)
    source = report.fetch("applications").first.fetch("source")
    assert_equal true, source.fetch("pin_verified")
    assert_equal false, source.fetch("remote_checkout_verified")

    document["applications"].first["source"]["revision"] = "main"
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }
  end

  # ---------------------------------------------------------------- architecture

  def test_architecture_report_links_declared_theorems_and_flags_missing
    boundaries = {
      "compiler_levels" => {
        "level_1" => {
          "name" => "Level 1", "proved_in_lean" => { "key_theorems" => ["Demo.sound"], "lean_modules" => ["Demo"] },
          "unproved_boundaries" => ["emitter"]
        },
        "level_2" => {
          "name" => "Level 2", "proved_in_lean" => { "key_theorems" => ["Demo.missing"], "lean_modules" => [] },
          "unproved_boundaries" => ["runtime"]
        }
      }
    }
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "Demo.lean"), "theorem sound : True := trivial\n")
      report = A.report(boundaries, root: directory)
      assert_equal "broken", report.fetch("status")
      assert_equal ["Demo.missing"], report.fetch("levels").last.fetch("missing_theorems")
      assert_equal 2, report.dig("guarantee_composition", "conditional_segments")
      assert_equal 2, report.fetch("chains").length
    end
  end

  def test_architecture_layers_and_composition_keep_contracts_explicit
    boundaries = JSON.parse(File.read(File.join(ROOT, "FORMAL_BOUNDARIES.json")))
    report = A.report(boundaries, root: ROOT)
    assert_equal "linked", report.fetch("status")
    assert_equal "linked_with_contracts", report.fetch("overall_status")
    assert_equal "linked", report.dig("layer_boundaries", "status")
    assert_equal 7, report.dig("layer_boundaries", "layers").length
    assert_includes report.dig("layer_boundaries", "unverifiable_layers"), "comprehension"
    assert_equal "conditional", report.dig("composition", "status")
    assert_equal %w[authorization_lean_to_rails paid_leave_ruby_import leave_sql_refinement_contract],
                 report.dig("composition", "chains").map { |chain| chain.fetch("id") }
    chain = report.dig("composition", "chains").find { |item| item.fetch("id") == "authorization_lean_to_rails" }
    assert_equal false, chain.fetch("claim_is_new_theorem")
    assert(chain.fetch("unproved_assumptions").any? { |assumption| assumption.fetch("kind") == "contract" })
    assert_equal false, chain.fetch("proof_rechecked")
  end

  def test_composition_can_link_declarations_only_with_kernel_replay
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "Spec.lean"), "namespace Demo\ntheorem safe : True := trivial\nend Demo\n")
      File.write(File.join(directory, "replay.txt"), "checked by kernel\n")
      boundaries = {
        "compiler_levels" => {
          "level_1" => { "name" => "L1", "proved_in_lean" => { "key_theorems" => ["Demo.safe"] }, "unproved_boundaries" => [] }
        },
        "layer_boundaries" => minimal_layers(directory),
        "composition_chains" => {
          "demo" => {
            "scope" => "demo",
            "claim" => { "id" => "demo", "property" => "True", "boundary" => "unit" },
            "segments" => [{
              "id" => "proof",
              "theorem" => "Demo.safe",
              "evidence" => ["Spec.lean"],
              "assumptions" => [{ "kind" => "proved", "text" => "kernel build" }],
              "kernel_replay" => { "path" => "replay.txt", "sha256" => Digest::SHA256.file(File.join(directory, "replay.txt")).hexdigest }
            }]
          }
        }
      }
      report = A.report(boundaries, root: directory, sources: [File.join(directory, "Spec.lean")])
      chain = report.dig("composition", "chains").first
      assert_equal "declaration_linked", chain.fetch("status")
      assert_equal true, chain.fetch("proof_rechecked")
      assert_equal "linked", report.fetch("overall_status")
    end
  end

  def test_composition_missing_theorem_or_stale_evidence_is_broken
    boundaries = JSON.parse(File.read(File.join(ROOT, "FORMAL_BOUNDARIES.json")))
    boundaries["composition_chains"]["authorization_lean_to_rails"]["segments"].first["theorem"] = "Examples.Authorization.not_declared"
    report = A.report(boundaries, root: ROOT)
    assert_equal "broken", report.dig("composition", "status")
    assert_equal "broken", report.fetch("overall_status")

    boundaries = JSON.parse(File.read(File.join(ROOT, "FORMAL_BOUNDARIES.json")))
    boundaries["layer_boundaries"]["evidence"]["artifacts"] = [{ "path" => "FORMAL_BOUNDARIES.json", "sha256" => "0" * 64 }]
    report = A.report(boundaries, root: ROOT)
    assert_equal "broken", report.dig("layer_boundaries", "status")
  end

  def test_layer_boundaries_reject_missing_layers_and_unknown_trust
    boundaries = JSON.parse(File.read(File.join(ROOT, "FORMAL_BOUNDARIES.json")))
    boundaries["layer_boundaries"].delete("evidence")
    assert_raises(A::InvalidBoundaries) { A.report(boundaries, root: ROOT) }

    boundaries = JSON.parse(File.read(File.join(ROOT, "FORMAL_BOUNDARIES.json")))
    boundaries["layer_boundaries"]["compiler"]["trust"] = "probably_fine"
    assert_raises(A::InvalidBoundaries) { A.report(boundaries, root: ROOT) }
  end

  def test_guarantee_scope_cannot_claim_proved_without_a_theorem
    Dir.mktmpdir do |directory|
      File.write(File.join(directory, "artifact.rb"), "puts :ok\n")
      File.write(File.join(directory, "harness.rb"), "puts '{\"results\":[]}'\n")
      spec = minimal_dual_spec(directory)
      spec["guarantee_scope"]["transformations"] = [{ "id" => "bad", "status" => "proved", "scope" => "no theorem" }]
      assert_raises(A::InvalidBoundaries) { A.dual_path(spec, root: directory, runner: ->(*) { { "status" => "ok", "results" => [] } }, lean_runner: ->(_path, root:) { { "status" => "passed" } }) }
    end
  end

  # ---------------------------------------------------------------- dual paths

  def test_dual_path_matches_expected_values_and_detects_precondition_violations
    Dir.mktmpdir do |directory|
      spec = minimal_dual_spec(directory)
      runner = lambda do |id, _config, vectors, _root|
        results = vectors.map do |vector|
          if vector["precondition"]
            { "id" => vector.fetch("id"), "error" => "ArgumentError", "message" => "guard" }
          else
            { "id" => vector.fetch("id"), "value" => vector.fetch("expected") }
          end
        end
        { "status" => "ok", "results" => results }
      end
      report = A.dual_path(spec, root: directory, runner: runner, lean_runner: ->(_path, root:) { { "status" => "passed" } })
      assert_equal "verified_bounded", report.fetch("status")
      assert_equal "equivalent", report.dig("runtime", "status")
      assert_equal 1, report.dig("runtime", "vectors_checked")
      assert_equal 1, report.dig("runtime", "preconditions_checked")
      assert_equal 2, report.dig("runtime", "path_count")
    end
  end

  def test_dual_path_mismatch_and_undetected_precondition_are_not_success
    Dir.mktmpdir do |directory|
      spec = minimal_dual_spec(directory)
      mismatching = lambda do |id, _config, vectors, _root|
        results = vectors.map do |vector|
          if vector["precondition"]
            { "id" => vector.fetch("id"), "value" => 1 }
          else
            value = id == "compiler_backed" ? !vector.fetch("expected") : vector.fetch("expected")
            { "id" => vector.fetch("id"), "value" => value }
          end
        end
        { "status" => "ok", "results" => results }
      end
      report = A.dual_path(spec, root: directory, runner: mismatching, lean_runner: ->(_path, root:) { { "status" => "passed" } })
      assert_equal "mismatch", report.fetch("status")
      assert_equal "mismatch", report.dig("runtime", "status")
      assert(report.dig("runtime", "mismatches").any?)

      precondition_gap = lambda do |_id, _config, vectors, _root|
        { "status" => "ok", "results" => vectors.map do |vector|
          { "id" => vector.fetch("id"), "value" => vector["precondition"] ? 1 : vector.fetch("expected") }
        end }
      end
      report = A.dual_path(spec, root: directory, runner: precondition_gap, lean_runner: ->(_path, root:) { { "status" => "passed" } })
      assert_equal "mismatch", report.fetch("status")
      assert_equal 1, report.dig("runtime", "precondition_failures").length
    end
  end

  def test_dual_path_lean_unavailable_is_conditional_not_verified
    Dir.mktmpdir do |directory|
      spec = minimal_dual_spec(directory)
      runner = lambda do |_id, _config, vectors, _root|
        { "status" => "ok", "results" => vectors.map do |vector|
          if vector["precondition"]
            { "id" => vector.fetch("id"), "error" => "ArgumentError", "message" => "guard" }
          else
            { "id" => vector.fetch("id"), "value" => vector.fetch("expected") }
          end
        end }
      end
      report = A.dual_path(spec, root: directory, runner: runner,
                           lean_runner: ->(_path, root:) { { "status" => "unavailable", "error" => "no lake" } })
      assert_equal "conditional", report.fetch("status")
      assert_equal "unavailable", report.dig("lean", "status")
    end
  end

  def test_dual_path_stale_or_missing_artifact_is_broken
    Dir.mktmpdir do |directory|
      spec = minimal_dual_spec(directory)
      File.write(File.join(directory, "artifact.rb"), "changed\n")
      runner = ->(_id, _config, _vectors, _root) { { "status" => "ok", "results" => [] } }
      report = A.dual_path(spec, root: directory, runner: runner, lean_runner: ->(_path, root:) { { "status" => "passed" } })
      assert_equal "broken", report.fetch("status")
      assert(report.fetch("paths").values.any? { |path| path.fetch("status") == "broken" })
    end
  end

  def test_real_neutral_cores_execute_ruby_and_match_the_same_reduced_spec
    %w[paid_leave authorization policy_features].each do |name|
      spec = JSON.parse(File.read(File.join(ROOT, "test/fixtures/evaluation/bidirectional/#{name}.json")))
      report = A.dual_path(spec, root: ROOT, lean_runner: ->(_path, root:) { { "status" => "passed" } })
      assert_equal "equivalent", report.dig("runtime", "status"), name
      assert(report.dig("runtime", "vectors_checked").positive?, name)
      assert(report.dig("runtime", "precondition_failures").empty?, name)
      assert_equal false, report.dig("comparison", "comprehension", "status") == "measured", name
    end
  end

  def test_real_lean_proofs_when_lake_is_available
    skip "lake is not on PATH" unless system("lake", "--version", out: File::NULL, err: File::NULL)

    spec = JSON.parse(File.read(File.join(ROOT, "test/fixtures/evaluation/bidirectional/paid_leave.json")))
    report = A.dual_path(spec, root: ROOT)
    assert_equal "verified_bounded", report.fetch("status")
    assert_equal "passed", report.dig("lean", "status")
    assert_equal 13, report.dig("lean", "vectors_proved")
    assert_equal 1, report.dig("lean", "files_checked")
  end

  def test_end_to_end_keeps_compiler_free_and_backed_paths_separate
    boundaries = JSON.parse(File.read(File.join(ROOT, "FORMAL_BOUNDARIES.json")))
    spec = JSON.parse(File.read(File.join(ROOT, "test/fixtures/evaluation/bidirectional/paid_leave.json")))
    dual = A.dual_path(spec, root: ROOT, lean_runner: ->(_path, root:) { { "status" => "passed" } })
    report = A.end_to_end(boundaries, dual, chain_id: "paid_leave_ruby_import", root: ROOT)
    assert_equal "bounded_with_contracts", report.fetch("status")
    assert_equal false, report.fetch("new_kernel_theorem")
    assert_equal "equivalent", report.dig("runtime", "status")
    assert_equal "passed", report.dig("lean", "status")
    assert_equal "original Ruby source executed directly", report.dig("compiler_free", "role")
    assert_match(/Lean-authored/, report.dig("compiler_backed", "role"))
    assert_operator report.fetch("unproved_assumptions").length, :>, 0
    assert(report.fetch("unsupported").any? { |entry| entry.include?("Rails controllers") })
    assert(report.fetch("notes").any? { |note| note.include?("not a new end-to-end theorem") })
  end

  def test_rails_exit_zero_does_not_prove_complete_request_coverage
    success = Struct.new(:exitstatus) { def success? = exitstatus.zero? }.new(0)
    evidence = { "checked_requests" => A::EXPECTED_REQUESTS, "approval_events" => 1 }
    marker = "ACTION PACK REQUEST TESTS PASSED (10 requests)."
    check = lambda do |text|
      runner = ->(argv, _, _) { [argv.include?("-e") ? "8.0.5.2" : text, "", success] }
      A.rails_boundary_status(root: ROOT, runner: runner).fetch("status")
    end
    assert_equal "passed", check.call("#{JSON.generate(evidence)}\n#{marker}")
    assert_equal "failed", check.call("")
    assert_equal "failed", check.call(marker)
    [evidence.merge("approval_events" => 2),
     evidence.merge("checked_requests" => A::EXPECTED_REQUESTS.take(9)),
     evidence.merge("checked_requests" => A::EXPECTED_REQUESTS.reverse)].each do |invalid|
      assert_equal "failed", check.call("#{JSON.generate(invalid)}\n#{marker}")
    end
  end

  def test_missing_or_partial_generated_theorem_link_breaks_an_otherwise_passing_path
    spec = JSON.parse(File.read(File.join(ROOT, "test/fixtures/evaluation/bidirectional/authorization.json")))
    config = spec.fetch("paths").fetch("compiler_backed")
    theorem = config.fetch("proved_theorems").first
    runner = ->(*) { { "status" => "ok", "results" => [] } }
    [theorem.chop, "WrongNamespace.#{theorem.split('.').last}", "Missing.theorem_47"].each do |name|
      path = A.run_path("compiler_backed", config.merge("proved_theorems" => [name]), [], root: ROOT, runner: runner)
      refute path.dig("theorem_links", "header_linked")
      assert_equal "broken", path.fetch("status")
      assert_equal "broken", A.overall_dual_status({ "status" => "equivalent" }, { "status" => "passed" },
                                                   { "compiler_backed" => path })
    end
  end

  def test_rails_boundary_executes_generated_cores_when_bundle_is_available
    report = A.rails_boundary_status(root: ROOT)
    if report.fetch("status") == "unavailable"
      skip report.fetch("reason")
    end
    assert_equal "passed", report.fetch("status"), report.inspect
    assert_match(/\A\d+\.\d+/, report.fetch("rails_version"))
    assert_includes report.fetch("stdout_tail"), "ACTION PACK REQUEST TESTS PASSED"
    assert_includes report.fetch("covers"), "generated authorization core"
  end

  # ---------------------------------------------------------------- tool contracts

  def test_tool_strict_modes_fail_closed_for_synthetic_or_no_lean
    evaluation = File.join(ROOT, "test/fixtures/evaluation/neutral_apps.json")
    _out, _err, status = Open3.capture3(RbConfig.ruby, "tools/architecture.rb", "evaluation",
                                        "--input", evaluation, "--require-valid", chdir: ROOT)
    assert_equal 3, status.exitstatus, "a synthetic matrix must not pass --require-valid"

    _out, _err, status = Open3.capture3(RbConfig.ruby, "tools/architecture.rb", "bidirectional",
                                        "--no-lean", "--require-verified", chdir: ROOT)
    assert_equal 3, status.exitstatus, "--no-lean must not satisfy --require-verified"

    _out, _err, status = Open3.capture3(RbConfig.ruby, "tools/architecture.rb", "report", chdir: ROOT)
    assert_equal 0, status.exitstatus, "the boundary report should link; contracts are reported, not hidden"
  end

  private

  def legacy_document(specs)
    seed = 1
    methods = specs.to_h do |method, spec|
      total = spec.fetch("total", 0)
      killed = spec.fetch("killed", 0)
      unknown_ids = Array(spec["unknown_ids"])
      killed_ids = total.positive? ? MUTANTS.first(killed) : []
      defects = Array(spec["defects"] || killed_ids)
      artifact = EvaluationFixture.artifact(
        root: @root,
        application: "app",
        application_revision: "v1",
        method: method,
        mode: "aggregate",
        seeds: [seed],
        mutants: MUTANTS,
        runs: [{
          "seed" => seed, "status" => spec.fetch("status", "passed"),
          "defects" => defects,
          "killed_ids" => killed_ids, "unknown_ids" => unknown_ids, "mutants_total" => total,
          "coverage" => 0.5, "extraction_accuracy" => 0.9
        }],
        source: NEUTRAL_SOURCE,
        holdout: @holdout.fetch("holdout"),
        tool_version: "tool-v1"
      )
      [method, {
        "status" => spec.fetch("status", "passed"),
        "defects" => defects,
        "mutants_killed" => killed_ids.length,
        "mutants_total" => total,
        "false_positives" => 0,
        "unknown" => unknown_ids.length,
        "coverage" => 0.5,
        "extraction_accuracy" => 0.9,
        "version" => "tool-v1",
        "seed" => seed,
        "artifact" => artifact
      }]    end
    {
      "seeds" => [seed],
      "provenance" => { "kind" => "executed" },
      "applications" => [{
        "id" => "app", "version" => "v1", "holdout" => true,
        "holdout_provenance" => @holdout.fetch("holdout"),
        "train" => @holdout.fetch("train"),
        "methods" => methods
      }]
    }
  end

  def executed_legacy_document
    legacy_document(
      "normal" => { "status" => "unknown", "killed" => 2, "total" => 5, "unknown_ids" => ["m3"] },
      "pbt" => { "status" => "passed", "killed" => 3, "total" => 5 },
      "model" => { "status" => "passed", "killed" => 4, "total" => 5 },
      "theorem" => { "status" => "passed", "killed" => 3, "total" => 5 }
    )
  end

  def executed_v2_document(source: NEUTRAL_SOURCE, run_status: nil, status_app: nil, status_method: nil, status_mode: nil)
    seeds = [1, 2]
    applications = E::CATEGORIES.each_with_index.map do |category, index|
      id = "app-#{category}"
      holdout = EvaluationFixture.holdout_bundle(
        root: @root,
        id: id,
        prefix: id,
        holdout_vectors: EvaluationFixture.default_vectors("#{id}-holdout", 2),
        train_vectors: EvaluationFixture.default_vectors("#{id}-train", 2)
      )
      {
        "id" => id,
        "category" => category,
        "version" => "neutral-v1",
        "holdout" => true,
        "holdout_provenance" => holdout.fetch("holdout"),
        "train" => holdout.fetch("train"),
        "known_counterexamples_only" => false,
        "known_defects" => index.zero? ? ["known_defect"] : [],
        "source" => source.dup,
        "methods" => v2_methods(
          id, seeds, source, holdout,
          run_status: run_status, status_app: status_app, status_method: status_method, status_mode: status_mode
        )
      }
    end
    { "schema_version" => 2, "provenance" => { "kind" => "executed" },
      "repetitions" => 2, "seeds" => seeds, "applications" => applications }
  end

  def v2_methods(application_id, seeds, source, holdout, run_status:, status_app:, status_method:, status_mode:)
    E::METHODS.to_h do |method|
      [method, E::MODES.to_h do |mode|
        if %w[model theorem].include?(method) && mode == "without_translation"
          [mode, { "status" => "not_applicable", "defects" => [], "mutants_killed" => 0, "mutants_total" => 0,
                   "false_positives" => 0, "unknown" => 0, "coverage" => nil, "extraction_accuracy" => nil }]
        else
          killed = if method == "normal"
            mode == "with_translation" ? %w[m1 m2 m3] : %w[m1 m2]
          elsif method == "pbt"
            mode == "with_translation" ? MUTANTS : MUTANTS.first(4)
          else
            []
          end
          total = %w[normal pbt].include?(method) ? MUTANTS.length : 0
          defects = if method == "normal"
            ["d1"]
          elsif method == "pbt" && mode == "with_translation"
            ["known_defect", "novel-defect"]
          elsif method == "pbt"
            ["d1", "d2"]
          else
            ["d1"]
          end
          coverage = method == "pbt" && mode == "with_translation" ? 0.75 : 0.5
          extraction = method == "pbt" && mode == "with_translation" ? 0.93 : 0.85
          override_status = run_status if application_id == status_app && method == status_method && mode == status_mode
          run_rows = seeds.map.with_index do |seed, index|
            {
              "seed" => seed,
              "status" => override_status || "passed",
              "defects" => defects,
              "killed_ids" => index.zero? ? killed : [],
              "mutants_total" => index.zero? ? total : 0,
              "coverage" => coverage,
              "extraction_accuracy" => extraction
            }
          end
          artifact = EvaluationFixture.artifact(
            root: @root,
            application: application_id,
            application_revision: "neutral-v1",
            method: method,
            mode: mode,
            seeds: seeds,
            mutants: MUTANTS,
            runs: run_rows,
            source: source,
            holdout: holdout.fetch("holdout"),
            tool_version: "tool-v1"
          )
          [mode, {
            "version" => "tool-v1",
            "artifact" => artifact,
            "runs" => EvaluationFixture.declared_runs(EvaluationFixture.normalized_runs(artifact, mutants: MUTANTS))
          }]
        end
      end]
    end
  end

  def minimal_layers(directory)
    A::REQUIRED_LAYERS.keys.to_h do |layer|
      artifact = File.join(directory, "layer.txt")
      File.write(artifact, layer) unless File.file?(artifact)
      [layer, { "role" => layer, "trust" => "tested", "artifacts" => ["layer.txt"] }]
    end
  end

  def minimal_dual_spec(directory)
    File.write(File.join(directory, "artifact.rb"), "puts :ok\n") unless File.file?(File.join(directory, "artifact.rb"))
    File.write(File.join(directory, "harness.rb"), "puts '{\"results\":[]}'\n") unless File.file?(File.join(directory, "harness.rb"))
    hash = ->(name) { Digest::SHA256.file(File.join(directory, name)).hexdigest }
    {
      "schema_version" => 1,
      "spec_id" => "minimal",
      "claim" => { "id" => "minimal", "property" => "value", "scope" => "unit" },
      "paths" => {
        "compiler_free" => {
          "artifact" => "artifact.rb", "sha256" => hash.call("artifact.rb"),
          "harness" => "harness.rb", "harness_sha256" => hash.call("harness.rb")
        },
        "compiler_backed" => {
          "artifact" => "artifact.rb", "sha256" => hash.call("artifact.rb"),
          "harness" => "harness.rb", "harness_sha256" => hash.call("harness.rb")
        }
      },
      "vectors" => [
        { "id" => "v1", "method" => "m", "args" => [1], "expected" => 1,
          "lean_expr" => "f 1", "expected_lean" => "1" },
        { "id" => "pre1", "method" => "m", "args" => [-1],
          "precondition" => { "path" => "compiler_backed", "error" => "ArgumentError" } }
      ],
      "lean" => {
        "imports" => ["Demo"],
        "opens" => ["Demo"],
        "files" => ["artifact.rb"]
      },
      "guarantee_scope" => { "transformations" => [], "runtime" => [], "dependency_contracts" => [], "unsupported" => [] }
    }
  end
end
