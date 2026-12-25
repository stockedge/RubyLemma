# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require_relative "../lib/rails_formal/evaluation_matrix"
require_relative "support/evaluation_fixture"

# #62 R1-R5 regressions. Negative cases bind to structured artifacts; the
# positive case executes a neutral Ruby fixture per seed and per mutant, runs a
# real Z3 check and a real Lean theorem, then compares the matrix aggregate with
# an independent aggregation over the raw artifact files.
class EvaluationMatrixR1R5Test < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  E = RailsFormal::EvaluationMatrix
  MUTANTS = %w[m1 m2 m3 m4 m5].freeze
  STRICT = File.join(ROOT, "test/fixtures/evaluation/strict")
  SOURCE = {
    "kind" => "neutral_fixture",
    "name" => "strict/calculator.rb",
    "path" => "test/fixtures/evaluation/strict/calculator.rb",
    "sha256" => Digest::SHA256.file(File.join(STRICT, "calculator.rb")).hexdigest
  }.freeze
  STRICT_SUBJECT_SYMBOLS = {
    "default" => ["StrictCalculator"],
    "model" => %w[strict_total mutant_add_total],
    "theorem" => %w[strictTotal mutantAddTotal]
  }.freeze

  def setup
    @root = EvaluationFixture.root
    @holdout = EvaluationFixture.holdout_bundle(
      root: @root,
      id: "strict",
      prefix: "strict",
      holdout_vectors: [{ "id" => "h1", "args" => [2, 3], "expected" => 6 }],
      train_vectors: [{ "id" => "t1", "args" => [1, 1], "expected" => 1 }]
    )
  end

  def teardown
    EvaluationFixture.cleanup
  end

  def test_r1_unrelated_readme_and_handwritten_json_are_rejected
    readme = { "path" => "ISSUE_RESOLUTION_GOAL.md",
               "sha256" => Digest::SHA256.file(File.join(ROOT, "ISSUE_RESOLUTION_GOAL.md")).hexdigest }
    document = minimal_document
    document["applications"][0]["methods"]["normal"]["without_translation"]["artifact"] = readme
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    handwritten = File.join(@root, "handwritten.json")
    File.write(handwritten, JSON.pretty_generate({ "kind" => "rails_formal_execution_artifact", "application" => "strict-app" }))
    reference = { "path" => EvaluationFixture.relative(handwritten),
                  "sha256" => Digest::SHA256.file(handwritten).hexdigest }
    document = minimal_document
    document["applications"][0]["methods"]["normal"]["without_translation"]["artifact"] = reference
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }
  end

  def test_r1_fictional_runs_and_reused_artifacts_are_rejected
    document = minimal_document
    document["applications"][0]["methods"]["pbt"]["with_translation"]["runs"][0]["mutants_killed"] = 4
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = minimal_document
    reused = document["applications"][0]["methods"]["pbt"]["without_translation"]["artifact"]
    document["applications"][0]["methods"]["pbt"]["with_translation"]["artifact"] = reused
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }
  end

  def test_r1_artifact_tool_seed_source_and_holdout_bindings_are_checked
    document = minimal_document
    document["applications"][0]["methods"]["normal"]["without_translation"]["version"] = "different-tool"
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = minimal_document
    document["applications"][0]["source"]["sha256"] = "0" * 64
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = minimal_document
    document["seeds"] = [1, 3]
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }
  end

  def test_r2_aggregate_recomputation_rejects_counter_and_denominator_tampering
    document = minimal_document
    document["applications"][0]["methods"]["pbt"]["with_translation"]["runs"][0]["mutants_total"] = 4
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = rewrite_artifact(minimal_document, "pbt", "with_translation") do |payload|
      payload["runs"][0]["mutant_results"] = []
    end
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = rewrite_artifact(minimal_document, "pbt", "with_translation") do |payload|
      payload["runs"][0]["mutant_results"] << payload["runs"][0]["mutant_results"].first
    end
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = rewrite_artifact(minimal_document, "pbt", "with_translation") do |payload|
      payload["mutants"] = ["m1", "m1", "m2", "m3", "m4"]
    end
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = rewrite_artifact(minimal_document, "pbt", "with_translation") do |payload|
      payload["runs"][0]["false_positives"] = -1
    end
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = rewrite_artifact(minimal_document, "pbt", "with_translation") do |payload|
      payload["runs"][0]["failure_results"] = []
    end
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }
  end

  def test_r2_unknown_failed_not_run_timeout_unsupported_synthetic_never_count_as_detections
    %w[unknown failed not_run timeout unsupported synthetic].each do |status|
      document = minimal_document(status: status, status_method: "pbt", status_mode: "with_translation")
      report = E.evaluate(document, root: ROOT)
      assert_equal "incomplete", report.fetch("status"), status
      cell = report.dig("applications", 0, "methods", "pbt", "modes", "with_translation")
      assert_equal false, cell.fetch("counted"), status
      assert_empty cell.fetch("defects"), status
      assert_nil report.dig("applications", 0, "incremental_defects", "pbt", "with_translation"), status
      assert_equal 0, report.dig("summary", "methods", "pbt", "with_translation", "defects"), status
    end
  end

  def test_r2_all_skipped_mutants_and_empty_denominator_do_not_count_as_detections
    document = rewrite_artifact(minimal_document, "pbt", "with_translation") do |payload|
      run = payload["runs"][0]
      run["mutant_results"] = payload.fetch("mutants").map { |id| { "id" => id, "outcome" => "skipped" } }
      run["mutants_killed"] = 0
      run["unknown"] = payload.fetch("mutants").length
      run["defects"] = []
      run["failure_results"] = []
    end
    sync_declared!(document, "pbt", "with_translation")
    report = E.evaluate(document, root: ROOT)
    cell = report.dig("applications", 0, "methods", "pbt", "modes", "with_translation")
    assert_equal false, cell.fetch("counted")
    assert_empty cell.fetch("defects")
    assert_equal 5, cell.fetch("unknown")
    assert_equal "incomplete", report.fetch("status")

    document = rewrite_artifact(minimal_document, "pbt", "with_translation") do |payload|
      run = payload["runs"].first
      run["mutant_results"] = []
      run["mutants_killed"] = 0
      run["mutants_total"] = 0
      run["unknown"] = 0
      run["defects"] = []
      run["failure_results"] = []
    end
    sync_declared!(document, "pbt", "with_translation")
    report = E.evaluate(document, root: ROOT)
    assert_nil report.dig("summary", "methods", "pbt", "with_translation", "mutation_score")
    assert_equal 0, report.dig("summary", "methods", "pbt", "with_translation", "mutants_total")
  end

  def test_r3_holdout_train_provenance_and_leakage_are_checked
    document = minimal_document
    document["applications"][0]["holdout_provenance"] = "independent holdout string"
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = minimal_document
    document["applications"][0]["train"] = document["applications"][0]["holdout_provenance"].merge("split" => "train", "kind" => "independent_train")
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = minimal_document
    document["applications"][0].delete("train")
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }

    document = minimal_document(known_counterexamples_only: true)
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }
  end

  def test_r3_failed_baseline_is_not_comparable_not_zero
    document = minimal_document(status: "failed", status_method: "normal", status_mode: "without_translation")
    report = E.evaluate(document, root: ROOT)
    application = report.fetch("applications").first
    assert_equal "not_comparable", application.fetch("comparison").fetch("status")
    assert_nil application.dig("incremental_defects", "pbt", "with_translation")
    assert_nil application.dig("incremental_defects", "normal", "with_translation")
    assert_equal 1, report.dig("summary", "methods", "pbt", "with_translation", "applications_counted")
    assert_equal "incomplete", report.fetch("status")
  end

  def test_r1_unrelated_model_and_theorem_scripts_are_rejected
    unrelated_lean = File.join(@root, "unrelated.lean")
    File.write(unrelated_lean, "theorem unrelated_zero (n : Nat) : n * 0 = 0 := by simp\n")
    document = real_execution_document
    payload = JSON.parse(File.read(File.expand_path(document["applications"][0]["methods"]["theorem"]["with_translation"]["artifact"]["path"], ROOT)))
    payload["argv"] = ["lake", "env", "lean", EvaluationFixture.relative(unrelated_lean)]
    payload.delete("result_sha256")
    payload["result_sha256"] = E.canonical_sha256(payload)
    bad_path = File.join(@root, "bad-theorem-artifact.json")
    EvaluationFixture.write_json(bad_path, payload)
    document["applications"][0]["methods"]["theorem"]["with_translation"]["artifact"] = {
      "path" => EvaluationFixture.relative(bad_path),
      "sha256" => Digest::SHA256.file(bad_path).hexdigest
    }
    assert_raises(E::InvalidEvaluation) { E.evaluate(document, root: ROOT) }
  end

  def test_r4_real_ruby_z3_lean_execution_and_independent_aggregate_oracle
    document = real_execution_document
    report = E.evaluate(document, root: ROOT)
    application = report.fetch("applications").first
    assert_equal "valid", application.fetch("status"), application.inspect
    assert_equal "incomplete", report.fetch("status")
    assert_equal 2, application.dig("methods", "normal", "modes", "without_translation", "runs_validated")
    assert_equal "passed", application.dig("methods", "normal", "modes", "without_translation", "status")
    assert_equal "passed", application.dig("methods", "model", "modes", "with_translation", "status")
    assert_equal "passed", application.dig("methods", "theorem", "modes", "with_translation", "status")
    assert_equal 1, application.dig("methods", "pbt", "modes", "with_translation", "mutants_killed")
    assert_equal 1, application.dig("methods", "pbt", "modes", "with_translation", "mutants_total")
    assert_equal 1, application.dig("methods", "model", "modes", "with_translation", "mutants_killed")
    assert_equal 1, application.dig("methods", "theorem", "modes", "with_translation", "mutants_killed")

    oracle = independent_aggregate(document)
    %w[normal pbt model theorem].each do |method|
      %w[without_translation with_translation].each do |mode|
        cell = report.dig("summary", "methods", method, mode)
        expected = oracle[[method, mode]]
        if expected
          assert_equal expected.fetch("defects"), cell.fetch("defects"), "#{method}/#{mode} defects"
          assert_equal expected.fetch("mutants_killed"), cell.fetch("mutants_killed"), "#{method}/#{mode} killed"
          assert_equal expected.fetch("mutants_total"), cell.fetch("mutants_total"), "#{method}/#{mode} total"
          assert_equal expected.fetch("runs"), cell.fetch("runs_validated"), "#{method}/#{mode} runs"
        else
          assert_equal 0, cell.fetch("runs_validated"), "#{method}/#{mode} not applicable"
        end
      end
    end
    assert_equal 6, report.dig("denominators", "validated_artifacts")
  end

  private

  def minimal_document(status: nil, status_method: nil, status_mode: nil, known_counterexamples_only: false)
    seeds = [1, 2]
    holdout = EvaluationFixture.holdout_bundle(
      root: @root, id: "strict-app", prefix: "strict-app",
      holdout_vectors: EvaluationFixture.default_vectors("sh", 2),
      train_vectors: EvaluationFixture.default_vectors("st", 2)
    )
    {
      "schema_version" => 2,
      "provenance" => { "kind" => "executed" },
      "repetitions" => 2,
      "seeds" => seeds,
      "applications" => [{
        "id" => "strict-app", "category" => "authorization", "version" => "strict-v1",
        "holdout" => true, "holdout_provenance" => holdout.fetch("holdout"), "train" => holdout.fetch("train"),
        "known_counterexamples_only" => known_counterexamples_only, "known_defects" => [],
        "source" => SOURCE.dup,
        "methods" => minimal_methods(seeds, holdout, status: status, status_method: status_method, status_mode: status_mode)
      }]
    }
  end

  def minimal_methods(seeds, holdout, status:, status_method:, status_mode:)
    E::METHODS.to_h do |method|
      [method, E::MODES.to_h do |mode|
        if %w[model theorem].include?(method) && mode == "without_translation"
          [mode, { "status" => "not_applicable", "defects" => [], "mutants_killed" => 0, "mutants_total" => 0,
                   "false_positives" => 0, "unknown" => 0, "coverage" => nil, "extraction_accuracy" => nil }]
        else
          killed = %w[normal pbt].include?(method) ? %w[m1 m2] : []
          total = %w[normal pbt].include?(method) ? MUTANTS.length : 0
          defects = method == "pbt" && mode == "with_translation" ? %w[d1 d2] : ["d1"]
          override = status if method == status_method && mode == status_mode
          rows = seeds.map.with_index do |seed, index|
            {
              "seed" => seed, "status" => override || "passed", "defects" => defects,
              "killed_ids" => index.zero? ? killed : [], "mutants_total" => index.zero? ? total : 0,
              "coverage" => 0.5, "extraction_accuracy" => 0.9
            }
          end
          artifact = EvaluationFixture.artifact(
            root: @root, application: "strict-app", application_revision: "strict-v1",
            method: method, mode: mode, seeds: seeds, mutants: MUTANTS, runs: rows,
            source: SOURCE, holdout: holdout.fetch("holdout"), tool_version: "tool-v1"
          )
          [mode, { "version" => "tool-v1", "artifact" => artifact,
                   "runs" => EvaluationFixture.declared_runs(EvaluationFixture.normalized_runs(artifact)) }]
        end
      end]
    end
  end

  def rewrite_artifact(document, method, mode)
    variant = document["applications"][0]["methods"][method][mode]
    absolute = File.expand_path(variant["artifact"]["path"], ROOT)
    payload = JSON.parse(File.read(absolute))
    yield payload
    payload["result_sha256"] = E.canonical_sha256(payload.reject { |key, _value| key == "result_sha256" })
    EvaluationFixture.write_json(absolute, payload)
    variant["artifact"]["sha256"] = EvaluationFixture.file_sha(absolute)
    document
  end

  def sync_declared!(document, method, mode)
    variant = document["applications"][0]["methods"][method][mode]
    payload = JSON.parse(File.read(File.expand_path(variant["artifact"].fetch("path"), ROOT)))
    variant["runs"] = EvaluationFixture.declared_runs(payload.fetch("runs"))
    document
  end

  def real_execution_document
    seeds = [11, 12]
    vectors = {
      11 => [{ "id" => "n1", "args" => [2, 3], "expected" => 6 }, { "id" => "n2", "args" => [0, 5], "expected" => 0 }],
      12 => [{ "id" => "n3", "args" => [4, 1], "expected" => 4 }, { "id" => "n4", "args" => [3, 3], "expected" => 9 }]
    }
    holdout = EvaluationFixture.holdout_bundle(
      root: @root, id: "real", prefix: "real",
      holdout_vectors: vectors.fetch(11), train_vectors: [{ "id" => "t1", "args" => [1, 1], "expected" => 1 }]
    )
    mutant_source = File.join(@root, "calculator_mutant.rb")
    File.write(mutant_source, File.read(File.join(STRICT, "calculator.rb")).sub("unit * quantity", "unit + quantity"))
    methods = E::METHODS.to_h do |method|
      [method, E::MODES.to_h do |mode|
        if %w[model theorem].include?(method) && mode == "without_translation"
          [mode, { "status" => "not_applicable", "defects" => [], "mutants_killed" => 0, "mutants_total" => 0,
                   "false_positives" => 0, "unknown" => 0, "coverage" => nil, "extraction_accuracy" => nil }]
        else
          rows = seeds.map.with_index do |seed, index|
            run_real_variant(method, mode, seed, index, vectors.fetch(seed), mutant_source)
          end
          real_source = SOURCE.merge("subject_symbols" => STRICT_SUBJECT_SYMBOLS)
          artifact = EvaluationFixture.artifact(
            root: @root, application: "real-app", application_revision: "strict-v1",
            method: method, mode: mode, seeds: seeds, mutants: ["calc-m1"], runs: rows,
            source: real_source, holdout: holdout.fetch("holdout"), tool_version: "tool-v1",
            argv: method_argv(method)
          )
          [mode, { "version" => "tool-v1", "artifact" => artifact,
                   "runs" => EvaluationFixture.declared_runs(EvaluationFixture.normalized_runs(artifact)) }]
        end
      end]
    end
    {
      "schema_version" => 2,
      "provenance" => { "kind" => "executed" },
      "repetitions" => 2,
      "seeds" => seeds,
      "applications" => [{
        "id" => "real-app", "category" => "authorization", "version" => "strict-v1",
        "holdout" => true, "holdout_provenance" => holdout.fetch("holdout"), "train" => holdout.fetch("train"),
        "known_counterexamples_only" => false, "known_defects" => [],
        "source" => SOURCE.merge("subject_symbols" => STRICT_SUBJECT_SYMBOLS),
        "methods" => methods
      }]
    }
  end

  def run_real_variant(method, mode, seed, index, vectors, mutant_source)
    if method == "model"
      output, status = run_command([z3_bin, "-smt2", File.join(STRICT, "model.smt2")])
      verdicts = output.lines.map(&:strip).select { |line| %w[sat unsat unknown].include?(line) }
      passed = status.success? && verdicts == %w[unsat sat]
      killed = passed && index.zero? ? ["calc-m1"] : []
      return {
        "seed" => seed, "status" => passed ? "passed" : "failed", "defects" => [],
        "killed_ids" => killed, "mutants_total" => index.zero? ? 1 : 0,
        "coverage" => nil, "extraction_accuracy" => 1.0,
        "stdout_sha256" => Digest::SHA256.hexdigest(output), "exit_status" => status.exitstatus
      }
    end
    if method == "theorem"
      output, status = run_command(["lake", "env", "lean", File.join(STRICT, "theorem.lean")])
      passed = status.success?
      killed = passed && index.zero? ? ["calc-m1"] : []
      return {
        "seed" => seed, "status" => passed ? "passed" : "failed", "defects" => [],
        "killed_ids" => killed, "mutants_total" => index.zero? ? 1 : 0,
        "coverage" => nil, "extraction_accuracy" => 1.0,
        "stdout_sha256" => Digest::SHA256.hexdigest(output), "exit_status" => status.exitstatus
      }
    end

    vectors_path = File.join(@root, "vectors-#{method}-#{mode}-#{seed}.json")
    EvaluationFixture.write_json(vectors_path, { "vectors" => vectors })
    output, status = run_command([RbConfig.ruby, File.join(STRICT, "runner.rb"),
                                  File.join(STRICT, "calculator.rb"), "StrictCalculator", "total",
                                  vectors_path, seed.to_s])
    parsed = JSON.parse(output)
    killed = if index.zero?
      mutant_output, = run_command([RbConfig.ruby, File.join(STRICT, "runner.rb"),
                                    mutant_source, "StrictCalculator", "total", vectors_path, seed.to_s])
      !JSON.parse(mutant_output).fetch("failures").empty?
    else
      false
    end
    {
      "seed" => seed,
      "status" => status.success? && parsed.fetch("failures").empty? ? "passed" : "failed",
      "defects" => parsed.fetch("failures").map { |failure| failure.fetch("id") },
      "killed_ids" => killed && index.zero? ? ["calc-m1"] : [],
      "mutants_total" => index.zero? ? 1 : 0,
      "coverage" => parsed["coverage"],
      "extraction_accuracy" => 1.0,
      "stdout_sha256" => Digest::SHA256.hexdigest(output),
      "exit_status" => status.exitstatus
    }
  end

  def zero_mutant_run(seed, status, output, process_status)
    {
      "seed" => seed, "status" => status, "defects" => [],
      "killed_ids" => [], "mutants_total" => 0,
      "coverage" => nil, "extraction_accuracy" => 1.0,
      "stdout_sha256" => Digest::SHA256.hexdigest(output), "exit_status" => process_status.exitstatus
    }
  end

  def method_argv(method)
    case method
    when "model" then [z3_bin, "-smt2", "test/fixtures/evaluation/strict/model.smt2"]
    when "theorem" then ["lake", "env", "lean", "test/fixtures/evaluation/strict/theorem.lean"]
    else [RbConfig.ruby, "test/fixtures/evaluation/strict/runner.rb"]
    end
  end

  def run_command(argv)
    stdout, stderr, status = Open3.capture3(*argv, chdir: ROOT)
    [stdout, status, stderr]
  end

  def z3_bin
    ENV["Z3_BIN"].to_s.empty? ? "z3" : ENV["Z3_BIN"]
  end

  # Independent aggregation over raw artifact files. It does not call the
  # evaluation matrix's summary helpers.
  def independent_aggregate(document)
    rows = Hash.new { |hash, key| hash[key] = { "defects" => [], "mutants_killed" => 0, "mutants_total" => 0, "runs" => 0 } }
    document["applications"].each do |application|
      application.fetch("methods").each do |method, modes|
        modes.each do |mode, variant|
          next unless variant["artifact"]

          payload = JSON.parse(File.read(File.expand_path(variant["artifact"].fetch("path"), ROOT)))
          row = rows[[method, mode]]
          payload.fetch("runs").each do |run|
            row["defects"] |= run.fetch("defects")
            row["mutants_killed"] += run.fetch("mutants_killed")
            row["mutants_total"] += run.fetch("mutants_total")
            row["runs"] += 1
          end
        end
      end
    end
    rows.transform_values { |row| row.merge("defects" => row.fetch("defects").length) }
  end
end
