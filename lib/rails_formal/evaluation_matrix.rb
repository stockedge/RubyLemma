# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  # Neutral multi-application evaluation. It compares a baseline test method
  # with additions (PBT, model checking, theorem proving), with and without the
  # bidirectional translation, and refuses to count known counterexamples,
  # missing holdouts, timeouts, unsupported runs, or unknown results as
  # improvement.
  #
  # Schema 1 is the legacy aggregate shape. Schema 2 adds the translation axis,
  # repeated seeded runs, pinned neutral/OSS sources, coverage and semantic
  # extraction accuracy. A schema-2 report is only `valid` after execution: a
  # fixture matrix stays `synthetic` and can never be promoted by a summary line.
  module EvaluationMatrix
    class InvalidEvaluation < ArgumentError; end
    METHODS = %w[normal pbt model theorem].freeze
    MODES = %w[without_translation with_translation].freeze
    CATEGORIES = %w[authorization calculation approval sync billing concurrency].freeze
    STATUSES = %w[passed failed unknown not_run synthetic timeout unsupported not_applicable].freeze
    SOURCE_KINDS = %w[oss neutral_fixture].freeze
    MIN_REPETITIONS = 2
    ARTIFACT_SCHEMA_VERSION = 2
    ARTIFACT_KIND = "rails_formal_execution_artifact"
    HOLDOUT_KIND = "independent_holdout"
    TRAIN_KIND = "independent_train"
    MUTANT_OUTCOMES = %w[killed survived unknown skipped error timeout not_run false_positive].freeze

    module_function

    def evaluate(document, root: Dir.pwd)
      raise InvalidEvaluation, "evaluation document must be an object" unless document.is_a?(Hash)

      document["schema_version"].to_i >= 2 ? evaluate_v2(document, root: root) : evaluate_legacy(document, root: root)
    end

    # ---------------------------------------------------------------- schema 1

    def evaluate_legacy(document, root:)
      applications = document.fetch("applications")
      raise InvalidEvaluation, "applications must be a nonempty array" unless applications.is_a?(Array) && !applications.empty?
      seeds = Array(document["seeds"])
      raise InvalidEvaluation, "at least one recorded seed is required" unless !seeds.empty?
      raise InvalidEvaluation, "seeds must be unique Integers" unless seeds.all? { |seed| seed.is_a?(Integer) } && seeds.uniq.length == seeds.length

      provenance = document["provenance"]
      executed = provenance.is_a?(Hash) && provenance["kind"] == "executed"
      seen_artifacts = {}
      rows = applications.map do |application|
        evaluate_application(application, executed: executed, root: root, seeds: seeds, seen_artifacts: seen_artifacts)
      end
      {
        "schema_version" => 1,
        "kind" => "rails_formal_evaluation_matrix",
        "provenance" => provenance,
        "applications" => rows,
        "methods" => METHODS,
        "summary" => summarize(rows),
        "denominators" => {
          "applications_total" => rows.length,
          "applications_counted" => rows.count { |row| row.fetch("status") == "valid" },
          "recorded_seeds" => seeds,
          "expected_seed_runs" => seeds.length,
          "validated_artifacts" => rows.sum { |row| row.fetch("methods").values.count { |method| method["artifact"] } }
        },
        "status" => if !executed
          "synthetic"
        elsif rows.all? { |row| row.fetch("status") == "valid" }
          "valid"
        else
          "incomplete"
        end,
        "limitations" => legacy_limitations
      }
    end

    def evaluate_application(application, executed:, root:, seeds:, seen_artifacts:)
      %w[id version holdout methods].each do |key|
        raise InvalidEvaluation, "application is missing #{key}" unless application.key?(key)
      end
      raise InvalidEvaluation, "application #{application['id']} has no holdout" unless application["holdout"] == true
      raise InvalidEvaluation, "known-counterexample-only evaluation is not accepted" if application["known_counterexamples_only"] == true

      id = application.fetch("id")
      version = application.fetch("version")
      holdout = holdout_binding(application, executed: executed, root: root, label: id)
      methods = application.fetch("methods")
      raise InvalidEvaluation, "application #{id} must record all four methods" unless METHODS.all? { |method| methods.key?(method) }

      rows = METHODS.to_h do |method|
        result = methods.fetch(method)
        raise InvalidEvaluation, "application #{id} method #{method} must be an object" unless result.is_a?(Hash)

        status = result.fetch("status", "unknown")
        unless %w[passed failed unknown not_run synthetic].include?(status)
          raise InvalidEvaluation, "method #{method} has unknown status #{status.inspect}"
        end
        counters = %w[mutants_killed mutants_total false_positives unknown].to_h do |key|
          value = result[key]
          raise InvalidEvaluation, "method #{method} is missing #{key}" unless value.is_a?(Integer) && value >= 0

          [key, value]
        end
        validate_counter_relations!(counters, "method #{method}")

        derived = counters.merge("status" => status, "defects" => Array(result["defects"]),
                                 "coverage" => result["coverage"], "extraction_accuracy" => result["extraction_accuracy"])
        if executed
          raise InvalidEvaluation, "method #{method} has no tool version" if result["version"].to_s.strip.empty?
          raise InvalidEvaluation, "method #{method} has no recorded seed" unless result["seed"].is_a?(Integer)
          raise InvalidEvaluation, "method #{method} seed is not in the recorded seeds" unless seeds.include?(result["seed"])

          artifact = load_execution_artifact!(
            result["artifact"],
            root: root,
            expected: {
              "application" => id,
              "application_revision" => version,
              "method" => method,
              "mode" => "aggregate",
              "seeds" => [result["seed"]],
              "version" => result["version"],
              "source" => application["source"],
              "holdout" => holdout
            },
            seen_artifacts: seen_artifacts,
            label: "#{id}/#{method}"
          )
          derived = derive_variant_runs!(artifact, label: "#{id}/#{method}", expected_seeds: [result["seed"]],
                                         method: method)
          %w[status mutants_killed mutants_total false_positives unknown defects coverage extraction_accuracy].each do |key|
            declared = key == "defects" ? Array(result["defects"]) : result.key?(key) ? result[key] : derived[key]
            actual = derived[key]
            raise InvalidEvaluation, "#{id}/#{method}: declared #{key} contradicts the bound artifact" unless declared == actual
          end
          if result.key?("coverage") && result["coverage"] != derived["coverage"]
            raise InvalidEvaluation, "#{id}/#{method}: declared coverage contradicts the bound artifact"
          end
          if result.key?("extraction_accuracy") && result["extraction_accuracy"] != derived["extraction_accuracy"]
            raise InvalidEvaluation, "#{id}/#{method}: declared extraction_accuracy contradicts the bound artifact"
          end
        end
        counted = executed && derived.fetch("status") == "passed" && derived.fetch("unknown").zero? && holdout.fetch("verified")
        [method, {
          "status" => derived.fetch("status"),
          "counted" => counted,
          "defects" => counted ? derived.fetch("defects") : [],
          "mutants_killed" => derived.fetch("mutants_killed"),
          "mutants_total" => derived.fetch("mutants_total"),
          "false_positives" => derived.fetch("false_positives"),
          "unknown" => derived.fetch("unknown"),
          "version" => result["version"],
          "seed" => result["seed"],
          "artifact" => result["artifact"],
          "artifact_binding" => executed ? derived["artifact_binding"] : nil,
          "coverage" => derived["coverage"],
          "extraction_accuracy" => derived["extraction_accuracy"]
        }]
      end
      base = rows.fetch("normal").fetch("defects")
      comparable = executed && rows.fetch("normal").fetch("counted")
      added = METHODS.drop(1).to_h do |method|
        [method, comparable && rows.fetch(method).fetch("counted") ? rows.fetch(method).fetch("defects") - base : nil]
      end
      valid = executed && holdout.fetch("verified") && comparable && rows.values.all? { |row| row.fetch("counted") }
      {
        "id" => id,
        "version" => version,
        "holdout" => application.fetch("holdout"),
        "holdout_binding" => holdout,
        "methods" => rows,
        "incremental_defects" => added,
        "comparison" => {
          "status" => comparable ? "comparable" : "not_comparable",
          "baseline" => "normal",
          "reason" => comparable ? nil : "the normal baseline is not a passed, complete execution"
        },
        "status" => if !executed
          "synthetic"
        elsif valid
          "valid"
        else
          "incomplete"
        end
      }
    end

    # ---------------------------------------------------------------- schema 2

    def evaluate_v2(document, root:)
      applications = document["applications"]
      raise InvalidEvaluation, "applications must be a nonempty array" unless applications.is_a?(Array) && !applications.empty?

      provenance = document["provenance"]
      executed = provenance.is_a?(Hash) && provenance["kind"] == "executed"
      seeds = Array(document["seeds"])
      repetitions = document["repetitions"]
      validate_repetitions!(seeds, repetitions, executed)

      seen_artifacts = {}
      rows = applications.map do |application|
        evaluate_application_v2(application, executed: executed, seeds: seeds, repetitions: repetitions, root: root,
                                seen_artifacts: seen_artifacts)
      end
      present_categories = rows.map { |row| row.fetch("category") }.uniq
      missing_categories = CATEGORIES - present_categories
      all_valid = rows.all? { |row| row.fetch("status") == "valid" }
      status = if !executed
        "synthetic"
      elsif all_valid && missing_categories.empty?
        "valid"
      else
        "incomplete"
      end
      count_cells = METHODS.length * MODES.length
      {
        "schema_version" => 2,
        "kind" => "rails_formal_evaluation_matrix",
        "provenance" => provenance,
        "applications" => rows,
        "methods" => METHODS,
        "modes" => MODES,
        "categories" => {
          "required" => CATEGORIES,
          "present" => present_categories,
          "missing" => missing_categories,
          "complete" => missing_categories.empty?
        },
        "recorded" => {
          "repetitions" => repetitions,
          "seeds" => seeds,
          "versions" => rows.flat_map { |row| row.dig("methods").values.flat_map { |method| method.dig("modes").values.map { |mode| mode["version"] } } }.compact.uniq,
          "source_revisions" => rows.map { |row| [row.fetch("id"), row.dig("source", "revision") || row.dig("source", "sha256"), row.dig("source", "kind")] }
        },
        "summary" => summarize_v2(rows),
        "denominators" => {
          "applications_total" => rows.length,
          "applications_valid" => rows.count { |row| row.fetch("status") == "valid" },
          "applications_comparable" => rows.count { |row| row.dig("comparison", "status") == "comparable" },
          "cells_total" => rows.length * count_cells,
          "cells_counted" => rows.sum { |row| row.fetch("methods").values.flat_map { |method| method.fetch("modes").values }.count { |mode| mode.fetch("counted") } },
          "recorded_seeds" => seeds,
          "expected_seed_runs_per_cell" => seeds.length,
          "validated_artifacts" => rows.sum { |row| row.fetch("methods").values.flat_map { |method| method.fetch("modes").values }.count { |mode| mode["artifact"] } }
        },
        "claims" => {
          "general_success" => false,
          "scope" => "Only the recorded applications, holdouts, seeds, and tool versions in this report are described.",
          "known_counterexample_only" => known_counterexample_only?(rows)
        },
        "status" => status,
        "limitations" => v2_limitations
      }
    end

    def validate_repetitions!(seeds, repetitions, executed)
      if seeds.empty?
        raise InvalidEvaluation, "at least one recorded seed is required"
      end
      unless seeds.all? { |seed| seed.is_a?(Integer) }
        raise InvalidEvaluation, "every seed must be an Integer"
      end
      raise InvalidEvaluation, "seeds must be unique" unless seeds.uniq.length == seeds.length
      if executed
        unless repetitions.is_a?(Integer) && repetitions >= MIN_REPETITIONS
          raise InvalidEvaluation, "executed evaluations need at least #{MIN_REPETITIONS} repetitions"
        end
        unless seeds.length == repetitions
          raise InvalidEvaluation, "recorded seeds (#{seeds.length}) must match repetitions (#{repetitions})"
        end
      elsif !repetitions.nil? && (!repetitions.is_a?(Integer) || repetitions.negative?)
        raise InvalidEvaluation, "repetitions must be a non-negative Integer"
      end
    end

    def evaluate_application_v2(application, executed:, seeds:, repetitions:, root:, seen_artifacts:)
      %w[id category version holdout source methods].each do |key|
        raise InvalidEvaluation, "application is missing #{key}" unless application.key?(key)
      end
      id = application.fetch("id")
      category = application.fetch("category")
      unless CATEGORIES.include?(category)
        raise InvalidEvaluation, "application #{id} has unknown category #{category.inspect}"
      end
      raise InvalidEvaluation, "application #{id} has no independent holdout" unless application["holdout"] == true
      raise InvalidEvaluation, "known-counterexample-only evaluation is not accepted" if application["known_counterexamples_only"] == true
      known_defects = Array(application["known_defects"])
      source = source_status(application.fetch("source"), executed: executed, root: root)
      holdout = holdout_binding(application, executed: executed, root: root, label: id)

      methods = application.fetch("methods")
      raise InvalidEvaluation, "application #{id} must record all four methods" unless METHODS.all? { |method| methods.key?(method) }

      rows = METHODS.to_h do |method|
        payload = methods.fetch(method)
        raise InvalidEvaluation, "application #{id} method #{method} must be an object" unless payload.is_a?(Hash)

        modes = MODES.to_h do |mode|
          raise InvalidEvaluation, "application #{id} method #{method} is missing #{mode}" unless payload.key?(mode)

          [mode, evaluate_variant_v2(
            payload.fetch(mode),
            application_id: id,
            application_version: application.fetch("version"),
            method: method,
            mode: mode,
            executed: executed,
            seeds: seeds,
            repetitions: repetitions,
            known_defects: known_defects,
            root: root,
            source: source,
            holdout: holdout,
            seen_artifacts: seen_artifacts
          )]
        end
        [method, {
          "modes" => modes,
          "counted_modes" => modes.values.count { |value| value.fetch("counted") },
          "not_applicable_modes" => modes.values.count { |value| value.fetch("status") == "not_applicable" }
        }]
      end

      mutant_sets = rows.values.flat_map { |row| row.fetch("modes").values }.filter_map { |value| value["mutant_ids"] }.uniq
      if mutant_sets.length > 1
        raise InvalidEvaluation, "application #{id} uses different mutant sets across methods or modes"
      end
      baseline = rows.fetch("normal").fetch("modes").fetch("without_translation")
      comparable = executed && baseline.fetch("counted")
      incremental = METHODS.to_h do |method|
        [method, MODES.to_h do |mode|
          cell = rows.fetch(method).fetch("modes").fetch(mode)
          [mode, comparable && cell.fetch("counted") ? cell.fetch("defects") - baseline.fetch("defects") : nil]
        end]
      end
      applicable = rows.values.flat_map { |row| row.fetch("modes").values }.reject { |value| value.fetch("status") == "not_applicable" }
      valid = executed &&
              holdout.fetch("verified") &&
              comparable &&
              !applicable.empty? &&
              applicable.all? { |value| value.fetch("counted") } &&
              rows.values.all? { |row| row.fetch("counted_modes").positive? } &&
              source.fetch("pin_verified")
      {
        "id" => id,
        "category" => category,
        "version" => application.fetch("version"),
        "holdout" => true,
        "holdout_provenance" => application["holdout_provenance"],
        "holdout_binding" => holdout,
        "train_binding" => holdout["train"],
        "source" => source,
        "methods" => rows,
        "incremental_defects" => incremental,
        "comparison" => {
          "status" => comparable ? "comparable" : "not_comparable",
          "baseline" => "normal/without_translation",
          "reason" => comparable ? nil : "the normal/without_translation baseline is not a passed, complete execution"
        },
        "known_defects" => known_defects,
        "novel_defect_count" => rows.values.flat_map { |row| row.fetch("modes").values }.sum { |value| value.fetch("novel_defects").length },
        "status" => if !executed
          "synthetic"
        elsif valid
          "valid"
        else
          "incomplete"
        end
      }
    end

    def source_status(source, executed:, root:)
      raise InvalidEvaluation, "application source must be an object" unless source.is_a?(Hash)

      kind = source.fetch("kind", nil)
      unless SOURCE_KINDS.include?(kind)
        raise InvalidEvaluation, "source kind must be one of #{SOURCE_KINDS.join(', ')}, got #{kind.inspect}"
      end
      name = source["name"].to_s
      raise InvalidEvaluation, "source name is required" if name.strip.empty?

      status = { "kind" => kind, "name" => name, "pin_verified" => false }
      if kind == "oss"
        revision = source["revision"].to_s
        unless revision.match?(/\A[0-9a-f]{7,40}\z/i)
          raise InvalidEvaluation, "OSS source #{name} needs a pinned 7-40 hex revision, got #{revision.inspect}"
        end
        status["revision"] = revision
        status["remote_checkout_verified"] = false
        status["pin_verified"] = true
      else
        path = source["path"].to_s
        digest = source["sha256"].to_s
        raise InvalidEvaluation, "neutral source #{name} needs a path and sha256" if path.empty? || digest.empty?
        unless digest.match?(/\A[0-9a-f]{64}\z/)
          raise InvalidEvaluation, "neutral source #{name} has an invalid sha256"
        end
        artifact = { "path" => path, "sha256" => digest }
        if executed && !artifact_valid?(artifact, root)
          raise InvalidEvaluation, "neutral source #{name} is missing or stale: #{path}"
        end
        status.merge!("path" => path, "sha256" => digest, "pin_verified" => artifact_valid?(artifact, root))
        if !executed && !artifact_valid?(artifact, root)
          status["pin_verified"] = false
          status["note"] = "fixture pin does not resolve in this checkout"
        end
      end
      status
    end

    def evaluate_variant_v2(raw, application_id:, application_version:, method:, mode:, executed:, seeds:, repetitions:, known_defects:, root:, source:, holdout:, seen_artifacts:)
      label = "#{application_id}/#{method}/#{mode}"
      raise InvalidEvaluation, "#{label} must be an object" unless raw.is_a?(Hash)

      if executed && raw.fetch("status", "unknown") == "not_applicable"
        return {
          "status" => "not_applicable",
          "counted" => false,
          "defects" => [],
          "novel_defects" => [],
          "mutants_killed" => 0,
          "mutants_total" => 0,
          "mutation_score" => nil,
          "false_positives" => 0,
          "unknown" => 0,
          "coverage" => nil,
          "extraction_accuracy" => nil,
          "version" => raw["version"],
          "seeds" => [],
          "artifact" => nil,
          "artifact_binding" => nil,
          "mutant_ids" => nil,
          "runs_recorded" => 0,
          "runs_validated" => 0
        }
      end

      runs = raw["runs"]
      derived = if runs
        raise InvalidEvaluation, "#{label} runs must be an array" unless runs.is_a?(Array)
        if executed && raw.fetch("status", "unknown") != "not_applicable"
          artifact = load_execution_artifact!(
            raw["artifact"],
            root: root,
            expected: {
              "application" => application_id,
              "application_revision" => application_version,
              "method" => method,
              "mode" => mode,
              "seeds" => seeds,
              "version" => raw["version"],
              "source" => source,
              "holdout" => holdout
            },
            seen_artifacts: seen_artifacts,
            label: label
          )
          bound = derive_variant_runs!(artifact, label: label, expected_seeds: seeds, method: method)
          compare_declared_runs!(runs, bound, label)
          bound
        else
          aggregate_runs(runs, seeds: seeds, repetitions: repetitions, label: label)
        end
      else
        if executed && raw.fetch("status", "unknown") != "not_applicable"
          raise InvalidEvaluation, "#{label} needs one recorded run per repetition"
        end
        status = raw.fetch("status", "unknown")
        validate_status!(status, label)
        validate_counters!(raw, label)
        {
          "status" => status,
          "defects" => Array(raw["defects"]),
          "mutants_killed" => raw.fetch("mutants_killed"),
          "mutants_total" => raw.fetch("mutants_total"),
          "false_positives" => raw.fetch("false_positives"),
          "unknown" => raw.fetch("unknown"),
          "coverage" => raw["coverage"],
          "extraction_accuracy" => raw["extraction_accuracy"],
          "mutant_ids" => nil,
          "runs_validated" => 0
        }
      end
      validate_status!(derived.fetch("status"), label)
      validate_metric!(derived["coverage"], "coverage", label)
      validate_metric!(derived["extraction_accuracy"], "extraction_accuracy", label)
      bad_defects = derived.fetch("defects").reject { |defect| defect.is_a?(String) && !defect.strip.empty? }
      raise InvalidEvaluation, "#{label} defects must be nonempty strings" unless bad_defects.empty?
      raise InvalidEvaluation, "#{label} defects must be unique" unless derived.fetch("defects").uniq.length == derived.fetch("defects").length

      counted = executed && derived.fetch("status") == "passed" && derived.fetch("unknown").zero? && holdout.fetch("verified")
      defects = counted ? derived.fetch("defects") : []
      {
        "status" => derived.fetch("status"),
        "counted" => counted,
        "defects" => defects,
        "novel_defects" => defects - known_defects,
        "mutants_killed" => derived.fetch("mutants_killed"),
        "mutants_total" => derived.fetch("mutants_total"),
        "mutation_score" => mutation_score(derived.fetch("mutants_killed"), derived.fetch("mutants_total")),
        "false_positives" => derived.fetch("false_positives"),
        "unknown" => derived.fetch("unknown"),
        "coverage" => derived["coverage"],
        "extraction_accuracy" => derived["extraction_accuracy"],
        "version" => raw["version"],
        "seeds" => runs ? runs.map { |run| run.fetch("seed") } : Array(raw["seed"]).compact,
        "artifact" => raw["artifact"],
        "artifact_binding" => derived["artifact_binding"],
        "mutant_ids" => derived["mutant_ids"],
        "runs_recorded" => runs ? runs.length : 0,
        "runs_validated" => derived.fetch("runs_validated", 0)
      }
    end

    def aggregate_runs(runs, seeds:, repetitions:, label:)
      raise InvalidEvaluation, "#{label} runs must be an array" unless runs.is_a?(Array) && !runs.empty?
      expected = repetitions || seeds.length
      unless runs.length == expected
        raise InvalidEvaluation, "#{label} recorded #{runs.length} runs but expected #{expected}"
      end
      recorded_seeds = runs.map { |run| run.fetch("seed", nil) }
      unless recorded_seeds == seeds
        raise InvalidEvaluation, "#{label} seeds #{recorded_seeds.inspect} do not match #{seeds.inspect}"
      end

      runs.each do |run|
        raise InvalidEvaluation, "#{label} run must be an object" unless run.is_a?(Hash)
        validate_status!(run.fetch("status", "unknown"), label)
        validate_counters!(run, label)
        validate_metric!(run["coverage"], "coverage", label)
        validate_metric!(run["extraction_accuracy"], "extraction_accuracy", label)
      end
      status = worst_status(runs.map { |run| run.fetch("status", "unknown") })
      {
        "status" => status,
        "defects" => runs.flat_map { |run| Array(run["defects"]) }.uniq,
        "mutants_killed" => runs.sum { |run| run.fetch("mutants_killed") },
        "mutants_total" => runs.sum { |run| run.fetch("mutants_total") },
        "false_positives" => runs.sum { |run| run.fetch("false_positives") },
        "unknown" => runs.sum { |run| run.fetch("unknown") },
        "coverage" => mean_metric(runs, "coverage"),
        "extraction_accuracy" => mean_metric(runs, "extraction_accuracy"),
        "mutant_ids" => nil,
        "runs_validated" => 0
      }
    end

    def holdout_binding(application, executed:, root:, label:)
      raw = application["holdout_provenance"]
      unless executed
        return { "status" => "synthetic", "verified" => false, "declared" => raw, "train" => nil }
      end
      unless raw.is_a?(Hash)
        raise InvalidEvaluation, "#{label}: holdout provenance must bind id/path/sha256/revision, not a string"
      end
      binding = artifact_binding_file(raw, root: root, label: "#{label}/holdout", kind: HOLDOUT_KIND, split: "holdout")
      train_raw = application["train"]
      unless train_raw.is_a?(Hash)
        raise InvalidEvaluation, "#{label}: training provenance must bind id/path/sha256/revision, not a string or omission"
      end
      train = artifact_binding_file(train_raw, root: root, label: "#{label}/train", kind: TRAIN_KIND, split: "train")
      if binding.fetch("path") == train.fetch("path") || binding.fetch("sha256") == train.fetch("sha256")
        raise InvalidEvaluation, "#{label}: holdout and training data are the same artifact"
      end
      overlap = binding.fetch("ids") & train.fetch("ids")
      raise InvalidEvaluation, "#{label}: holdout and training IDs overlap: #{overlap.join(', ')}" unless overlap.empty?
      binding.merge("status" => "verified", "verified" => true, "train" => train)
    end

    def artifact_binding_file(raw, root:, label:, kind:, split:)
      %w[id path sha256 revision].each do |key|
        raise InvalidEvaluation, "#{label} is missing #{key}" unless raw[key].to_s.strip.length.positive?
      end
      raise InvalidEvaluation, "#{label} declares the wrong kind #{raw['kind'].inspect}" unless raw["kind"] == kind
      raise InvalidEvaluation, "#{label} declares the wrong split #{raw['split'].inspect}" unless raw["split"] == split
      raise InvalidEvaluation, "#{label} must declare independent: true" unless raw["independent"] == true
      digest = raw["sha256"].to_s
      raise InvalidEvaluation, "#{label} has an invalid sha256" unless digest.match?(/\A[0-9a-f]{64}\z/)
      artifact = { "path" => raw["path"], "sha256" => digest }
      raise InvalidEvaluation, "#{label} is missing or stale: #{raw['path']}" unless artifact_valid?(artifact, root)

      document = JSON.parse(File.binread(File.expand_path(raw.fetch("path"), root)))
      raise InvalidEvaluation, "#{label} content must be a JSON object" unless document.is_a?(Hash)

      ids = Array(document["ids"] || Array(document["vectors"]).map { |row| row.is_a?(Hash) ? row["id"] : nil }).compact
      raise InvalidEvaluation, "#{label} has duplicate vector IDs" unless ids.uniq.length == ids.length
      raise InvalidEvaluation, "#{label} vector IDs must be nonempty strings" unless ids.all? { |id| id.is_a?(String) && !id.strip.empty? }
      {
        "id" => raw["id"],
        "kind" => raw["kind"],
        "path" => raw["path"],
        "sha256" => digest,
        "revision" => raw["revision"],
        "split" => split,
        "independent" => true,
        "ids" => ids
      }
    end

    def load_execution_artifact!(reference, root:, expected:, seen_artifacts:, label:)
      unless artifact_valid?(reference, root)
        raise InvalidEvaluation, "#{label} has a missing or stale execution artifact"
      end
      absolute = File.expand_path(reference.fetch("path"), root)
      payload = begin
        JSON.parse(File.binread(absolute))
      rescue JSON::ParserError => error
        raise InvalidEvaluation, "#{label} artifact is not valid JSON: #{error.message}"
      end
      raise InvalidEvaluation, "#{label} artifact must be an object" unless payload.is_a?(Hash)
      unless payload["schema_version"] == ARTIFACT_SCHEMA_VERSION && payload["kind"] == ARTIFACT_KIND
        raise InvalidEvaluation, "#{label} artifact has an unsupported schema/kind; legacy self-declared artifacts are rejected"
      end
      recorded_digest = payload["result_sha256"].to_s
      unless recorded_digest.match?(/\A[0-9a-f]{64}\z/)
        raise InvalidEvaluation, "#{label} artifact has no result_sha256"
      end
      computed = canonical_sha256(payload.reject { |key, _value| key == "result_sha256" })
      raise InvalidEvaluation, "#{label} artifact result hash does not match its content" unless computed == recorded_digest

      %w[application application_revision method mode seeds tool argv source holdout mutants runs].each do |key|
        raise InvalidEvaluation, "#{label} artifact is missing #{key}" unless payload.key?(key)
      end
      raise InvalidEvaluation, "#{label} artifact application #{payload['application'].inspect} != #{expected['application'].inspect}" unless payload["application"] == expected["application"]
      unless payload["application_revision"] == expected["application_revision"]
        raise InvalidEvaluation, "#{label} artifact revision #{payload['application_revision'].inspect} != #{expected['application_revision'].inspect}"
      end
      raise InvalidEvaluation, "#{label} artifact method mismatch" unless payload["method"] == expected["method"]
      raise InvalidEvaluation, "#{label} artifact mode mismatch" unless payload["mode"] == expected["mode"]
      raise InvalidEvaluation, "#{label} artifact seeds mismatch" unless payload["seeds"] == expected["seeds"]
      tool = payload["tool"]
      unless tool.is_a?(Hash) && !tool["name"].to_s.strip.empty? && tool["version"].to_s.strip == expected["version"].to_s.strip
        raise InvalidEvaluation, "#{label} artifact tool version does not match the declared version"
      end
      argv = payload["argv"]
      unless argv.is_a?(Array) && !argv.empty? && argv.all? { |arg| arg.is_a?(String) }
        raise InvalidEvaluation, "#{label} artifact has no execution argv"
      end
      mutant_ids = artifact_mutants!(payload["mutants"], label)
      validate_artifact_source!(payload["source"], expected["source"], label)
      validate_artifact_holdout!(payload["holdout"], expected["holdout"], label)
      validate_artifact_subject!(argv, payload["source"], expected, root: root, label: label)

      key = [absolute, reference["sha256"]]
      if seen_artifacts.key?(key)
        raise InvalidEvaluation, "#{label} reuses an artifact already bound to #{seen_artifacts[key]}"
      end
      seen_artifacts[key] = label
      payload.merge(
        "_artifact_binding" => {
          "path" => reference["path"],
          "sha256" => reference["sha256"],
          "result_sha256" => recorded_digest,
          "argv" => argv,
          "tool" => tool,
          "mutant_ids" => mutant_ids
        }
      )
    end

    def artifact_mutants!(raw, label)
      rows = Array(raw)
      ids = rows.map { |row| row.is_a?(Hash) ? row["id"] : row }
      unless ids.all? { |id| id.is_a?(String) && !id.strip.empty? }
        raise InvalidEvaluation, "#{label} artifact mutant IDs must be nonempty strings"
      end
      raise InvalidEvaluation, "#{label} artifact has duplicate mutant IDs" unless ids.uniq.length == ids.length
      ids
    end

    def validate_artifact_source!(artifact_source, expected_source, label)
      raise InvalidEvaluation, "#{label} artifact has no source binding" unless artifact_source.is_a?(Hash)
      if expected_source.is_a?(Hash)
        kind = expected_source.fetch("kind")
        raise InvalidEvaluation, "#{label} artifact source kind mismatch" unless artifact_source["kind"] == kind
        if kind == "oss"
          unless artifact_source["revision"] == expected_source["revision"]
            raise InvalidEvaluation, "#{label} artifact OSS revision mismatch"
          end
        else
          expected_path = expected_source["path"] || expected_source["name"]
          unless artifact_source["path"] == expected_path && artifact_source["sha256"] == expected_source["sha256"]
            raise InvalidEvaluation, "#{label} artifact source path/sha256 mismatch"
          end
        end
        # An OSS source is pinned by its immutable revision, not by a local
        # artifact digest. Requiring sha256 there would force a fabricated hash.
        unless kind == "oss" || artifact_source["sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
          raise InvalidEvaluation, "#{label} artifact source sha256 is missing"
        end
      end
      if expected_source.is_a?(Hash) && expected_source["subject_symbols"].is_a?(Hash)
        unless artifact_source["subject_symbols"] == expected_source["subject_symbols"]
          raise InvalidEvaluation, "#{label} artifact subject_symbols mismatch"
        end
      end
    end

    def validate_artifact_subject!(argv, artifact_source, expected, root:, label:)
      script_paths = argv.select { |arg| arg.end_with?(".rb", ".smt2", ".lean", ".qnt") }
      return if script_paths.empty?

      file_contents = script_paths.map do |rel|
        full = File.expand_path(rel, root)
        raise InvalidEvaluation, "#{label} artifact argv target is missing: #{rel}" unless File.file?(full)

        File.read(full, encoding: "utf-8")
      end.join("\n")

      subject_map = expected.dig("source", "subject_symbols") || artifact_source["subject_symbols"]
      if subject_map.is_a?(Hash) && subject_map.key?(expected["method"])
        symbols = Array(subject_map.fetch(expected["method"]))
        haystack = %w[model theorem].include?(expected["method"]) ? file_contents : "#{argv.join(' ')}\n#{file_contents}"
        missing = symbols.reject { |sym| haystack.include?(sym.to_s) }
        unless missing.empty?
          raise InvalidEvaluation, "#{label} artifact target does not reference subject symbols: #{missing.join(', ')}"
        end
      end

      if expected["method"] == "model" && file_contents.match?(/\(\s*assert\s+\(\s*not\s+\(\s*=\s+(\([^)]+\))\s+\1\s*\)\s*\)\s*\)/)
        raise InvalidEvaluation, "#{label} SMT artifact asserts a trivial tautological self-inequality"
      end
    end

    def validate_artifact_holdout!(artifact_holdout, expected_holdout, label)
      raise InvalidEvaluation, "#{label} artifact has no holdout binding" unless artifact_holdout.is_a?(Hash)
      unless artifact_holdout["id"] == expected_holdout["id"] && artifact_holdout["sha256"] == expected_holdout["sha256"]
        raise InvalidEvaluation, "#{label} artifact holdout binding mismatch"
      end
    end

    def derive_variant_runs!(artifact, label:, expected_seeds:, method:)
      mutants = artifact.fetch("_artifact_binding").fetch("mutant_ids")
      runs = Array(artifact["runs"]).map do |run|
        derive_artifact_run!(run, mutants: mutants, label: label, method: method)
      end
      unless runs.length == expected_seeds.length && runs.map { |run| run.fetch("seed") } == expected_seeds
        raise InvalidEvaluation, "#{label} artifact runs do not match the expected seeds"
      end
      if mutants.any? && runs.any? { |run| run.fetch("mutants_total").positive? }
        total = runs.sum { |run| run.fetch("mutants_total") }
        unless total == mutants.length
          raise InvalidEvaluation, "#{label} mutant denominator #{total} != declared mutant count #{mutants.length}"
        end
        killed = runs.flat_map { |run| run.fetch("defects") }.select { |id| mutants.include?(id) }
        unless killed.uniq.length == killed.length
          raise InvalidEvaluation, "#{label} kills the same mutant more than once across runs"
        end
      end
      {
        "status" => worst_status(runs.map { |run| run.fetch("status") }),
        "defects" => runs.flat_map { |run| run.fetch("defects") }.uniq,
        "mutants_killed" => runs.sum { |run| run.fetch("mutants_killed") },
        "mutants_total" => runs.sum { |run| run.fetch("mutants_total") },
        "false_positives" => runs.sum { |run| run.fetch("false_positives") },
        "unknown" => runs.sum { |run| run.fetch("unknown") },
        "coverage" => mean_metric(runs, "coverage"),
        "extraction_accuracy" => mean_metric(runs, "extraction_accuracy"),
        "mutant_ids" => mutants,
        "runs_validated" => runs.length,
        "artifact_binding" => artifact.fetch("_artifact_binding"),
        "runs" => runs
      }
    end

    def derive_artifact_run!(run, mutants:, label:, method:)
      raise InvalidEvaluation, "#{label} artifact run must be an object" unless run.is_a?(Hash)
      seed = run["seed"]
      raise InvalidEvaluation, "#{label} artifact run has no Integer seed" unless seed.is_a?(Integer)
      status = run.fetch("status", "unknown")
      validate_status!(status, label)
      counters = %w[mutants_killed mutants_total false_positives unknown].to_h do |key|
        value = run[key]
        raise InvalidEvaluation, "#{label} run #{seed} is missing #{key}" unless value.is_a?(Integer) && value >= 0

        [key, value]
      end
      validate_counter_relations!(counters, "#{label} run #{seed}")
      defects = Array(run["defects"])
      raise InvalidEvaluation, "#{label} run #{seed} defects must be unique strings" unless defects.all? { |id| id.is_a?(String) } && defects.uniq.length == defects.length
      failure_results = Array(run["failure_results"])
      if defects.any?
        raise InvalidEvaluation, "#{label} run #{seed} defects have no failure_results" if failure_results.empty?

        failed_ids = failure_results.filter_map do |failure|
          raise InvalidEvaluation, "#{label} run #{seed} failure_results entry must be an object" unless failure.is_a?(Hash)

          failure["id"] if failure["passed"] == false
        end
        unless defects.sort == failed_ids.sort
          raise InvalidEvaluation, "#{label} run #{seed} defects contradict failure_results"
        end
      end

      results = Array(run["mutant_results"])
      if results.any?
        outcomes = results.map do |result|
          raise InvalidEvaluation, "#{label} run #{seed} mutant_result must be an object" unless result.is_a?(Hash)
          id = result["id"]
          outcome = result["outcome"]
          raise InvalidEvaluation, "#{label} run #{seed} mutant_result has an unknown ID #{id.inspect}" unless mutants.include?(id)
          raise InvalidEvaluation, "#{label} run #{seed} mutant_result has an unknown outcome #{outcome.inspect}" unless MUTANT_OUTCOMES.include?(outcome)
          [id, outcome]
        end
        raise InvalidEvaluation, "#{label} run #{seed} repeats a mutant result" unless outcomes.map(&:first).uniq.length == outcomes.length
        if counters["mutants_total"].positive?
          unless outcomes.map(&:first).sort == mutants.sort
            raise InvalidEvaluation, "#{label} run #{seed} mutant_results do not cover the declared mutant set"
          end
          killed = outcomes.select { |_id, outcome| outcome == "killed" }.map(&:first)
          unknown = outcomes.count { |_id, outcome| %w[unknown skipped error timeout not_run].include?(outcome) }
          false_positives = outcomes.count { |_id, outcome| outcome == "false_positive" }
          recomputed = {
            "mutants_total" => mutants.length,
            "mutants_killed" => killed.length,
            "unknown" => unknown,
            "false_positives" => false_positives
          }
          recomputed.each do |key, value|
            raise InvalidEvaluation, "#{label} run #{seed} #{key}=#{counters[key]} contradicts mutant_results=#{value}" unless counters[key] == value
          end
        elsif outcomes.any?
          raise InvalidEvaluation, "#{label} run #{seed} has mutant_results but a zero denominator"
        end
      elsif counters["mutants_total"].positive? || counters["mutants_killed"].positive?
        raise InvalidEvaluation, "#{label} run #{seed} claims mutant results without per-mutant results"
      end

      stdout = run["stdout_sha256"].to_s
      raise InvalidEvaluation, "#{label} run #{seed} has no stdout_sha256" unless stdout.match?(/\A[0-9a-f]{64}\z/)
      raise InvalidEvaluation, "#{label} run #{seed} has no exit_status" unless run["exit_status"].is_a?(Integer)
      raise InvalidEvaluation, "#{label} run #{seed} has no coverage field" unless run.key?("coverage")
      raise InvalidEvaluation, "#{label} run #{seed} has no extraction_accuracy field" unless run.key?("extraction_accuracy")
      validate_metric!(run["coverage"], "coverage", "#{label} run #{seed}")
      validate_metric!(run["extraction_accuracy"], "extraction_accuracy", "#{label} run #{seed}")
      {
        "seed" => seed,
        "status" => status,
        "defects" => defects,
        "mutants_killed" => counters["mutants_killed"],
        "mutants_total" => counters["mutants_total"],
        "false_positives" => counters["false_positives"],
        "unknown" => counters["unknown"],
        "coverage" => run["coverage"],
        "extraction_accuracy" => run["extraction_accuracy"],
        "stdout_sha256" => stdout,
        "exit_status" => run["exit_status"]
      }
    end

    def compare_declared_runs!(declared, bound, label)
      raise InvalidEvaluation, "#{label} declared #{declared.length} runs but the artifact has #{bound.fetch('runs').length}" unless declared.length == bound.fetch("runs").length
      declared.zip(bound.fetch("runs")).each do |raw, artifact_run|
        raise InvalidEvaluation, "#{label} declared run must be an object" unless raw.is_a?(Hash)

        %w[seed status defects mutants_killed mutants_total false_positives unknown coverage extraction_accuracy].each do |key|
          raise InvalidEvaluation, "#{label} declared run is missing #{key}" unless raw.key?(key)

          declared_value = raw[key]
          raise InvalidEvaluation, "#{label} declared #{key} contradicts the artifact for seed #{artifact_run['seed']}" unless declared_value == artifact_run[key]
        end
      end
    end

    def validate_counter_relations!(counters, label)
      if counters["mutants_killed"] > counters["mutants_total"]
        raise InvalidEvaluation, "#{label} killed more mutants than it ran"
      end
      if counters["false_positives"] > counters["mutants_total"]
        raise InvalidEvaluation, "#{label} reported more false positives than mutants"
      end
      if counters["unknown"] > counters["mutants_total"]
        raise InvalidEvaluation, "#{label} marked more mutants unknown than it ran"
      end
      if counters["mutants_killed"] + counters["unknown"] > counters["mutants_total"]
        raise InvalidEvaluation, "#{label} killed and unknown mutants exceed the denominator"
      end
    end

    def canonical_sha256(value)
      Digest::SHA256.hexdigest(JSON.generate(canonicalize(value)))
    end

    def canonicalize(value)
      case value
      when Hash
        value.keys.map(&:to_s).sort.to_h { |key| [key, canonicalize(value[key] || value[key.to_sym])] }
      when Array
        value.map { |row| canonicalize(row) }
      else
        value
      end
    end

    def worst_status(statuses)
      return "not_applicable" if statuses.all? { |status| status == "not_applicable" }
      return "timeout" if statuses.include?("timeout")
      return "failed" if statuses.include?("failed")
      return "unknown" if statuses.include?("unknown")
      return "synthetic" if statuses.include?("synthetic")
      return "unsupported" if statuses.include?("unsupported")
      return "not_run" if statuses.include?("not_run")
      return "unknown" if statuses.include?("not_applicable")

      "passed"
    end

    def validate_status!(status, label)
      return if STATUSES.include?(status)

      raise InvalidEvaluation, "#{label} has unknown status #{status.inspect}"
    end

    def validate_counters!(raw, label)
      %w[mutants_killed mutants_total false_positives unknown].each do |key|
        value = raw[key]
        raise InvalidEvaluation, "#{label} is missing #{key}" unless value.is_a?(Integer) && value >= 0
      end
      if raw.fetch("mutants_killed") > raw.fetch("mutants_total")
        raise InvalidEvaluation, "#{label} killed more mutants than it ran"
      end
      if raw.fetch("false_positives") > raw.fetch("mutants_total")
        raise InvalidEvaluation, "#{label} reported more false positives than mutants"
      end
      if raw.fetch("unknown") > raw.fetch("mutants_total")
        raise InvalidEvaluation, "#{label} marked more mutants unknown than it ran"
      end
    end

    def validate_metric!(value, key, label)
      return if value.nil?
      unless value.is_a?(Numeric) && value >= 0 && value <= 1
        raise InvalidEvaluation, "#{label} #{key} must be within [0, 1], got #{value.inspect}"
      end
    end

    def mean_metric(runs, key)
      values = runs.map { |run| run[key] }.compact
      return nil if values.empty?

      (values.sum.to_f / values.length).round(4)
    end

    def mutation_score(killed, total)
      return nil if total.zero?

      (killed.to_f / total).round(4)
    end

    def summarize_v2(rows)
      cells = METHODS.to_h do |method|
        [method, MODES.to_h do |mode|
          counted = rows.select { |row| row.dig("methods", method, "modes", mode, "counted") }
          metrics = {
            "applications_counted" => counted.length,
            "runs_expected" => rows.sum { |row| Array(row.dig("methods", method, "modes", mode, "seeds")).length },
            "runs_validated" => counted.sum { |row| row.dig("methods", method, "modes", mode, "runs_validated").to_i },
            "defects" => counted.sum { |row| row.dig("methods", method, "modes", mode, "defects").length },
            "novel_defects" => counted.sum { |row| row.dig("methods", method, "modes", mode, "novel_defects").length },
            "mutants_killed" => counted.sum { |row| row.dig("methods", method, "modes", mode, "mutants_killed") },
            "mutants_total" => counted.sum { |row| row.dig("methods", method, "modes", mode, "mutants_total") },
            "false_positives" => counted.sum { |row| row.dig("methods", method, "modes", mode, "false_positives") },
            "unknown" => counted.sum { |row| row.dig("methods", method, "modes", mode, "unknown") },
            "coverage_mean" => mean_cell(counted, method, mode, "coverage"),
            "extraction_accuracy_mean" => mean_cell(counted, method, mode, "extraction_accuracy"),
            "timeouts" => rows.count { |row| row.dig("methods", method, "modes", mode, "status") == "timeout" },
            "unsupported" => rows.count { |row| row.dig("methods", method, "modes", mode, "status") == "unsupported" },
            "not_run" => rows.count { |row| row.dig("methods", method, "modes", mode, "status") == "not_run" },
            "not_applicable" => rows.count { |row| row.dig("methods", method, "modes", mode, "status") == "not_applicable" }
          }
          metrics["mutation_score"] = mutation_score(metrics["mutants_killed"], metrics["mutants_total"])
          [mode, metrics]
        end]
      end
      {
        "methods" => cells,
        "translation_effect" => METHODS.to_h do |method|
          with = cells.fetch(method).fetch("with_translation")
          without = cells.fetch(method).fetch("without_translation")
          [method, {
            "defect_delta" => with.fetch("defects") - without.fetch("defects"),
            "novel_defect_delta" => with.fetch("novel_defects") - without.fetch("novel_defects"),
            "mutation_score_delta" => delta(with["mutation_score"], without["mutation_score"]),
            "coverage_delta" => delta(with["coverage_mean"], without["coverage_mean"]),
            "extraction_accuracy_delta" => delta(with["extraction_accuracy_mean"], without["extraction_accuracy_mean"]),
            "false_positive_delta" => with.fetch("false_positives") - without.fetch("false_positives")
          }]
        end,
        "detected_defects" => rows.flat_map { |row| row.fetch("methods").values.flat_map { |method| method.fetch("modes").values.flat_map { |mode| mode.fetch("defects") } } }.uniq,
        "unknown_total" => rows.sum { |row| row.fetch("methods").values.sum { |method| method.fetch("modes").values.sum { |mode| mode.fetch("unknown") } } },
        "timeout_total" => rows.count { |row| row.fetch("methods").values.any? { |method| method.fetch("modes").values.any? { |mode| mode.fetch("status") == "timeout" } } },
        "false_positive_total" => rows.sum { |row| row.fetch("methods").values.sum { |method| method.fetch("modes").values.sum { |mode| mode.fetch("false_positives") } } },
        "denominators" => {
          "applications_total" => rows.length,
          "applications_counted" => rows.count { |row| row.fetch("status") == "valid" },
          "cells_total" => rows.length * METHODS.length * MODES.length,
          "cells_counted" => rows.sum { |row| row.fetch("methods").values.flat_map { |method| method.fetch("modes").values }.count { |mode| mode.fetch("counted") } }
        }
      }
    end

    def mean_cell(rows, method, mode, key)
      values = rows.filter_map { |row| row.dig("methods", method, "modes", mode, key) }
      return nil if values.empty?

      (values.sum.to_f / values.length).round(4)
    end

    def delta(after, before)
      return nil if after.nil? || before.nil?

      (after - before).round(4)
    end

    def known_counterexample_only?(rows)
      defects = rows.flat_map do |row|
        known = row.fetch("known_defects")
        row.fetch("methods").values.flat_map { |method| method.fetch("modes").values.flat_map { |mode| mode.fetch("defects") - known } }
      end
      detected = rows.flat_map { |row| row.fetch("methods").values.flat_map { |method| method.fetch("modes").values.flat_map { |mode| mode.fetch("defects") } } }
      !detected.empty? && defects.empty?
    end

    # ---------------------------------------------------------------- shared

    def artifact_valid?(artifact, root)
      return false unless artifact.is_a?(Hash)

      path = artifact["path"]
      digest = artifact["sha256"].to_s
      return false unless path.is_a?(String) && digest.match?(/\A[0-9a-f]{64}\z/)

      absolute = File.expand_path(path, root)
      return false unless absolute.start_with?("#{File.expand_path(root)}/") && File.file?(absolute)

      raw = Digest::SHA256.file(absolute).hexdigest
      lf = Digest::SHA256.hexdigest(File.binread(absolute).gsub("\r\n", "\n"))
      raw == digest || lf == digest
    end

    def summarize(rows)
      METHODS.to_h do |method|
        counted = rows.select { |row| row.dig("methods", method, "counted") }
        [method, {
          "applications_counted" => counted.length,
          "defects" => counted.sum { |row| row.dig("methods", method, "defects").length },
          "mutants_killed" => counted.sum { |row| row.dig("methods", method, "mutants_killed") },
          "false_positives" => counted.sum { |row| row.dig("methods", method, "false_positives") },
          "unknown" => rows.sum { |row| row.dig("methods", method, "unknown") }
        }]
      end
    end

    def legacy_limitations
      [
        "A detected defect is attributed to the method that found it only on the recorded holdout.",
        "Unknown, timeout, and equivalent mutants are not counted as detections.",
        "Results are descriptive; no significance claim is made from the matrix alone."
      ]
    end

    def v2_limitations
      [
        "A detected defect is attributed to the method that found it only on the recorded holdout and seed.",
        "Timeout, unsupported, not-run, and unknown cells are never counted as detections or improvement.",
        "Known counterexamples are separated from novel defects; a matrix containing only known defects cannot support a general success claim.",
        "Injected mutants are known counterexamples: a matrix that detects only its own mutants never supports a field-defect or general-success claim.",
        "Mutation score is killed/ran over the recorded mutants, not a mutation-testing adequacy proof for unrecorded operators.",
        "Coverage and semantic extraction accuracy are the values recorded by the named tool version; this report does not recompute them.",
        "An OSS revision pin is recorded but not cloned or executed by this report unless the application's artifacts were produced elsewhere and are present."
      ]
    end
  end
end
