# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "tmpdir"
require_relative "../../lib/rails_formal/evaluation_matrix"

# Neutral test-fixture builder for the strengthened evaluation matrix. It writes
# real files under the repository root so artifact path/hash checks exercise the
# same code path as an executed evaluation.
module EvaluationFixture
  ROOT = File.expand_path("../..", __dir__)
  E = RailsFormal::EvaluationMatrix

  module_function

  def root(prefix = "evaluation-fixture-")
    @roots ||= []
    directory = Dir.mktmpdir(prefix, ROOT)
    @roots << directory
    directory
  end

  def cleanup
    Array(@roots).each { |directory| FileUtils.remove_entry(directory) if Dir.exist?(directory) }
    @roots = []
  end

  def relative(path)
    path.delete_prefix("#{ROOT}/")
  end

  def write_json(path, value)
    FileUtils.mkdir_p(File.dirname(path))
    File.write(path, JSON.pretty_generate(value) + "\n")
    path
  end

  def file_sha(path)
    Digest::SHA256.file(path).hexdigest
  end

  def holdout_bundle(root:, id:, prefix:, holdout_vectors:, train_vectors:)
    holdout_path = write_json(File.join(root, "#{prefix}-holdout.json"),
                              { "kind" => "holdout_vectors", "ids" => holdout_vectors.map { |row| row.fetch("id") }, "vectors" => holdout_vectors })
    train_path = write_json(File.join(root, "#{prefix}-train.json"),
                            { "kind" => "train_vectors", "ids" => train_vectors.map { |row| row.fetch("id") }, "vectors" => train_vectors })
    {
      "holdout" => {
        "id" => "#{id}-holdout", "kind" => "independent_holdout", "path" => relative(holdout_path),
        "sha256" => file_sha(holdout_path), "revision" => "neutral-v1", "split" => "holdout", "independent" => true
      },
      "train" => {
        "id" => "#{id}-train", "kind" => "independent_train", "path" => relative(train_path),
        "sha256" => file_sha(train_path), "revision" => "neutral-v1", "split" => "train", "independent" => true
      },
      "holdout_ids" => holdout_vectors.map { |row| row.fetch("id") }
    }
  end

  def default_vectors(prefix, count)
    Array.new(count) { |index| { "id" => "#{prefix}-#{index + 1}", "args" => [index], "expected" => index } }
  end

  # Builds a schema-2 execution artifact and returns its path/hash reference.
  # `runs` must contain one row per seed with status/defects/counters and, when
  # mutants_total is positive, the killed/unknown/false-positive mutant IDs.
  def artifact(root:, application:, application_revision:, method:, mode:, seeds:, mutants:, runs:, source:, holdout:, tool_version:, argv: nil)
    normalized = runs.map do |run|
      seed = run.fetch("seed")
      total = run.fetch("mutants_total")
      killed = Array(run["killed_ids"])
      unknown_ids = Array(run["unknown_ids"])
      false_positive_ids = Array(run["false_positive_ids"])
      defects = Array(run["defects"])
      raise ArgumentError, "defects must be unique strings" unless defects.all? { |id| id.is_a?(String) } && defects.uniq.length == defects.length
      validate_mutants!(mutants, killed + unknown_ids + false_positive_ids)
      raise ArgumentError, "killed/unknown/false-positive sets overlap" unless (killed & unknown_ids).empty? && (killed & false_positive_ids).empty? && (unknown_ids & false_positive_ids).empty?
      if total.positive?
        raise ArgumentError, "mutant_results require total == mutant count" unless total == mutants.length
      elsif killed.any? || unknown_ids.any? || false_positive_ids.any?
        raise ArgumentError, "zero-denominator run cannot claim mutant outcomes"
      end
      results = if total.positive?
        mutants.map do |id|
          outcome = if killed.include?(id)
            "killed"
          elsif unknown_ids.include?(id)
            "unknown"
          elsif false_positive_ids.include?(id)
            "false_positive"
          else
            "survived"
          end
          { "id" => id, "outcome" => outcome }
        end
      else
        []
      end
      stdout = run["stdout_sha256"] || Digest::SHA256.hexdigest(JSON.generate({ "seed" => seed, "status" => run.fetch("status"), "killed" => killed, "defects" => defects }))
      failure_results = run["failure_results"] || defects.map { |id| { "id" => id, "passed" => false } }
      {
        "seed" => seed,
        "status" => run.fetch("status"),
        "defects" => defects,
        "failure_results" => failure_results,
        "mutants_killed" => killed.length,
        "mutants_total" => total,
        "false_positives" => false_positive_ids.length,
        "unknown" => unknown_ids.length,
        "coverage" => run["coverage"],
        "extraction_accuracy" => run["extraction_accuracy"],
        "mutant_results" => results,
        "stdout_sha256" => stdout,
        "exit_status" => run.fetch("exit_status", run.fetch("status") == "passed" ? 0 : 1)
      }
    end
    payload = {
      "schema_version" => E::ARTIFACT_SCHEMA_VERSION,
      "kind" => E::ARTIFACT_KIND,
      "application" => application,
      "application_revision" => application_revision,
      "method" => method,
      "mode" => mode,
      "seeds" => seeds,
      "tool" => { "name" => "neutral-ruby", "version" => tool_version },
      "argv" => argv || ["ruby", "test/fixtures/evaluation/neutral/harness.rb", "--seed", seeds.first.to_s],
      "source" => source,
      "holdout" => { "id" => holdout.fetch("id"), "sha256" => holdout.fetch("sha256") },
      "mutants" => mutants,
      "runs" => normalized
    }
    payload["result_sha256"] = E.canonical_sha256(payload)
    path = File.join(root, "#{application}--#{method}--#{mode}.json")
    write_json(path, payload)
    { "path" => relative(path), "sha256" => file_sha(path) }
  end

  def declared_runs(runs)
    runs.map do |run|
      {
        "seed" => run.fetch("seed"),
        "status" => run.fetch("status"),
        "defects" => Array(run["defects"]),
        "mutants_killed" => run.fetch("mutants_killed"),
        "mutants_total" => run.fetch("mutants_total"),
        "false_positives" => run.fetch("false_positives"),
        "unknown" => run.fetch("unknown"),
        "coverage" => run["coverage"],
        "extraction_accuracy" => run["extraction_accuracy"]
      }
    end
  end

  def normalized_runs(reference, mutants: nil)
    _ = mutants
    payload = JSON.parse(File.read(File.join(ROOT, reference.fetch("path"))))
    payload.fetch("runs")
  end

  def validate_mutants!(mutants, used)
    unknown = used - mutants
    raise ArgumentError, "unknown mutant IDs: #{unknown.join(', ')}" unless unknown.empty?
  end
end
