# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "open3"
require "json"
require "digest"

# Independent of the evaluator's generated Ruby programs. The coverage
# harness loads each source file and invokes its public method by reflection.
class NeutralMatrixReplayTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  FIXTURES = File.join(ROOT, "test/fixtures/evaluation/neutral")
  OUTPUT = File.join(ROOT, "external_evaluations/neutral_matrix")

  def read(path)
    JSON.parse(File.read(path, encoding: "utf-8"))
  end

  def observe(app, path, vectors)
    out, err, status = Open3.capture3(RbConfig.ruby, File.join(FIXTURES, "harness.rb"), path,
      app.fetch("module"), app.fetch("method"), vectors, *Array(app["normalize"]))
    assert status.success?, err
    result = JSON.parse(out)
    assert_equal read(vectors).fetch("vectors").map { |row| row.fetch("id") },
                 result.fetch("results").map { |row| row.fetch("id") }
    result.fetch("failures").each do |failure|
      assert_match(/\AArgumentError: /, failure["error"]) if failure.key?("error")
    end
    result
  end

  def test_replay_each_mutation_against_saved_inputs_and_recount
    matrix = read(File.join(OUTPUT, "matrix.json"))
    report = read(File.join(OUTPUT, "report.json"))
    apps = read(File.join(FIXTURES, "plan.json")).fetch("apps")
    assert_equal apps.map { |app| app["id"] }, matrix.fetch("applications").map { |row| row["id"] }
    matrix.dig("provenance", "inputs").each_value do |input|
      text = File.binread(File.join(ROOT, input.fetch("path"))).gsub("\r\n", "\n")
      assert_equal input.fetch("sha256"), Digest::SHA256.hexdigest(text), input.fetch("path")
    end
    Dir.mktmpdir do |dir|
      %w[normal pbt].each do |method|
        total = killed = 0
        apps.zip(matrix.fetch("applications")).each do |app, row|
          source = File.join(ROOT, app.fetch("path"))
          suffix = method == "normal" ? "holdout" : "pbt-#{matrix.fetch('seeds').first}"
          vectors = File.join(OUTPUT, "vectors", "#{app.fetch('id')}-#{suffix}.json")
          assert observe(app, source, vectors).fetch("passed")
          outcomes = app.fetch("mutants").map do |mutation|
            text = File.read(source, encoding: "utf-8")
            changed = text.sub(mutation.fetch("find"), mutation.fetch("replace"))
            refute_equal text, changed
            path = File.join(dir, "mutant.rb")
            File.write(path, changed)
            passed = observe(app, path, vectors).fetch("passed")
            total += 1
            killed += 1 unless passed
            { "id" => mutation.fetch("id"), "outcome" => passed ? "survived" : "killed" }
          end
          runs = row.fetch("methods").fetch(method).fetch("without_translation").fetch("runs")
          assert_equal outcomes, runs.flat_map { |run| run.fetch("mutant_results") }, app["id"]
        end
        summary = report.dig("summary", "methods", method, "without_translation")
        assert_equal total, summary.fetch("mutants_total")
        assert_equal killed, summary.fetch("mutants_killed")
        assert_equal (killed.to_f / total).round(4), summary.fetch("mutation_score")
      end
    end
  end
end
