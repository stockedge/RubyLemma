# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "tmpdir"
require_relative "../tools/rails_formal"

class RailsFormalQuintCmdTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  MODEL = "test/fixtures/quint/counterexample_minimizer.qnt"

  def test_bounded_minimization_treats_the_temp_directory_as_a_literal_path
    previous = ENV["TMPDIR"]
    shim = ENV.fetch("QUINT_BIN", File.join(ROOT, "tools/quint/node_modules/.bin/quint"))
    skip "Quint package is not installed" unless system(shim, "--version", out: File::NULL, err: File::NULL)

    model_path = File.join(ROOT, MODEL)
    original_trace = {
      "#meta" => { "format" => "ITF", "status" => "violation", "source" => MODEL },
      "vars" => ["counter"],
      "states" => (0..4).map do |value|
        { "#meta" => { "index" => value }, "counter" => { "#bigint" => value.to_s } }
      end
    }
    artifact = {
      "schema_version" => 1, "id" => "e" * 24, "classification" => "unclassified",
      "property" => "below_three", "total_days" => 4, "seed" => "1",
      "model" => { "path" => MODEL, "sha256" => Digest::SHA256.file(model_path).hexdigest },
      "trace" => original_trace,
      "trace_sha256" => RailsFormalCLI.counterexample_trace_digest(original_trace),
      "minimization" => { "status" => "not_attempted" },
      "replay" => { "status" => "not_run" }, "regression" => { "status" => "not_promoted" }
    }

    Dir.mktmpdir("quint-") do |root|
      directory = File.join(root, "[literal]")
      Dir.mkdir(directory)
      ENV["TMPDIR"] = directory
      assert_equal File.expand_path(directory), File.expand_path(Dir.tmpdir)
      input = File.join(directory, "counterexample.json")
      File.write(input, JSON.generate(artifact))
      result = RailsFormalCLI.minimize_counterexample([
        "--root", ROOT, "--input", input, "--strategy", "quint-bounded",
        "--quint-bin", shim, "--max-samples", "20", "--seed", "1", "--timeout", "10"
      ])

      assert_equal 0, result
      reduced = JSON.parse(File.read(input))
      assert_equal "bounded_reduced", reduced.dig("minimization", "status")
      assert_equal 5, reduced.dig("minimization", "original_state_count")
      assert_equal 4, reduced.dig("minimization", "retained_state_count")
      assert_equal "3", reduced.dig("trace", "states", -1, "counter", "#bigint")
      assert_equal "violation", reduced.dig("trace", "#meta", "status")
      assert_equal "not_run", reduced.dig("replay", "status")
      assert_same reduced, RailsFormal::Validation.counterexample!(reduced)
    ensure
      ENV["TMPDIR"] = previous
    end
  end
end
