# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"

class ML50SQLitePilotTest < Minitest::Test
  PLAN = File.expand_path("fixtures/ml50/benchmark/sqlite-plan.json", __dir__)
  COMMAND = [RbConfig.ruby, File.expand_path("../tools/ml50_sqlite_pilot.rb", __dir__)].freeze

  def test_both_bindings_observe_precommitted_cases
    assert_equal "67c90ab5f87970e354fd0da90836eb5903080eb4fe8d408443f86188b5781ecb",
                 Digest::SHA256.hexdigest(File.read(PLAN).gsub("\r\n", "\n"))
    plan = JSON.parse(File.read(PLAN))
    out, err, status = Open3.capture3(*COMMAND)
    assert status.success?, err
    report = JSON.parse(out)
    assert_equal false, report.fetch("independent_holdout")
    assert_equal 4, report.fetch("denominator")
    assert_equal plan.fetch("runtimes"), report.fetch("bindings").keys
    ruby, python = report.fetch("bindings").values
    [ruby, python].each do |binding|
      assert_equal plan.fetch("cases").map { |c| c.fetch("expected") }, binding.fetch("results")
      refute_empty binding.fetch("source_id")
      refute_empty binding.fetch("compile_options")
      assert_match(/\A[0-9a-f]{64}\z/, binding.fetch("extension_sha256"))
    end
    fields = %w[source_id compile_options]
    expected = ruby.values_at(*fields) == python.values_at(*fields) ? "unknown" : "different"
    assert_equal expected, report.fetch("engine_identity")
  end

  def test_help_and_invalid_arguments
    out, _, status = Open3.capture3(*COMMAND, "--help")
    assert status.success?
    assert_includes out, "PYTHON_BIN"
    out, _, status = Open3.capture3(*COMMAND, "--skip-python")
    refute status.success?
    assert_empty out
  end

  def test_missing_python_is_not_an_observation
    out, _, status = Open3.capture3({ "PYTHON_BIN" => File.join(__dir__, "missing-python") }, *COMMAND)
    refute status.success?
    report = JSON.parse(out)
    assert_equal 4, report.fetch("denominator")
    assert_equal 2, report.fetch("unknown")
    assert_equal "unknown", report.fetch("engine_identity")
    assert_equal 2, report.dig("bindings", "ruby", "results").length
  end
end
