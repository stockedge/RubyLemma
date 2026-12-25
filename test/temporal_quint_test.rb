# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "json"
require_relative "../lib/rails_formal/semantic_diff"

# #32 Real Quint counterexample for an asynchronous retry/job/queue/recovery
# model, cross-checked against the finite Ruby temporal checker. The two
# analyses share the abstraction, not the implementation: Quint explores
# variable states, while the Ruby checker explores the declared finite graph.
class TemporalQuintTest < Minitest::Test
  T = RailsFormal::TemporalModel
  ROOT = File.expand_path("..", __dir__)
  QUINT_MODEL = File.join(ROOT, "test/fixtures/quint/async_retry_workflow.qnt")
  RUBY_FIXTURE = JSON.parse(File.read(File.join(ROOT, "test/fixtures/spec_views/async_workflow.json")))

  def quint
    ENV["QUINT_BIN"] || "quint"
  end

  def quint_available?
    system(quint, "--version", out: File::NULL, err: File::NULL)
  end

  def test_quint_finds_the_retry_bound_counterexample_and_ruby_checker_agrees
    skip "quint is not installed" unless quint_available?

    stdout, stderr, status = Open3.capture3(quint, "run", QUINT_MODEL, "--max-steps", "20", "--max-samples", "500",
                                            "--seed", "7", chdir: ROOT)
    output = stdout + stderr
    refute status.success?, "Quint should find the deliberately violated retry_bound"
    assert_match(/\[violation\]/, output)
    assert_match(/retry_bound/, output)
    retries = output.scan(/retries:\s*(\d+)/).flatten.map(&:to_i)
    assert_includes retries, 3

    machine = RUBY_FIXTURE.merge("properties" => [
      { "id" => "retry_bound", "kind" => "safety", "predicate" => "retries <= 2" }
    ])
    report = T.check(machine)
    property = report.fetch("properties").first
    assert_equal "failed", property.fetch("status")
    assert_equal "retry_bound", property.fetch("id")
    refute_empty property.dig("counterexample", "states")
    assert_equal "failed", report.dig("guarantee_scope", "safety", "status")
  end

  def test_finite_search_and_liveness_scope_are_explicit
    machine = RUBY_FIXTURE.merge("limits" => { "max_states" => 1 })
    report = T.check(machine)
    assert_equal "inconclusive", report.fetch("status")
    assert_equal 1, report.dig("finite_search", "max_states")
    assert_match(/never passed/, report.dig("finite_search", "note"))
    assert_equal %w[af deadlock ef eventually leads_to safety], report.fetch("supported_fragment").sort
    assert_includes report.fetch("unmodelled_temporal_properties").join(" "), "real-time"
  end
end
