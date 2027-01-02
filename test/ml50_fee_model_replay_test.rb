# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "open3"
require "tmpdir"
require_relative "../lib/rails_formal/quote_reference"

class ML50FeeModelReplayTest < Minitest::Test
  CLI = ENV.fetch("ML50_FEE_CLI", File.expand_path("../bin/rubylemma", __dir__))

  # Synthetic rows isolate the review command from the live compiler tests.
  def fixture
    policy = (0..3).to_a.product((0..751).to_a).map { |pair| pair + RailsFormal::QuoteReference.decision(*pair) }
    %w[c rust].to_h do |name|
      digest = Digest::SHA256.hexdigest(name)
      rows = policy.map(&:dup)
      rows[375][4] = 42 if name == "rust"
      [name, { library_sha256: digest, ruby_policy: rows, python: { library_sha256: digest },
               rails: { native: { library_sha256: digest } } }]
    end
  end

  def review(*args, env: {})
    Dir.mktmpdir do |dir|
      file = File.join(dir, "report.json")
      File.binwrite(file, JSON.generate(fixture.merge(lean: { status: "model_agrees" })))
      out, err, code = Open3.capture3(env, RbConfig.ruby, CLI, "fee-contracts", *args, file, chdir: dir)
      assert_equal 1, code.exitstatus, err
      data = JSON.parse(out)
      assert_equal Digest::SHA256.file(file).hexdigest, data.fetch("report_sha256")
      assert_equal false, data.fetch("normative_approved")
      data
    end
  end

  def test_model_is_separate_from_unsigned_observations
    report = review("--lean")
    model = report.fetch("lean")
    assert_equal "model_agrees", model.fetch("status"), model.inspect
    assert_equal 3008, model.dig("runs", "policy", "count")
    assert_equal 754, model.dig("runs", "abi", "count")
    assert_equal 0, model.dig("runs", "abi", "exit")
    assert_includes model.dig("runs", "abi", "axioms").keys, "word_refines"
    assert_equal "same_rows", report.dig("backends", "c", "policy", "ruby", "lean_comparison")
    assert_equal "different_rows", report.dig("backends", "rust", "policy", "ruby", "lean_comparison")
    assert_equal "unavailable", report.dig("backends", "rust", "abi", "ruby", "lean_comparison")
  end

  def test_no_tool_is_not_a_replay
    env = { "LEAN_BIN" => File.join(__dir__, "no-such-lean") }
    assert_equal "not_run", review(env: env).dig("lean", "status")
    missing = review("--lean", env: env)
    assert_equal "incomplete", missing.dig("lean", "status")
    assert_equal "unavailable", missing.dig("backends", "c", "policy", "ruby", "lean_comparison")
    assert_equal 1, missing.dig("backends", "rust", "policy", "ruby", "differences").size
    assert_equal "incomplete", review("--lean", env: { "LEAN_BIN" => RbConfig.ruby }).dig("lean", "status")
  end

  def test_incomplete_and_unapproved_axiom_lists
    require_relative "../lib/rails_formal/fee_model_replay"
    model = RailsFormal::FeeModelReplay
    lines = model::THEOREMS.map { |name| "'ML50.DogfoodPolicy.#{name}' does not depend on any axioms" }
    assert_raises(ArgumentError) { model.axioms(lines.drop(1)) }
    assert_raises(ArgumentError) { model.axioms(lines + [lines.first]) }
    lines[0] = "'ML50.DogfoodPolicy.correct' depends on axioms: [sorryAx]"
    assert_raises(ArgumentError) { model.axioms(lines) }
  end
end
