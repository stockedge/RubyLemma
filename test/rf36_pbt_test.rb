# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "fixtures/rf36/neutral_policy"

class Rf36PbtTest < Minitest::Test
  FIXTURE = File.expand_path("fixtures/rf36", __dir__)
  TARGET = File.join(FIXTURE, "neutral_policy.rb")

  def run_contract(target)
    out, err, status = Open3.capture3(RbConfig.ruby, File.join(FIXTURE, "run_pbt.rb"), target)
    assert_empty err
    report = JSON.parse(out)
    assert_equal 36, report.fetch("seed")
    assert_equal 4096, report.fetch("attempted")
    assert_equal 4096, report.fetch("tested") + report.fetch("discarded")
    assert_operator report.fetch("tested"), :>=, 1800
    [status.exitstatus, report]
  end

  def test_original_satisfies_the_generated_property
    code, report = run_contract(TARGET)
    assert_equal 0, code
    assert_equal "passed", report.fetch("status")
    assert_empty report.fetch("failures")
  end

  def test_generated_counterexamples_replay_against_the_original
    source = File.read(TARGET)
    decision = "requested <= total - used"
    assert_equal 1, source.scan(decision).length
    ["requested < total - used", "false", "true"].each do |replacement|
      Dir.mktmpdir do |dir|
        target = File.join(dir, "mutant.rb")
        File.write(target, source.sub(decision, replacement))
        code, report = run_contract(target)
        assert_equal 1, code
        assert_equal "failed", report.fetch("status")
        assert_equal "confirmed", report.fetch("counterexample_status")
        failure = report.fetch("failures").fetch(0)
        assert_equal "postcondition", failure.fetch("kind")
        args = failure.fetch("args").transform_keys(&:to_sym)
        if replacement == "requested < total - used"
          assert_equal args.fetch(:total) - args.fetch(:used), args.fetch(:requested)
        end
        actual = Rf36NeutralPolicy.approve?(**args)
        assert_equal replacement != "true", actual
        assert_equal !actual, failure.fetch("result")
      end
    end
  end
end
