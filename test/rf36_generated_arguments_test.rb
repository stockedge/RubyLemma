# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/leave_model_replay"
require_relative "fixtures/rf36/neutral_policy"

class Rf36GeneratedArgumentsTest < Minitest::Test
  FIXTURE = File.expand_path("fixtures/rf36", __dir__)

  def test_generated_quint_call_swapping_total_and_requested
    document = JSON.parse(File.read(File.join(FIXTURE, "independent_expectation.json")))
    control = document.fetch("expectation").fetch("policy_cases").fetch("manager_same_tenant_exact_balance")
    args = control.fetch("call")
    allowed = Rf36NeutralPolicy.approve?(**args.transform_keys(&:to_sym))
    assert_equal true, control.fetch("expected").fetch("allowed")
    assert_equal true, allowed

    Dir.mktmpdir("rf36-generated") do |output|
      witness = JSON.generate("args" => args, "result" => allowed)
      baseline = RailsFormal::LeaveModelReplay.observe(FIXTURE, output, witness)
      %w[lean quint].each do |name|
        assert_equal 0, baseline.dig(name, "exit"), baseline.inspect
        assert_equal "agree", baseline.dig(name, "comparison")
        assert_equal "allow", baseline.dig(name, "decision")
      end

      source = File.binread(File.join(output, "minimum.qnt"))
      assert_equal baseline.dig("quint", "files", "minimum.qnt"), Digest::SHA256.hexdigest(source)
      prefix = 'decideLeave("manager", "tenant-a", "tenant-a", true, 2, 1, '
      original = prefix + "10, 4, 6)"
      swapped = prefix + "6, 4, 10)"
      assert_equal 1, source.scan(original).size
      Dir.mktmpdir("swapped", output) do |dir|
        File.binwrite(File.join(dir, "minimum.qnt"), source.sub(original, swapped))
        out, err, code = RailsFormalCLI.capture(baseline.fetch("quint").fetch("argv"), chdir: dir, timeout: 30)
        assert_equal 0, code, "#{out}\n#{err}"
        traces = Dir.glob(File.join(dir, "minimum-*.itf.json"))
        assert_equal 1, traces.length
        states = JSON.parse(File.binread(traces.first)).fetch("states")
        assert_equal ["deny"], states.fetch(0).fetch("outcomes")
        refute_equal baseline.dig("lean", "decision"), states.fetch(0).fetch("outcomes").first
      end
    end
  end
end
