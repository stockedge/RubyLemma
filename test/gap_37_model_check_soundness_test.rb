# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require_relative "../lib/rails_formal/gap_37_model_check_soundness"

class Gap37ModelCheckSoundnessTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  V = RailsFormal::Gap37ModelCheckSoundness
  CLI = File.join(ROOT, "tools/gap_37_model_check_soundness.rb")

  def test_soundness_suite_verifies_sound_reductions_and_catches_unsound_ones
    res = V.soundness_suite
    assert_includes %w[verified passed ok], res.fetch("status").to_s, res.inspect
  end

  def test_counterexample_classification_separates_spurious_and_real
    res = V.counterexample_classification_suite
    assert_includes %w[verified passed ok], res.fetch("status").to_s, res.inspect
    json = JSON.generate(res)
    assert_includes json, "spurious_counterexample"
    assert_includes json, "real_counterexample"
  end

  def test_fairness_suite_separates_weak_strong_fairness_and_starvation
    res = V.fairness_suite
    assert_includes %w[verified passed ok], res.fetch("status").to_s, res.inspect
  end

  def test_verify_and_cli
    res = V.verify
    assert_includes %w[verified passed ok], res.fetch("status").to_s, res.inspect

    out, err, status = Open3.capture3(RbConfig.ruby, CLI, "--help", chdir: ROOT)
    assert_equal 0, status.exitstatus, err
    assert_includes out, "verify"

    out, err, status = Open3.capture3(RbConfig.ruby, CLI, "verify", chdir: ROOT)
    assert_equal 0, status.exitstatus, err
    parsed = JSON.parse(out)
    assert_includes %w[verified passed ok], parsed.fetch("status").to_s
  end

  def test_gap_37_evidence_record_is_honest
    path = File.join(ROOT, "rails_formal/evidence/gap_37_evidence.json")
    assert File.file?(path)
    evidence = JSON.parse(File.read(path, encoding: "utf-8"))
    assert_equal 37, evidence.fetch("issue_id")
    Array(evidence.fetch("commands")).each do |cmd|
      if cmd.fetch("status") == "not_run"
        assert_nil cmd["exit_code"]
      else
        assert_equal 0, cmd["exit_code"]
      end
    end
  end
end
