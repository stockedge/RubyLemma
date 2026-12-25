# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "time"
require "tmpdir"
require_relative "../lib/rails_formal/gap_43_five_arm_study"

class Gap43FiveArmStudyTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  V = RailsFormal::Gap43FiveArmStudy
  CLI = File.join(ROOT, "tools/gap_43_five_arm_study.rb")
  NOW = Time.iso8601("2026-12-16T00:00:00Z")

  def build_five_arm_dataset(treatment_accuracy_decline: false)
    protocol = V.default_protocol
    participants = []
    trials = []
    idx = 0
    V::ARMS.each_with_index do |arm, arm_idx|
      2.times do |p_num|
        pid = "P-#{arm_idx}-#{p_num}"
        participants << { "id" => pid, "arm" => arm }
        dur = case arm
              when "code_plus_ai_plus_formal" then 60.0
              when "code_plus_formal" then 70.0
              else 100.0
              end
        correct_impact = case arm
                         when "code_plus_ai_plus_formal" then !treatment_accuracy_decline
                         when "code_plus_ai" then treatment_accuracy_decline ? true : (p_num == 0)
                         else p_num == 0
                         end
        idx += 1
        trials << {
          "id" => "T-#{idx}", "participant_id" => pid, "arm" => arm,
          "task_kind" => "comprehension", "correct" => true, "duration_seconds" => dur
        }
        idx += 1
        trials << {
          "id" => "T-#{idx}", "participant_id" => pid, "arm" => arm,
          "task_kind" => "impact_prediction", "correct" => correct_impact
        }
      end
    end
    {
      "schema_version" => V::SCHEMA_VERSION,
      "kind" => V::DATASET_KIND,
      "issue_id" => V::ISSUE_ID,
      "protocol_version" => protocol.fetch("protocol_version"),
      "protocol_sha256" => V.digest_json(protocol),
      "data_origin" => V::DATA_ORIGIN_HUMAN,
      "human_measurement" => true,
      "anonymous" => true,
      "commit" => "8f26ffa",
      "artifact_sha256" => "a" * 64,
      "observed_at" => "2026-12-15T12:00:00Z",
      "participants" => participants,
      "trials" => trials
    }
  end

  def test_default_protocol_and_unverified_status_when_human_study_not_run
    protocol = V.default_protocol
    assert_equal 5, protocol.fetch("arms").length
    report = V.unverified_report(protocol: protocol)
    assert_equal "unverified", report.fetch("status")
    assert_equal "human_study_not_run", report.fetch("reason")
    assert_equal false, report.fetch("human_measurement")
  end

  def test_five_arm_evaluation_and_accuracy_decline_disclosure
    report = V.evaluate(build_five_arm_dataset, now: NOW)
    refute_equal "rejected", report.fetch("status"), report.inspect
    assert_equal true, report.fetch("human_measurement")

    declined = V.evaluate(build_five_arm_dataset(treatment_accuracy_decline: true), now: NOW)
    refute_equal "rejected", declined.fetch("status"), declined.inspect
    json = JSON.generate(declined)
    assert_includes json, "accuracy"
  end

  def test_synthetic_ai_only_pii_stale_and_overclaim_are_rejected
    [
      ["synthetic", build_five_arm_dataset.merge("data_origin" => "synthetic"), "synthetic_data_not_human_measurement"],
      ["ai_only", build_five_arm_dataset.merge("data_origin" => "ai_only"), "ai_only_not_human_measurement"],
      ["not_human", build_five_arm_dataset.merge("human_measurement" => false), "not_human_measurement"],
      ["stale_proto", build_five_arm_dataset.merge("protocol_sha256" => "0" * 64), "protocol_digest_mismatch"],
      ["stale_age", build_five_arm_dataset.merge("observed_at" => "2020-01-01T00:00:00Z"), "stale_evidence"],
      ["non_anon", build_five_arm_dataset.merge("anonymous" => false), "non_anonymous_data"]
    ].each do |label, dataset, expected_reason|
      res = V.evaluate(dataset, now: NOW)
      assert_equal "rejected", res.fetch("status"), "#{label}: #{res.inspect}"
      assert_equal expected_reason, res.fetch("reason"), "#{label}: #{res.inspect}"
    end

    mixed_synth = build_five_arm_dataset
    mixed_synth["trials"].first["synthetic"] = true
    res = V.evaluate(mixed_synth, now: NOW)
    assert_equal "rejected", res.fetch("status")
    assert_equal "synthetic_data_not_human_measurement", res.fetch("reason")

    pii = build_five_arm_dataset
    pii["participants"].first["email"] = "user@example.invalid"
    res = V.evaluate(pii, now: NOW)
    assert_equal "rejected", res.fetch("status")
    assert_equal "direct_identifier_present", res.fetch("reason")
  end

  def test_cli_protocol_status_and_evaluate
    out, err, status = Open3.capture3(RbConfig.ruby, CLI, "protocol", chdir: ROOT)
    assert_equal 0, status.exitstatus, err
    parsed_proto = JSON.parse(out)
    assert_equal 5, (parsed_proto["arms"] || parsed_proto.dig("protocol", "arms")).length

    out, err, status = Open3.capture3(RbConfig.ruby, CLI, "status", chdir: ROOT)
    assert_includes [0, 3], status.exitstatus, err
    assert_equal "unverified", JSON.parse(out).fetch("status")

    Dir.mktmpdir("gap43-cli") do |dir|
      input = File.join(dir, "synthetic.json")
      File.write(input, JSON.pretty_generate(build_five_arm_dataset.merge("data_origin" => "synthetic")))
      _out, _err, bad = Open3.capture3(RbConfig.ruby, CLI, "evaluate", "--input", input, "--now", NOW.iso8601, chdir: ROOT)
      refute_equal 0, bad.exitstatus
    end
  end

  def test_gap_43_evidence_record_is_honest
    path = File.join(ROOT, "rails_formal/evidence/gap_43_evidence.json")
    assert File.file?(path)
    ev = JSON.parse(File.read(path, encoding: "utf-8"))
    assert_equal 43, ev.fetch("issue_id")
    assert_equal "not_run", ev.dig("human_study", "status")
    Array(ev.fetch("commands")).each do |c|
      if c.fetch("status") == "not_run"
        assert_nil c["exit_code"]
      else
        assert_equal 0, c["exit_code"]
      end
    end
  end
end
