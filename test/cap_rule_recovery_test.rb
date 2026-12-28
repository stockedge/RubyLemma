# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cap_rule_recovery"

class CapRuleRecoveryTest < Minitest::Test
  TOOL = File.expand_path("../tools/cap_rule_recovery.rb", __dir__)

  def assert_unknowns(report)
    assert_equal "unknown", report["fully_automated_normative_recovery"]
    assert_equal "unknown", report["unobserved_business_intent_oracle"]
    assert_equal "unknown", report.dig("unknowns", "fully_automated_normative_recovery")
    assert_equal "unknown", report.dig("unknowns", "unobserved_business_intent_oracle")
  end

  def with_cli(spec)
    Dir.mktmpdir do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, JSON.generate(spec))
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, spec_path, out_dir)
      report_path = File.join(out_dir, "report.json")
      report = File.file?(report_path) ? JSON.parse(File.binread(report_path)) : nil
      yield status.exitstatus, report, out_dir, out, err
    end
  end

  def test_cross_layer_agreement_scenario_real_rails_sqlite
    with_cli("scenario" => "cross_layer_agreement") do |code, report, out_dir, out, err|
      assert_equal 0, code, out + err
      assert report, "report.json missing"
      assert_equal "verified_recovery_or_discrepancy_proved", report["status"]
      assert_equal true, report["verified"]
      assert_equal true, report["certificate_verified"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_equal "cross_layer_agreement_candidate", report["outcome"]
      assert_equal "unapprovedHypothesis", report["normative_status"]
      assert_equal false, report["normative_approved"]
      assert_equal "unapprovedHypothesis", report.dig("review_bundle", "normative_status")
      assert_equal false, report.dig("review_bundle", "normative_approved")
      assert_equal true, report.dig("review_bundle", "signed")
      assert_equal true, report.dig("review_bundle", "requires_human_signoff")
      assert_equal true, report["cross_layer_agreement"]
      assert_equal false, report["discrepancy_detected"]
      assert_empty report["discrepancies"]
      assert_equal 0, report["observations"].count { |row| !row["match"] }

      assert_match(/\A3\.4\./, report["ruby_version"])
      assert_match(/\A8\./, report["active_record_version"])
      assert_equal "2.6.0", report["sqlite3_version"]

      test_rule = report.dig("layers", "testRule")
      model_rule = report.dig("layers", "modelRule")
      schema_rule = report.dig("layers", "schemaRule")
      assert_equal 0, test_rule["lo"]
      assert_equal 100_000, test_rule["hi"]
      assert_equal "ruby_test_observations", test_rule["source"]
      assert_equal 0, model_rule["lo"]
      assert_equal 100_000, model_rule["hi"]
      assert_equal false, model_rule["allowNil"]
      assert_equal true, model_rule["presenceValidator"]
      assert_equal "active_record_validations", model_rule["source"]
      assert_equal 0, schema_rule["lo"]
      assert_equal 100_000, schema_rule["hi"]
      assert_equal true, schema_rule["notNull"]
      assert_equal 1, schema_rule.dig("pragma", "notnull")
      assert_equal ["code"], schema_rule["uniqueColumns"]
      assert_includes schema_rule["source"], "sqlite_pragma_table_info"
      assert_includes schema_rule["checks"].join(" "), "amount <= 100000"
      assert_equal false, report.dig("nil_probe", "model_valid_with_nil")
      assert_equal true, report.dig("nil_probe", "schema_rejected_nil")

      digest = report["artifact_digest"]
      assert_match(/\A[0-9a-f]{64}\z/, digest)
      assert_equal digest, report["artifactDigest"]
      assert_equal digest, report["bundle_digest"]
      assert_equal digest, report.dig("review_bundle", "bundle_digest")
      assert_match(/\A[0-9a-f]{64}\z/, report.dig("review_bundle", "signature_sha256"))
      assert_equal false, report.dig("human_approval", "present")
      assert_equal false, report.dig("human_approval", "matches_digest")
      assert_unknowns(report)

      cert_path = File.join(out_dir, "cap_rule_recovery.lean")
      assert File.file?(cert_path)
      cert_text = File.binread(cert_path)
      assert_equal Digest::SHA256.hexdigest(cert_text), report.dig("certificate", "sha256")
      assert_includes cert_text, "namespace CapRuleRecovery"
      assert_includes cert_text, "theorem concrete_status"
      assert_includes cert_text, "theorem concrete_candidate"
      assert_includes cert_text, "NormativeStatus.unapprovedHypothesis"
    end
  end

  def test_test_vs_model_discrepancy_scenario_witness_75000
    with_cli("scenario" => "test_vs_model_discrepancy") do |code, report, out_dir, out, err|
      assert_equal 0, code, out + err
      assert_equal "verified_recovery_or_discrepancy_proved", report["status"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_equal "discrepancyDetected", report["normative_status"]
      assert_equal false, report["normative_approved"]
      assert_equal "discrepancy_detected", report["outcome"]
      assert_equal 75_000, report["witness"]
      assert_equal false, report["cross_layer_agreement"]
      assert_equal true, report["discrepancy_detected"]
      assert_equal 100_000, report.dig("layers", "testRule", "hi")
      assert_equal 50_000, report.dig("layers", "modelRule", "hi")
      assert_equal 50_000, report.dig("layers", "schemaRule", "hi")

      discrepancy = report["discrepancies"].find { |item| item["kind"] == "test_vs_model_discrepancy" }
      assert discrepancy, report["discrepancies"].inspect
      assert_equal 75_000, discrepancy["witness"]
      mismatch = report["observation_mismatches"].find { |row| row["value"] == 75_000 }
      assert mismatch, report["observation_mismatches"].inspect
      assert_equal true, mismatch["expected_valid"]
      assert_equal false, mismatch["observed_valid"]
      assert_equal false, mismatch["match"]
      assert_unknowns(report)

      cert_text = File.binread(File.join(out_dir, "cap_rule_recovery.lean"))
      assert_includes cert_text, "theorem concrete_witness"
      assert_includes cert_text, "RuleInterval.allows concreteArtifacts.testRule (75000 : Int) = true"
      assert_includes cert_text, "NormativeStatus.discrepancyDetected"
    end
  end

  def test_schema_vs_model_not_null_drift_scenario
    with_cli("scenario" => "schema_vs_model_drift") do |code, report, out_dir, out, err|
      assert_equal 0, code, out + err
      assert_equal "verified_recovery_or_discrepancy_proved", report["status"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_equal "discrepancyDetected", report["normative_status"]
      assert_equal false, report["normative_approved"]
      assert_equal "schema_vs_model_drift_detected", report["outcome"]
      assert_equal true, report.dig("layers", "modelRule", "allowNil")
      assert_equal true, report.dig("layers", "schemaRule", "notNull")
      assert_equal 1, report.dig("layers", "schemaRule", "pragma", "notnull")
      assert_equal true, report.dig("nil_probe", "model_valid_with_nil")
      assert_equal true, report.dig("nil_probe", "schema_rejected_nil")

      drift = report["discrepancies"].find { |item| item["kind"] == "schema_vs_model_not_null_drift" }
      assert drift, report["discrepancies"].inspect
      assert_equal true, drift["modelAllowsNil"]
      assert_equal true, drift["schemaNotNull"]
      assert_equal "nil", drift["witness"]
      assert_equal false, report["cross_layer_agreement"]
      assert_unknowns(report)

      cert_text = File.binread(File.join(out_dir, "cap_rule_recovery.lean"))
      assert_includes cert_text, "theorem concrete_not_null_drift"
      assert_includes cert_text, "concreteArtifacts.modelRule.allowNil = true"
      assert_includes cert_text, "concreteArtifacts.schemaRule.notNull = true"
      assert_includes cert_text, "NormativeStatus.discrepancyDetected"
    end
  end

  def test_stale_approval_after_code_edit_scenario
    with_cli("scenario" => "code_edit_invalidates_prior_approval") do |code, report, out_dir, out, err|
      assert_equal 0, code, out + err
      assert_equal "verified_recovery_or_discrepancy_proved", report["status"]
      assert_equal "proved", report.dig("certificate", "status")
      assert_equal "staleApproval", report["normative_status"]
      assert_equal false, report["normative_approved"]
      assert_equal true, report["stale_approval"]
      assert_equal "stale_approval_detected", report["outcome"]
      assert_equal true, report["edited_after_approval"]
      assert_equal true, report["artifact_digest_changed"]
      prior = report["prior_artifact_digest"]
      current = report["artifact_digest"]
      assert_match(/\A[0-9a-f]{64}\z/, prior)
      assert_match(/\A[0-9a-f]{64}\z/, current)
      refute_equal prior, current
      assert_equal prior, report["initial_artifact_digest"]
      assert_equal 100_000, report.dig("prior_layers", "modelRule", "hi")
      assert_equal 50_000, report.dig("layers", "modelRule", "hi")
      assert_equal 50_000, report.dig("layers", "testRule", "hi")
      assert_equal 50_000, report.dig("layers", "schemaRule", "hi")
      assert_equal true, report.dig("human_approval", "present")
      assert_equal false, report.dig("human_approval", "matches_digest")
      assert_equal prior, report.dig("human_approval", "approved_digest")
      assert_equal true, report["cross_layer_agreement"]
      assert_unknowns(report)

      cert_text = File.binread(File.join(out_dir, "cap_rule_recovery.lean"))
      assert_includes cert_text, "theorem concrete_stale"
      assert_includes cert_text, "NormativeStatus.staleApproval"
      assert_includes cert_text, "NormativeStatus.humanApproved"
    end
  end

  def test_human_signoff_and_stale_invalidation_after_edit
    with_cli("scenario" => "cross_layer_agreement") do |code1, report1, _dir1, out1, err1|
      assert_equal 0, code1, out1 + err1
      assert_equal "unapprovedHypothesis", report1["normative_status"]
      assert_equal false, report1["normative_approved"]
      assert_equal false, report1.dig("review_bundle", "normative_approved")
      digest1 = report1["artifact_digest"]

      with_cli(
        "scenario" => "cross_layer_agreement",
        "human_signoff_token" => digest1
      ) do |code2, report2, _dir2, out2, err2|
        assert_equal 0, code2, out2 + err2
        assert_equal "proved", report2.dig("certificate", "status")
        assert_equal "humanApproved", report2["normative_status"]
        assert_equal "human_approved", report2["outcome"]
        assert_equal true, report2["normative_approved"]
        assert_equal true, report2.dig("review_bundle", "normative_approved")
        assert_equal true, report2["approval_present"]
        assert_equal true, report2["approval_matches_digest"]
        assert_equal digest1, report2["artifact_digest"]
        assert_equal digest1, report2.dig("human_approval", "approved_digest")
        assert_unknowns(report2)
      end

      with_cli(
        "scenario" => "cross_layer_agreement",
        "human_signoff_token" => digest1,
        "test_max" => 50_000,
        "model_max" => 50_000,
        "schema_max" => 50_000
      ) do |code3, report3, _dir3, out3, err3|
        assert_equal 0, code3, out3 + err3
        assert_equal "proved", report3.dig("certificate", "status")
        refute_equal digest1, report3["artifact_digest"]
        assert_equal "staleApproval", report3["normative_status"]
        assert_equal false, report3["normative_approved"]
        assert_equal false, report3.dig("review_bundle", "normative_approved")
        assert_equal true, report3["stale_approval"]
        assert_equal true, report3["approval_present"]
        assert_equal false, report3["approval_matches_digest"]
        assert_equal digest1, report3.dig("human_approval", "approved_digest")
        assert_equal 50_000, report3.dig("layers", "modelRule", "hi")
        assert_unknowns(report3)
      end
    end
  end

  def test_tampered_lean_certificate_is_rejected
    with_cli("scenario" => "cross_layer_agreement") do |code, report, out_dir, out, err|
      assert_equal 0, code, out + err
      assert_equal "proved", report.dig("certificate", "status")
      cert_path = File.join(out_dir, "cap_rule_recovery.lean")
      assert File.file?(cert_path)
      File.open(cert_path, "ab") { |file| file.write("\ntheorem tampered : False := by sorry\n") }
      verification = RailsFormal::CapRuleRecovery.verify_certificate(out_dir)
      refute_equal "proved", verification["status"]
      refute_equal report.dig("certificate", "sha256"), verification["sha256"]
      assert_equal false, RailsFormal::CapRuleRecovery.certificate_intact?(out_dir, report)
    end
  end

  def test_cli_exit_codes
    _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, status.exitstatus

    Dir.mktmpdir do |dir|
      bad_json = File.join(dir, "bad.json")
      File.binwrite(bad_json, "{")
      _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL, bad_json, File.join(dir, "out_bad"))
      assert_equal 2, status.exitstatus

      unsupported = File.join(dir, "unsupported.json")
      File.binwrite(unsupported, JSON.generate("scenario" => "not_a_scenario"))
      _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL, unsupported, File.join(dir, "out_unsupported"))
      assert_equal 2, status.exitstatus

      valid = File.join(dir, "valid.json")
      File.binwrite(valid, JSON.generate("scenario" => "cross_layer_agreement"))
      blocker = File.join(dir, "blocker")
      File.binwrite(blocker, "not a directory")
      _out, err, status = Open3.capture3(RbConfig.ruby, TOOL, valid, blocker)
      assert_equal 1, status.exitstatus
      assert_includes err, "unknown"
    end
  end
end
