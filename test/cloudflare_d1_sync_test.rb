# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/cloudflare_d1_sync"

class CloudflareD1SyncTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  TOOL = File.join(ROOT, "tools", "cloudflare_d1_sync.rb")
  LEAN_FILE = File.join(ROOT, "Rails", "CloudflareD1Sync.lean")

  EMAIL_PATTERN = /[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/
  UUID_PATTERN = /[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}/
  ACCOUNT_ID_PATTERN = /\b[0-9a-fA-F]{32}\b/

  EXPECTED_BOUNDARIES = {
    "cloudflare_edge_network_partitions" => "unknown",
    "d1_read_replica_eventual_consistency" => "unknown",
    "live_postgresql_server_execution" => "blocked_not_installed"
  }.freeze

  SCENARIO_EXPECTATIONS = {
    "d1_atomic_batch_rollback" => {
      status: "checked", exit_code: 0, checked: true, refuted: false,
      concrete_theorem: "concreteAtomicBatchRollback"
    },
    "d1_idempotent_inbox_dedup" => {
      status: "checked", exit_code: 0, checked: true, refuted: false,
      concrete_theorem: "concreteIdempotentInboxAtMostOnce"
    },
    "d1_recursive_cte_hierarchy" => {
      status: "checked", exit_code: 0, checked: true, refuted: false,
      concrete_theorem: "concreteRecursiveCteHierarchy"
    },
    "d1_unbatched_partial_write_counterexample" => {
      status: "refuted", exit_code: 1, checked: false, refuted: true,
      concrete_theorem: "concreteUnbatchedPartialWriteCounterexample"
    },
    "d1_edge_replica_lag_fail_closed" => {
      status: "unknown", exit_code: 1, checked: false, refuted: false,
      concrete_theorem: "concreteEdgeReplicaLagFailsClosed"
    }
  }.freeze

  def self.local_reports
    @local_reports ||= begin
      Dir.mktmpdir("w201_test_") do |tmp|
        SCENARIO_EXPECTATIONS.keys.to_h do |scenario|
          spec_path = File.join(tmp, "#{scenario}.json")
          out_dir = File.join(tmp, "out_#{scenario}")
          File.binwrite(spec_path, JSON.generate("scenario" => scenario, "mode" => "local"))
          stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, spec_path, out_dir)
          report_path = File.join(out_dir, "report.json")
          raw = File.binread(report_path).force_encoding("UTF-8")
          certificate_path = File.join(out_dir, RailsFormal::CloudflareD1Sync::CERT_FILENAME)
          certificate_source =
            File.exist?(certificate_path) ? File.read(certificate_path, encoding: "UTF-8") : ""
          [scenario, {
            exit_code: status.exitstatus,
            stdout: stdout.to_s.dup.force_encoding("UTF-8").scrub,
            stderr: stderr.to_s.dup.force_encoding("UTF-8").scrub,
            raw: raw,
            report: JSON.parse(raw),
            certificate_source: certificate_source
          }]
        end
      end
    end
  end

  def local_reports
    self.class.local_reports
  end

  def refute_sensitive(text, pattern, label)
    assert !text.to_s.match?(pattern), "#{label} leakage detected in generated output"
  end

  def test_lean_module_compiles_cleanly_without_forbidden_tokens_or_non_ascii
    bytes = File.binread(LEAN_FILE).bytes
    non_ascii = bytes.count { |byte| byte > 127 }
    assert_equal 0, non_ascii, "Lean module must contain only ASCII bytes"

    source = File.binread(LEAN_FILE).force_encoding("UTF-8")
    forbidden = /\b(sorry|admit|axiom|native_decide|partial)\b/
    assert !source.match?(forbidden), "forbidden proof token found in Lean module"

    RailsFormal::CloudflareD1Sync::LEAN_THEOREMS.each do |theorem_name|
      assert source.match?(/^\s*theorem\s+#{Regexp.escape(theorem_name)}\b/),
             "missing expected theorem #{theorem_name}"
    end

    stdout, stderr, status = Open3.capture3("lean", LEAN_FILE)
    assert_equal 0, status.exitstatus, "lean exited non-zero"
    assert_equal "", stdout.to_s.strip, "lean emitted warnings or output"
    assert_equal "", stderr.to_s.strip, "lean emitted stderr"
  end

  def test_all_five_scenarios_execute_on_local_wrangler_and_verify_certificates
    reports = local_reports
    assert_equal SCENARIO_EXPECTATIONS.keys.sort, reports.keys.sort

    SCENARIO_EXPECTATIONS.each do |scenario, expected|
      entry = reports.fetch(scenario)
      report = entry[:report]

      assert_equal expected[:exit_code], entry[:exit_code], "#{scenario} CLI exit code"
      assert_equal scenario, report["scenario"]
      assert_equal expected[:status], report["status"], "#{scenario} status"
      assert_equal expected[:status], report["model_status"], "#{scenario} model status"
      assert_equal expected[:checked], report["checked"], "#{scenario} checked flag"
      assert_equal expected[:refuted], report["refuted"], "#{scenario} refuted flag"
      assert_equal expected[:refuted], report["counterexample"], "#{scenario} counterexample flag"

      assert_equal true, report["sql_executed_via_wrangler"]
      assert_equal "wrangler_d1_local_sqlite", report["database_engine"]
      assert_equal true, report["local_d1_sqlite_engine"]
      assert_equal false, report["remote_d1_edge_database"]
      assert_equal false, report["remote_ephemeral_db_created"]
      assert_equal false, report["remote_ephemeral_db_deleted"]
      assert_nil report["remote_cleanup_ok"]
      assert_nil report["remote_delete_exit_code"]
      assert_equal "wrangler.cmd", report["wrangler_executable"] if Gem.win_platform?
      assert report["wrangler_version"].to_s.match?(/\A\d+\.\d+\.\d+/), "wrangler version recorded"

      certificate = report.fetch("certificate")
      assert_equal "proved", certificate["status"], "#{scenario} certificate status"
      assert_equal RailsFormal::CloudflareD1Sync::CERT_FILENAME, certificate["file"]
      assert_equal expected[:concrete_theorem], certificate["concrete_theorem"]
      assert_equal 64, certificate["sha256"].to_s.length
      assert_equal true, report["account_id_redacted"]

      assert_includes entry[:certificate_source],
                      "theorem #{expected[:concrete_theorem]}"
      RailsFormal::CloudflareD1Sync::LEAN_THEOREMS.each do |theorem_name|
        assert_includes entry[:certificate_source], "theorem #{theorem_name}"
      end
    end

    atomic = reports.fetch("d1_atomic_batch_rollback")[:report]
    assert_equal true, atomic["trigger_present"]
    assert_equal 1, atomic["trigger_count"]
    assert_equal true, atomic["valid_insert_committed"]
    assert_equal true, atomic["negative_rejected"]
    assert_equal true, atomic["batch_rolled_back"]
    assert_equal atomic["rows_after_valid"], atomic["rows_after_failed_batch"]
    refute atomic["rows_after_valid"].empty?

    idempotent = reports.fetch("d1_idempotent_inbox_dedup")[:report]
    assert_equal 1, idempotent["effects"]
    assert_equal 1, idempotent["total_inbox"]
    assert_equal true, idempotent["duplicate_ignored"]
    assert_equal true, idempotent["unique_event_key_enforced"]
    assert_equal idempotent["expected_balance"], idempotent["balance"]

    cte = reports.fetch("d1_recursive_cte_hierarchy")[:report]
    assert_equal true, cte["matches_lean_model"]
    observed_rows = cte["hierarchy_rows"].map { |row| [row["id"], row["depth"]] }
    assert_equal [[1, 0], [2, 1], [3, 1], [4, 2], [5, 3]], observed_rows
    assert_equal [1, 2, 3, 4, 5], cte["lean_model_reached_ids"]
    assert_equal 3, cte["d1_max_depth"]

    unbatched = reports.fetch("d1_unbatched_partial_write_counterexample")[:report]
    assert_equal true, unbatched["counterexample"]
    assert_equal true, unbatched["call1_committed"]
    assert_equal true, unbatched["call2_failed"]
    assert_equal true, unbatched["partial_write_persisted"]
    assert_equal unbatched["rows_after_call1"], unbatched["rows_after_call2"]
    refute_equal 0, unbatched["call2_exit_code"]

    edge = reports.fetch("d1_edge_replica_lag_fail_closed")[:report]
    assert_equal "unknown", edge["lean_verdict"]
    assert_equal true, edge["fail_closed"]
    assert_equal true, edge["requires_global_linearizability_without_bookmark"]
    assert_equal false, edge["has_session_bookmark"]
    assert_equal true, edge["edge_probe_ok"]
  end

  def test_required_unknown_boundaries_are_preserved
    local_reports.each_value do |entry|
      report = entry[:report]
      scenario = report["scenario"]
      EXPECTED_BOUNDARIES.each do |key, value|
        assert_equal value, report[key], "#{scenario} boundary #{key}"
      end
      assert_equal EXPECTED_BOUNDARIES, report["unknowns"], "#{scenario} unknowns map"
      assert_equal true, report["account_id_redacted"], "#{scenario} account redaction flag"
    end
  end

  def test_generated_json_reports_and_cli_output_have_zero_pii_leakage
    home = Dir.home.to_s
    home_forward = home.tr("\\", "/")
    local_reports.each_value do |entry|
      [entry[:raw], entry[:stdout], entry[:stderr]].each do |text|
        refute_sensitive(text, EMAIL_PATTERN, "email")
        refute_sensitive(text, UUID_PATTERN, "uuid")
        refute_sensitive(text, ACCOUNT_ID_PATTERN, "account id")
        unless home.empty?
          assert !text.include?(home), "home directory path leaked in generated output"
          assert !text.include?(home_forward), "home directory path leaked in generated output"
        end
      end
      refute_sensitive(entry[:certificate_source], EMAIL_PATTERN, "email")
      refute_sensitive(entry[:certificate_source], UUID_PATTERN, "uuid")
      refute_sensitive(entry[:certificate_source], ACCOUNT_ID_PATTERN, "account id")
    end
  end

  def test_tampered_lean_certificates_are_rejected
    entry = local_reports.fetch("d1_atomic_batch_rollback")
    source = entry[:certificate_source]
    refute_equal "", source
    expected_theorems =
      RailsFormal::CloudflareD1Sync::LEAN_THEOREMS + ["concreteAtomicBatchRollback"]
    runner = RailsFormal::CloudflareD1Sync::Runner.new(
      "scenario" => "d1_atomic_batch_rollback", "mode" => "local"
    )

    Dir.mktmpdir("w201_tamper_") do |dir|
      sorry_source = source.sub(
        /(theorem concreteAtomicBatchRollback[\s\S]*?):= by\s*decide/m,
        "\\1:= by\n  sorry"
      )
      refute_equal source, sorry_source
      sorry_result = runner.send(
        :verify_certificate, dir, "tampered_sorry.lean", sorry_source,
        expected_theorems: expected_theorems
      )
      assert_equal "unknown", sorry_result["status"]
      assert_equal "forbidden_proof_token", sorry_result["reason"]

      axiom_source = "#{source}\naxiom forgedCertificate : False\n"
      axiom_result = runner.send(
        :verify_certificate, dir, "tampered_axiom.lean", axiom_source,
        expected_theorems: expected_theorems
      )
      assert_equal "unknown", axiom_result["status"]
      assert_equal "forbidden_proof_token", axiom_result["reason"]

      missing_source = source.sub(/\ntheorem concreteAtomicBatchRollback[\s\S]*\z/, "\n")
      refute_equal source, missing_source
      missing_result = runner.send(
        :verify_certificate, dir, "tampered_missing.lean", missing_source,
        expected_theorems: expected_theorems
      )
      assert_equal "unknown", missing_result["status"]
      assert_equal "missing_expected_theorem", missing_result["reason"]

      invalid_source = source.sub(
        /(theorem concreteAtomicBatchRollback[\s\S]*?):= by\s*decide/m,
        "\\1:= by\n  exact (by contradiction)"
      )
      refute_equal source, invalid_source
      invalid_result = runner.send(
        :verify_certificate, dir, "tampered_invalid.lean", invalid_source,
        expected_theorems: expected_theorems
      )
      assert_equal "unknown", invalid_result["status"]
      refute_equal "proved", invalid_result["status"]
    end
  end

  def test_cli_exit_codes_for_checked_refuted_unknown_and_bad_args
    reports = local_reports
    assert_equal 0, reports.fetch("d1_atomic_batch_rollback")[:exit_code]
    assert_equal 0, reports.fetch("d1_idempotent_inbox_dedup")[:exit_code]
    assert_equal 0, reports.fetch("d1_recursive_cte_hierarchy")[:exit_code]
    assert_equal 1, reports.fetch("d1_unbatched_partial_write_counterexample")[:exit_code]
    assert_equal 1, reports.fetch("d1_edge_replica_lag_fail_closed")[:exit_code]

    _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, status.exitstatus, "missing CLI arguments must exit 2"

    Dir.mktmpdir("w201_cli_") do |dir|
      bad_scenario_spec = File.join(dir, "bad_scenario.json")
      File.binwrite(bad_scenario_spec, JSON.generate("scenario" => "unknown_scenario_name"))
      _out2, _err2, status2 = Open3.capture3(
        RbConfig.ruby, TOOL, bad_scenario_spec, File.join(dir, "out_scenario")
      )
      assert_equal 2, status2.exitstatus, "unsupported scenario must exit 2"

      bad_json_spec = File.join(dir, "bad_json.json")
      File.binwrite(bad_json_spec, "{not-json")
      _out3, _err3, status3 = Open3.capture3(
        RbConfig.ruby, TOOL, bad_json_spec, File.join(dir, "out_json")
      )
      assert_equal 2, status3.exitstatus, "malformed spec JSON must exit 2"
    end
  end
end
