# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "sqlite3"
require "tmpdir"
require_relative "../lib/rails_formal/open_sql_triggers"

class OpenSqlTriggersTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  TOOL = File.expand_path("../tools/open_sql_triggers.rb", __dir__)
  ALWAYS_UNKNOWN_KEYS = %w[
    turing_complete_sql_triggers
    sqlite_c_engine_internals
    arbitrary_sql_equivalence
  ].freeze

  def assert_always_unknown(document)
    ALWAYS_UNKNOWN_KEYS.each do |key|
      assert_equal "unknown", document.fetch(key), "missing top-level #{key}: #{document.inspect}"
      assert_equal "unknown", document.dig("unknowns", key), "missing nested #{key}: #{document.inspect}"
    end
  end

  def assert_live_runtime(document)
    assert_equal "wal", document.fetch("journal_mode"), document.inspect
    assert_equal true, document.fetch("wal_enabled"), document.inspect
    assert_equal true, document.fetch("active_record_used"), document.inspect
    assert_equal "2.6.0", document.fetch("sqlite3_version"), document.inspect
    assert_equal "8.0.5.2", document.fetch("active_record_version"), document.inspect
    assert_equal "wal", document["journal_mode"]
  end

  def assert_proved_certificate(result, concrete_theorem)
    certificate = result.fetch("certificate")
    assert_equal "proved", certificate.fetch("status"), result.inspect
    assert_equal concrete_theorem, certificate["concrete_theorem"]
    filename = certificate.fetch("file")
    base_dir = result.fetch("output_dir")
    path = File.join(base_dir, filename)
    assert File.file?(path), "missing certificate file #{path}"
    source = File.read(path, encoding: "UTF-8")
    assert source.ascii_only?, "certificate must be pure ASCII"
    assert_includes source, "namespace OpenSqlTriggers"
    assert_includes source, concrete_theorem
    RailsFormal::OpenSqlTriggers::LEAN_THEOREMS.each do |theorem|
      assert_includes source, "theorem #{theorem}"
    end
    refute_match(/\b(sorry|admit|axiom|native_decide)\b/, source)
  end

  def run_cli(spec, raw: nil, args: nil)
    Dir.mktmpdir("w186_cli_") do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec))
      command_args = args || [spec_path, out_dir]
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
      report_path = File.join(out_dir, "open_sql_triggers_result.json")
      result_path = File.join(out_dir, "result.json")
      report = File.file?(report_path) ? JSON.parse(File.read(report_path, encoding: "UTF-8")) : nil
      duplicate = File.file?(result_path) ? JSON.parse(File.read(result_path, encoding: "UTF-8")) : nil
      yield status.exitstatus, report, duplicate, out, err, out_dir
    end
  end

  def test_before_insert_raw_sql_bypass_guard
    Dir.mktmpdir("w186_raw_") do |dir|
      result = RailsFormal::OpenSqlTriggers.analyze(
        { "scenario" => "before_insert_raw_sql_bypass_guard" }, dir
      )
      assert_equal "checked_proved", result.fetch("status"), result.inspect
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result["raw_sql_bypass"]
      assert_equal true, result["bypass_app_validation"]
      assert_equal true, result["trigger_present"]
      assert_equal true, result["rejected"]
      assert_match(
        /ActiveRecord::StatementInvalid|SQLite3::ConstraintException|SQLite3::SQLException/,
        result["rejected_error_class"].to_s
      )
      assert_includes result["rejected_message"].to_s, "negative_balance"
      assert_equal true, result["raw_sql_insert_rejected"]
      assert_equal true, result["valid_insert_accepted"]
      assert_equal true, result["invariant_preserved"]
      assert_equal 1, result["accounts_after_rejected"] + 1
      assert_equal [{ "id" => 1, "name" => "raw_valid", "balance" => 75 }],
                   result["observed_accounts"]
      assert_live_runtime(result)
      assert_proved_certificate(result, "concreteRawSqlBypassCaught")
      assert_always_unknown(result)

      db_path = File.join(dir, result.fetch("database_file"))
      assert File.file?(db_path)
      db = SQLite3::Database.new(db_path)
      begin
        assert_equal [[1, 75]], db.execute("SELECT id, balance FROM accounts ORDER BY id")
        assert_equal 1, db.get_first_value("SELECT COUNT(*) FROM sqlite_master WHERE type = 'trigger' AND name = 'accounts_before_insert_balance'").to_i
      ensure
        db.close
      end
    end
  end

  def test_after_insert_audit_log_bijection
    Dir.mktmpdir("w186_audit_") do |dir|
      result = RailsFormal::OpenSqlTriggers.analyze(
        { "scenario" => "after_insert_audit_log_bijection" }, dir
      )
      assert_equal "checked_proved", result.fetch("status"), result.inspect
      assert_equal true, result.fetch("checked")
      assert_equal true, result["triggers_present"]
      assert_equal true, result["bijection_initial"]
      assert_equal true, result["bijection_final"]
      assert_equal true, result["bijection"]
      assert_equal 4, result["account_count"]
      assert_equal 4, result["audit_count"]
      assert_equal [1, 2, 3, 4], result["account_ids"]
      assert_equal [1, 2, 3, 4], result["audit_account_ids"]
      assert_equal true, result["ids_match"]
      assert_equal true, result["balances_match"]
      assert_equal true, result["aborted_insert_rejected"]
      assert_equal true, result["aborted_insert_left_no_audit_row"]
      assert_equal result["accounts_after_abort"], result["audit_log_after_abort"]
      assert_live_runtime(result)
      assert_proved_certificate(result, "concreteAuditBijectionPreserved")
      assert_always_unknown(result)
    end
  end

  def test_bounded_cascade_update
    Dir.mktmpdir("w186_cascade_") do |dir|
      result = RailsFormal::OpenSqlTriggers.analyze(
        { "scenario" => "bounded_cascade_update" }, dir
      )
      assert_equal "checked_proved", result.fetch("status"), result.inspect
      assert_equal true, result.fetch("checked")
      assert_equal true, result["triggers_present"]
      assert_equal [["accounts", "mirrors"]], result["trigger_graph_edges"]
      assert_equal 1, result["trigger_depth"]
      assert_equal true, result["acyclic"]
      assert_equal [[1, 100]], result["mirror_after_insert"]
      assert_equal [[1, 250]], result["mirror_after_update"]
      assert_equal [[1, 250]], result["account_after_update"]
      assert_equal true, result["insert_synced"]
      assert_equal true, result["update_synced"]
      assert_equal true, result["mirror_synced"]
      assert_includes result["account_triggers"], "accounts_after_update_mirror"
      assert_live_runtime(result)
      assert_proved_certificate(result, "concreteBoundedCascadeSyncs")
      assert_always_unknown(result)
    end
  end

  def test_cyclic_recursive_trigger_refuted
    Dir.mktmpdir("w186_cycle_") do |dir|
      result = RailsFormal::OpenSqlTriggers.analyze(
        { "scenario" => "cyclic_recursive_trigger_refuted" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal true, result.fetch("refuted")
      assert_equal false, result.fetch("checked")
      assert_equal true, result["recursive_triggers"]
      assert_equal 2, result["trigger_count"]
      assert_equal true, result["cycle_detected"]
      assert_equal true, result["recursion_error"]
      assert_match(/too many levels of trigger recursion/i, result["error_message"].to_s)
      assert_equal true, result["rolled_back"]
      assert_equal 0, result["table_a_rows_after_error"]
      assert_equal 0, result["table_b_rows_after_error"]
      assert_equal [["table_a", "table_b"], ["table_b", "table_a"]],
                   result["trigger_graph_edges"]
      assert_live_runtime(result)
      assert_proved_certificate(result, "concreteCyclicTriggerNontermination")
      assert_always_unknown(result)
    end
  end

  def test_unmodeled_sql_udf_fails_closed
    Dir.mktmpdir("w186_udf_") do |dir|
      result = RailsFormal::OpenSqlTriggers.analyze(
        { "scenario" => "unmodeled_sql_udf" }, dir
      )
      assert_equal "unknown", result.fetch("status"), result.inspect
      assert_equal "unknown", result.fetch("model_status")
      assert_equal false, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("fail_closed")
      assert_equal true, result["has_unmodeled_udf_or_extension"]
      assert_equal true, result["hasUnmodeledUdfOrExtension"]
      assert_equal "w186_unmodeled_risk", result["udf_name"]
      assert_equal true, result["udf_trigger_present"]
      assert_equal 41, result["udf_probe_result"]
      assert_equal "unmodeled_sql_udf_or_extension", result["reason"]
      assert_live_runtime(result)
      assert_equal "proved", result.dig("certificate", "status"), result.inspect
      assert_proved_certificate(result, "concreteUnmodeledUdfFailsClosed")
      assert_always_unknown(result)
    end
  end

  def test_tampered_lean_certificate_rejected
    Dir.mktmpdir("w186_tamper_") do |dir|
      result = RailsFormal::OpenSqlTriggers.analyze(
        { "scenario" => "before_insert_raw_sql_bypass_guard" }, dir
      )
      cert_path = File.join(dir, result.dig("certificate", "file"))
      source = File.read(cert_path, encoding: "UTF-8")

      forbidden = source.sub(
        "theorem concreteBeforeInsertGuardRejectsNegative :",
        "theorem tamperedSorry : False := by sorry\n\ntheorem concreteBeforeInsertGuardRejectsNegative :"
      )
      rejected = RailsFormal::OpenSqlTriggers.verify_certificate(
        dir, "tampered_forbidden.lean", forbidden,
        expected_theorems: RailsFormal::OpenSqlTriggers::LEAN_THEOREMS
      )
      assert_equal "unknown", rejected.fetch("status"), rejected.inspect
      assert_equal "forbidden_proof_token", rejected.fetch("reason")

      false_source = source.sub(
        "def concreteRejectedBalance : Int := (-25 : Int)",
        "def concreteRejectedBalance : Int := (25 : Int)"
      )
      refute_equal source, false_source
      false_result = RailsFormal::OpenSqlTriggers.verify_certificate(
        dir, "tampered_proof.lean", false_source,
        expected_theorems: RailsFormal::OpenSqlTriggers::LEAN_THEOREMS
      )
      assert_equal "unknown", false_result.fetch("status"), false_result.inspect

      missing = RailsFormal::OpenSqlTriggers.verify_certificate(
        dir, "missing_theorem.lean", source,
        expected_theorems: ["theorem_that_does_not_exist"]
      )
      assert_equal "unknown", missing.fetch("status")
      assert_equal "missing_expected_theorem", missing.fetch("reason")
      assert_includes missing.fetch("missing_theorems"), "theorem_that_does_not_exist"
    end
  end

  def test_cli_exit_codes_and_outputs
    run_cli({ "scenario" => "before_insert_raw_sql_bypass_guard" }) do |code, report, duplicate, out, err, out_dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal report, duplicate
      assert_equal "checked_proved", report.fetch("status")
      assert_equal true, report.fetch("checked")
      assert File.file?(File.join(out_dir, "open_sql_triggers.lean"))
      assert_always_unknown(report)
    end

    run_cli({ "scenario" => "cyclic_recursive_trigger_refuted" }) do |code, report, _duplicate, out, err, _out_dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "refuted", report.fetch("status")
      assert_equal true, report.fetch("refuted")
      assert_equal "proved", report.dig("certificate", "status")
      assert_always_unknown(report)
    end

    run_cli({ "scenario" => "unmodeled_sql_udf" }) do |code, report, _duplicate, out, err, _out_dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "unknown", report.fetch("status")
      assert_equal true, report.fetch("fail_closed")
      assert_always_unknown(report)
    end

    run_cli(nil, args: []) do |code, report, _duplicate, _out, _err, _out_dir|
      assert_equal 2, code
      assert_nil report
    end

    run_cli(nil, raw: "{bad json") do |code, report, _duplicate, _out, _err, _out_dir|
      assert_equal 2, code
      assert_nil report
    end

    run_cli({ "scenario" => "unsupported_scenario" }) do |code, report, _duplicate, out, err, _out_dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "unknown", report.fetch("status")
      assert_always_unknown(report)
    end
  end
end
