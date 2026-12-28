# frozen_string_literal: true
require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"
require "sqlite3"
require_relative "../lib/rails_formal/deep_rails_fullstack"

class DeepRailsFullstackTest < Minitest::Test
  UNKNOWN_FIELDS = %w[
    arbitrary_unseen_rails_app_without_spec
    unbounded_third_party_gem_internals
    normative_business_intent_auto_approval
  ].freeze

  LAYER_KEYS = %w[
    layer1_routing
    layer2_auth_csrf
    layer3_strong_params
    layer4_controller_policy
    layer5_model_validations
    layer6_db_constraints_trigger
    layer7_outbox_idempotent
  ].freeze

  SCENARIOS = %w[
    full_seven_layer_safe_request
    csrf_auth_bypass_counterexample
    mass_assignment_bypass_counterexample
    raw_sql_bypass_caught_by_layer6_trigger
    arbitrary_unseen_rails_app_fail_closed
  ].freeze

  TOOL = File.expand_path("../tools/deep_rails_fullstack.rb", __dir__)

  def assert_unknowns(report)
    UNKNOWN_FIELDS.each do |key|
      assert_equal "unknown", report[key], "missing unknown boundary #{key}: #{report.inspect}"
      assert_equal "unknown", report.dig("unknowns", key)
    end
    assert_equal false, report["normative_approved"]
    assert_equal false, report.dig("unknowns", "normative_approved")
  end

  def assert_live_rails_wal(report)
    assert_equal "activerecord", report["runtime"]
    assert_match(/\A8\./, report["active_record_version"])
    assert_match(/\A2\.6\./, report["sqlite3_version"])
    assert_equal "ActionController::Parameters", report["strong_params_engine"]
    assert_equal "wal", report["journal_mode"]
    assert_equal true, report["wal_enabled"]
    assert_equal true, report["trigger_present"]
    assert_includes report["tables_present"], "orders"
    assert_includes report["tables_present"], "outbox_events"
    assert_includes report["tables_present"], "job_inbox"
    assert_equal false, report["sql_text_stored"]
    refute_includes JSON.generate(report), "INSERT INTO orders"
    refute_includes JSON.generate(report), "INSERT OR IGNORE INTO job_inbox"
  end

  def run_cli(spec, raw: nil)
    Dir.mktmpdir do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec))
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, spec_path, out_dir)
      report_path = File.join(out_dir, "report.json")
      report = File.file?(report_path) ? JSON.parse(File.binread(report_path)) : nil
      lean_path = File.join(out_dir, "deep_rails_fullstack.lean")
      yield status.exitstatus, report, lean_path, out, err, out_dir
    end
  end

  def sqlite_rows(path)
    db = SQLite3::Database.new(path)
    rows = db.execute(
      "SELECT amount, admin, role, approved_by, request_key, tenant_id, actor_tenant, " \
      "state_from, state_to FROM orders ORDER BY id"
    )
    db.close
    rows.map do |amount, admin, role, approved_by, key, tenant_id, actor_tenant, sf, st|
      {
        "amount" => amount,
        "admin" => admin == 1,
        "role" => role == 1,
        "approved_by" => approved_by == 1,
        "key" => key,
        "tenant_id" => tenant_id,
        "actor_tenant" => actor_tenant,
        "state_from" => sf,
        "state_to" => st
      }
    end
  end

  def test_full_seven_layer_safe_request_live_rails_wal_and_lean_certificate
    spec = { "scenario" => "full_seven_layer_safe_request" }
    run_cli(spec) do |code, report, lean_path, out, err, out_dir|
      assert_equal 0, code, out + err
      assert report, "report.json missing"
      assert_equal "checked", report["status"], report.inspect
      assert_equal "checked", report["model_status"]
      assert_equal true, report["checked"]
      assert_equal false, report["refuted"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal "bounded_fullstack_checked", report["whole_app_status"]
      assert_live_rails_wal(report)
      assert_equal true, report["active_record_used"]
      assert_equal true, report["executed"]
      assert_equal true, report["accepted"]
      assert_equal true, report["persisted"]
      assert_equal true, report["routed"]
      assert_equal true, report["auth_checked"]
      assert_equal true, report["auth_passed"]
      assert_equal true, report["csrf_passed"]
      assert_equal true, report["policy_passed"]
      assert_equal true, report["model_passed"]
      assert_equal true, report["model_validation_enforced"]
      assert_equal true, report["unpermitted_params_dropped"]
      assert_equal false, report.dig("sanitized_params", "admin")
      assert_equal false, report.dig("sanitized_params", "role")
      assert_equal false, report.dig("sanitized_params", "approved_by")
      assert_equal true, report["full_seven_layer_safe"]
      assert_equal true, report["layers_checked"]
      assert_equal true, report["layers_proved"]
      assert_equal true, report["duplicate_dispatch_deduped"]
      assert_equal 1, report.dig("consumer_after", "effects")
      assert_equal [2], report.dig("consumer_after", "processed_keys")
      assert_equal 1, report["job_inbox_rows"]
      assert_equal 1, report["outbox_events"]
      assert_equal 1, report["row_count"]
      assert_equal 0, report["negative_balance_rows"]
      LAYER_KEYS.each do |layer|
        assert_equal "proved", report["layers"][layer], "#{layer}: #{report.inspect}"
        assert_equal "proved", report.dig("layer_details", layer, "status")
        assert_equal true, report.dig("layer_details", layer, "proved")
      end
      assert_equal true, report.dig("notification_counts", "sql").positive?
      assert_equal true, report.dig("notification_counts", "insert").positive?
      assert_equal true, report.dig("notification_counts", "transaction").positive?
      assert_equal true, report.dig("notification_counts", "outbox_insert").positive?
      assert_equal true, report.dig("notification_counts", "job_inbox_insert").positive?
      assert_equal(
        {
          "amount" => 100, "admin" => false, "role" => false, "approved_by" => false,
          "key" => 2, "tenant_id" => 1, "actor_tenant" => 1,
          "state_from" => "draft", "state_to" => "confirmed"
        },
        report["observed"]
      )
      assert_unknowns(report)
      assert File.file?(lean_path)
      lean = File.read(lean_path)
      assert_includes lean, "concreteSevenLayerSafe"
      assert_includes lean, "seven_layer_assume_guarantee_end_to_end_safe"
      assert_includes lean, "AssumeGuaranteeContract concreteConfig concreteContract"
      refute_includes lean, "sorry"
      refute_includes lean, "native_decide"
      rows = sqlite_rows(File.join(out_dir, "deep_rails_fullstack.sqlite3"))
      assert_equal 1, rows.size
      assert_equal false, rows.first["admin"]
      assert_equal false, rows.first["role"]
      assert_equal false, rows.first["approved_by"]
      assert_equal 100, rows.first["amount"]
    end
  end

  def test_csrf_auth_bypass_counterexample_refuted_with_proved_certificate
    spec = { "scenario" => "csrf_auth_bypass_counterexample" }
    run_cli(spec) do |code, report, lean_path, out, err, out_dir|
      assert_equal 1, code, out + err
      assert_equal "refuted", report["status"], report.inspect
      assert_equal true, report["refuted"]
      assert_equal false, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_live_rails_wal(report)
      assert_equal true, report["active_record_used"]
      assert_equal false, report.dig("config", "layer2_auth_csrf_enabled")
      assert_equal false, report.dig("config", "auth_filter_enabled")
      assert_equal false, report.dig("request", "authenticated")
      assert_equal false, report.dig("request", "csrf_valid")
      assert_equal true, report["auth_bypassed"]
      assert_equal true, report["csrf_bypassed"]
      assert_equal false, report["auth_checked"]
      assert_equal true, report["csrf_bypass_reproduced"]
      assert_equal true, report["auth_bypass_reproduced"]
      assert_equal true, report["bypass_reproduced"]
      assert_equal true, report["counterexample_reproduced"]
      assert_equal true, report["accepted"]
      assert_equal true, report["persisted"]
      assert_equal "missing", report["layers"]["layer2_auth_csrf"]
      assert_equal false, report["layers_proved"]
      assert_equal "bounded_counterexample_refuted", report["whole_app_status"]
      assert_unknowns(report)
      lean = File.read(lean_path)
      assert_includes lean, "concreteCsrfAuthBypass"
      assert_includes lean, "missing_csrf_or_auth_bypass_counterexample"
      assert_includes lean, "Not (GlobalSafety concreteContract concreteAccepted"
      rows = sqlite_rows(File.join(out_dir, "deep_rails_fullstack.sqlite3"))
      assert_equal 1, rows.size
      assert_equal 100, rows.first["amount"]
    end
  end

  def test_mass_assignment_counterexample_refuted_with_proved_certificate
    spec = { "scenario" => "mass_assignment_bypass_counterexample" }
    run_cli(spec) do |code, report, lean_path, out, err, out_dir|
      assert_equal 1, code, out + err
      assert_equal "refuted", report["status"], report.inspect
      assert_equal true, report["refuted"]
      assert_equal false, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_live_rails_wal(report)
      assert_equal true, report["active_record_used"]
      assert_equal false, report.dig("config", "layer3_strong_params_enabled")
      assert_equal false, report.dig("config", "strong_params_enabled")
      assert_equal true, report.dig("request", "admin")
      assert_equal true, report.dig("request", "role")
      assert_equal true, report["mass_assignment_reproduced"]
      assert_equal true, report["privilege_escalation_reproduced"]
      assert_equal true, report["counterexample_reproduced"]
      assert_equal true, report["accepted"]
      assert_equal true, report["persisted"]
      assert_equal "missing", report["layers"]["layer3_strong_params"]
      assert_equal false, report["layers_proved"]
      assert_equal "bounded_counterexample_refuted", report["whole_app_status"]
      assert_equal true, report.dig("observed", "admin")
      assert_equal true, report.dig("observed", "role")
      assert_equal true, report.dig("observed", "approved_by")
      assert_unknowns(report)
      lean = File.read(lean_path)
      assert_includes lean, "concreteMassAssignmentEscalation"
      assert_includes lean, "mass_assignment_privilege_escalation_counterexample"
      assert_includes lean, "Not (GlobalSafety concreteContract concreteAccepted"
      rows = sqlite_rows(File.join(out_dir, "deep_rails_fullstack.sqlite3"))
      assert_equal 1, rows.size
      assert_equal true, rows.first["admin"]
      assert_equal true, rows.first["role"]
      assert_equal true, rows.first["approved_by"]
    end
  end

  def test_raw_sql_bypass_caught_by_layer6_trigger_checked
    spec = { "scenario" => "raw_sql_bypass_caught_by_layer6_trigger" }
    run_cli(spec) do |code, report, lean_path, out, err, out_dir|
      assert_equal 0, code, out + err
      assert_equal "checked", report["status"], report.inspect
      assert_equal true, report["checked"]
      assert_equal false, report["refuted"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal "bounded_defense_in_depth_checked", report["whole_app_status"]
      assert_live_rails_wal(report)
      assert_equal false, report.dig("config", "layer5_model_validations_enabled")
      assert_equal true, report["layer5_validation_would_reject"]
      assert_equal true, report["raw_sql_rejected"]
      assert_equal true, report["trigger_fired"]
      assert_equal true, report["raw_sql_bypass_caught"]
      assert_equal true, report["defense_in_depth_verified"]
      assert_equal "bypassed", report["layers"]["layer5_model_validations"]
      assert_equal "proved", report["layers"]["layer6_db_constraints_trigger"]
      assert_equal 0, report["negative_balance_rows"]
      assert_equal 0, report["row_count"]
      assert_equal false, report["accepted"]
      assert_equal false, report["persisted"]
      assert_equal "Layer 6 BEFORE INSERT trigger rejected negative balance",
                   report["failure_message"]
      assert_unknowns(report)
      lean = File.read(lean_path)
      assert_includes lean, "concreteRawSqlBypassCaughtByTrigger"
      assert_includes lean, "db_trigger_defense_in_depth_blocks_raw_sql_bypass"
      assert_includes lean, "rawSqlInsert concreteConfig concreteDb concreteRequest = none"
      rows = sqlite_rows(File.join(out_dir, "deep_rails_fullstack.sqlite3"))
      assert_empty rows
    end
  end

  def test_arbitrary_unseen_rails_app_fails_closed_unknown
    spec = { "scenario" => "arbitrary_unseen_rails_app_fail_closed" }
    run_cli(spec) do |code, report, lean_path, out, err, _out_dir|
      assert_equal 1, code, out + err
      assert_equal "unknown", report["status"], report.inspect
      assert_equal "unknown", report["model_status"]
      assert_equal false, report["checked"]
      assert_equal false, report["refuted"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal "unknown", report["whole_app_status"]
      assert_equal true, report["fail_closed"]
      assert_equal false, report["has_explicit_spec"]
      assert_equal false, report.dig("config", "has_explicit_spec")
      assert_equal "has_explicit_spec_false", report["fail_closed_reason"]
      assert_equal false, report["executed"]
      assert_equal false, report["accepted"]
      assert_equal false, report["persisted"]
      assert_equal "wal", report["journal_mode"]
      assert_equal true, report["wal_enabled"]
      LAYER_KEYS.each do |layer|
        assert_equal "unknown", report["layers"][layer]
      end
      assert_unknowns(report)
      lean = File.read(lean_path)
      assert_includes lean, "concreteUnseenRailsAppFailClosed"
      assert_includes lean, "arbitrary_unseen_rails_app_without_spec_fails_closed"
      assert_includes lean, "FullstackVerdict.unknown"
      assert_includes lean, "Not (gateVerdict concreteHasExplicitSpec concreteClosedCodebase"
    end
  end

  def test_all_scenarios_live_wal_and_always_emit_unknown_boundaries
    SCENARIOS.each do |scenario|
      Dir.mktmpdir do |dir|
        report = RailsFormal::DeepRailsFullstack.run({ "scenario" => scenario }, dir)
        assert_equal scenario, report["scenario"]
        assert_equal "wal", report["journal_mode"], scenario
        assert_equal true, report["wal_enabled"], scenario
        assert_equal true, report["trigger_present"], scenario
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
        assert_unknowns(report)
      end
    end
  end

  def test_explicit_spec_false_on_fixed_scenario_fails_closed_unknown
    Dir.mktmpdir do |dir|
      report = RailsFormal::DeepRailsFullstack.run(
        { "scenario" => "full_seven_layer_safe_request", "has_explicit_spec" => false },
        dir
      )
      assert_equal "unknown", report["status"]
      assert_equal false, report["checked"]
      assert_equal true, report["fail_closed"]
      assert_equal "has_explicit_spec_false", report["fail_closed_reason"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_unknowns(report)
    end
  end

  def test_tampered_lean_certificates_are_rejected
    Dir.mktmpdir do |dir|
      report = RailsFormal::DeepRailsFullstack.run(
        { "scenario" => "full_seven_layer_safe_request" }, dir
      )
      assert_equal "checked", report["status"]
      tampered = JSON.parse(JSON.generate(report))
      tampered["observed"]["amount"] += 1
      cert = RailsFormal::GenAudit.verify(
        dir,
        "tampered_safe.lean",
        RailsFormal::DeepRailsFullstack.lean(tampered)
      )
      assert_equal "unknown", cert["status"], cert.inspect
    end

    Dir.mktmpdir do |dir|
      report = RailsFormal::DeepRailsFullstack.run(
        { "scenario" => "mass_assignment_bypass_counterexample" }, dir
      )
      assert_equal "refuted", report["status"]
      tampered = JSON.parse(JSON.generate(report))
      tampered["observed"]["admin"] = false
      cert = RailsFormal::GenAudit.verify(
        dir,
        "tampered_mass_assignment.lean",
        RailsFormal::DeepRailsFullstack.lean(tampered)
      )
      assert_equal "unknown", cert["status"], cert.inspect
    end

    Dir.mktmpdir do |dir|
      report = RailsFormal::DeepRailsFullstack.run(
        { "scenario" => "raw_sql_bypass_caught_by_layer6_trigger" }, dir
      )
      assert_equal "checked", report["status"]
      tampered = JSON.parse(JSON.generate(report))
      tampered["request"]["amount"] = 50
      cert = RailsFormal::GenAudit.verify(
        dir,
        "tampered_raw_sql.lean",
        RailsFormal::DeepRailsFullstack.lean(tampered)
      )
      assert_equal "unknown", cert["status"], cert.inspect
    end

    Dir.mktmpdir do |dir|
      report = RailsFormal::DeepRailsFullstack.run(
        { "scenario" => "arbitrary_unseen_rails_app_fail_closed" }, dir
      )
      assert_equal "unknown", report["status"]
      tampered = JSON.parse(JSON.generate(report))
      tampered["has_explicit_spec"] = true
      tampered["config"]["has_explicit_spec"] = true
      cert = RailsFormal::GenAudit.verify(
        dir,
        "tampered_unseen.lean",
        RailsFormal::DeepRailsFullstack.lean(tampered)
      )
      assert_equal "unknown", cert["status"], cert.inspect
    end
  end

  def test_cli_bad_arguments_and_invalid_specs_exit_two_without_creating_output
    _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL)
    assert_equal 2, status.exitstatus
    _out, _err, status = Open3.capture3(RbConfig.ruby, TOOL, "only_one_argument")
    assert_equal 2, status.exitstatus

    Dir.mktmpdir do |dir|
      missing = File.join(dir, "missing.json")
      out_dir = File.join(dir, "missing_out")
      _o, _e, st = Open3.capture3(RbConfig.ruby, TOOL, missing, out_dir)
      assert_equal 2, st.exitstatus
      refute Dir.exist?(out_dir)

      malformed = File.join(dir, "malformed.json")
      File.binwrite(malformed, "{not json")
      malformed_out = File.join(dir, "malformed_out")
      _o, _e, st = Open3.capture3(RbConfig.ruby, TOOL, malformed, malformed_out)
      assert_equal 2, st.exitstatus
      refute Dir.exist?(malformed_out)

      bad_specs = [
        { "scenario" => "unsupported_scenario" },
        { "scenario" => "full_seven_layer_safe_request", "amount" => 1001 },
        { "scenario" => "full_seven_layer_safe_request", "amount" => "100" },
        { "scenario" => "full_seven_layer_safe_request", "key" => -1 },
        { "scenario" => "full_seven_layer_safe_request", "has_explicit_spec" => "no" },
        { "scenario" => "full_seven_layer_safe_request", "closed_codebase" => 1 },
        { "scenario" => "raw_sql_bypass_caught_by_layer6_trigger", "max_amount" => 0 }
      ]
      bad_specs.each_with_index do |spec, index|
        path = File.join(dir, "bad_#{index}.json")
        File.binwrite(path, JSON.generate(spec))
        bad_out = File.join(dir, "bad_out_#{index}")
        _o, _e, st = Open3.capture3(RbConfig.ruby, TOOL, path, bad_out)
        assert_equal 2, st.exitstatus, spec.inspect
        refute Dir.exist?(bad_out)
        assert_raises(ArgumentError) do
          RailsFormal::DeepRailsFullstack.parse_spec(spec)
        end
      end
    end
  end
end
