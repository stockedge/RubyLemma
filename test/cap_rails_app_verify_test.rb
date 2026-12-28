# frozen_string_literal: true
require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require "sqlite3"
require_relative "../lib/rails_formal/cap_rails_app_verify"

class CapRailsAppVerifyTest < Minitest::Test
  UNKNOWN_FIELDS = %w[
    arbitrary_rails_app_verification
    unseen_rails_applications
    whole_program_soundness
  ].freeze

  TOOL = File.expand_path("../tools/cap_rails_app_verify.rb", __dir__)

  def assert_unknowns(report)
    UNKNOWN_FIELDS.each do |key|
      assert_equal "unknown", report[key], "missing unknown boundary #{key}: #{report.inspect}"
      assert_equal "unknown", report.dig("unknowns", key)
    end
  end

  def run_cli(spec, raw: nil)
    Dir.mktmpdir do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec))
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, spec_path, out_dir)
      report_path = File.join(out_dir, "report.json")
      report = File.file?(report_path) ? JSON.parse(File.binread(report_path)) : nil
      lean_path = File.join(out_dir, "cap_rails_app_verify.lean")
      yield status.exitstatus, report, lean_path, out, err, out_dir
    end
  end

  def sqlite_rows(path)
    db = SQLite3::Database.new(path)
    rows = db.execute("SELECT amount, admin, role, request_key FROM cap_orders ORDER BY id")
    db.close
    rows.map do |amount, admin, role, key|
      { "amount" => amount, "admin" => admin == 1, "role" => role == 1, "key" => key }
    end
  end

  def test_full_layered_safe_real_rails_activerecord_strong_params_sqlite_wal
    spec = { "scenario" => "full_layered_safe" }
    run_cli(spec) do |code, report, lean_path, out, err, out_dir|
      assert_equal 0, code, out + err
      assert report, "report.json missing"
      assert_equal "checked_proved", report["status"], report.inspect
      assert_equal "checked_proved", report["model_status"]
      assert_equal true, report["checked"]
      assert_equal false, report["refuted"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal "bounded_layered_verified", report["whole_app_status"]
      assert_equal "activerecord", report["runtime"]
      assert_match(/\A8\./, report["active_record_version"])
      assert_equal true, report["wal_enabled"]
      assert_equal "wal", report["journal_mode"]
      assert_equal true, report["active_record_used"]
      assert_equal "ActionController::Parameters", report["strong_params_engine"]
      assert_equal true, report["layers_checked"]
      assert_equal true, report["layers_proved"]
      %w[router auth_filter strong_params model_validation db_constraint].each do |layer|
        assert_equal "proved", report["layers"][layer], "#{layer}: #{report.inspect}"
        assert_equal "proved", report.dig("layer_details", layer, "status")
      end
      assert_equal true, report["model_validation_enforced"]
      assert_equal true, report["db_constraint_enforced"]
      assert_equal true, report["db_index_present"]
      assert_equal true, report["accepted"]
      assert_equal true, report["unpermitted_params_dropped"]
      assert_equal false, report.dig("sanitized_params", "admin")
      assert_equal false, report.dig("sanitized_params", "role")
      assert_equal true, report["persisted"]
      assert_equal false, report["bypass_reproduced"]
      assert_equal false, report["privilege_escalation_reproduced"]
      assert_equal false, report["fail_closed"]
      assert_equal({ "amount" => 100, "admin" => false, "role" => false, "key" => 2 },
                   report["observed"])
      assert_equal false, report["sql_text_stored"]
      raw_json = JSON.generate(report)
      refute_includes raw_json, "INSERT INTO \"cap_orders\""
      refute_includes raw_json, "SELECT \"cap_orders\""
      assert File.file?(lean_path)
      lean = File.read(lean_path)
      assert_includes lean, "concreteLayeredSafe"
      assert_includes lean, "assume_guarantee_layer_composition_sound"
      refute_includes lean, "sorry"
      refute_includes lean, "native_decide"
      assert_unknowns(report)
      assert_equal [{ "amount" => 100, "admin" => false, "role" => false, "key" => 2 }],
                   sqlite_rows(File.join(out_dir, "cap_rails_app.sqlite3"))
    end
  end

  def test_missing_auth_filter_reproduces_live_unauthenticated_bypass
    spec = { "scenario" => "missing_auth_filter" }
    run_cli(spec) do |code, report, lean_path, out, err, out_dir|
      assert_equal 1, code, out + err
      assert_equal "refuted", report["status"], report.inspect
      assert_equal true, report["refuted"]
      assert_equal false, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal true, report["bypass_reproduced"]
      assert_equal true, report["counterexample_reproduced"]
      assert_equal true, report["auth_bypassed"]
      assert_equal false, report["auth_checked"]
      assert_equal false, report.dig("request", "authenticated")
      assert_equal false, report.dig("request", "authorized")
      assert_equal false, report.dig("config", "auth_filter_enabled")
      assert_equal true, report["accepted"]
      assert_equal true, report["persisted"]
      assert_equal true, report["wal_enabled"]
      assert_equal "missing", report["layers"]["auth_filter"]
      assert_equal false, report["layers_proved"]
      assert_equal({ "amount" => 100, "admin" => false, "role" => false, "key" => 2 },
                   report["observed"])
      lean = File.read(lean_path)
      assert_includes lean, "concreteMissingAuthBypass"
      assert_includes lean, "concreteAccepted.authenticated = false"
      assert_unknowns(report)
      rows = sqlite_rows(File.join(out_dir, "cap_rails_app.sqlite3"))
      assert_equal 1, rows.size
      assert_equal 100, rows.first["amount"]
    end
  end

  def test_mass_assignment_vuln_reproduces_live_admin_escalation
    spec = { "scenario" => "mass_assignment_vuln" }
    run_cli(spec) do |code, report, lean_path, out, err, out_dir|
      assert_equal 1, code, out + err
      assert_equal "refuted", report["status"], report.inspect
      assert_equal true, report["refuted"]
      assert_equal false, report["checked"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal true, report["privilege_escalation_reproduced"]
      assert_equal true, report["counterexample_reproduced"]
      assert_equal false, report.dig("config", "strong_params_enabled")
      assert_equal "missing", report["layers"]["strong_params"]
      assert_equal true, report.dig("request", "admin")
      assert_equal true, report.dig("request", "role")
      assert_equal true, report["accepted"]
      assert_equal true, report["persisted"]
      assert_equal true, report["wal_enabled"]
      assert_equal({ "amount" => 100, "admin" => true, "role" => true, "key" => 2 },
                   report["observed"])
      lean = File.read(lean_path)
      assert_includes lean, "concreteMassAssignmentEscalation"
      assert_includes lean, "concreteAccepted.admin = true"
      assert_unknowns(report)
      rows = sqlite_rows(File.join(out_dir, "cap_rails_app.sqlite3"))
      assert_equal 1, rows.size
      assert_equal true, rows.first["admin"]
      assert_equal true, rows.first["role"]
    end
  end

  def test_unmodeled_rack_middleware_fails_closed_as_unknown
    spec = { "scenario" => "unmodeled_rack_middleware", "middleware" => ["Rack::Attack"] }
    run_cli(spec) do |code, report, lean_path, out, err, _out_dir|
      assert_equal 1, code, out + err
      assert_equal "unknown", report["status"], report.inspect
      assert_equal "unknown", report["model_status"]
      assert_equal false, report["checked"]
      assert_equal false, report["refuted"]
      assert_equal "proved", report.dig("certificate", "status"), report.inspect
      assert_equal true, report["fail_closed"]
      assert_equal "unmodeled_middleware", report["fail_closed_reason"]
      assert_equal "partial_or_unknown", report["whole_app_status"]
      assert_includes report["unmodeled_middleware"], "Rack::Attack"
      assert_equal true, report["layers_proved"]
      assert_equal true, report["wal_enabled"]
      lean = File.read(lean_path)
      assert_includes lean, "concreteUnmodeledMiddlewareFailClosed"
      assert_includes lean, "partial_coverage_never_claims_full_app_proved"
      assert_unknowns(report)
    end
  end

  def test_tampered_lean_certificates_are_rejected
    Dir.mktmpdir do |dir|
      report = RailsFormal::CapRailsAppVerify.run({ "scenario" => "full_layered_safe" }, dir)
      assert_equal "checked_proved", report["status"]
      tampered = JSON.parse(JSON.generate(report))
      tampered["observed"]["amount"] += 1
      cert = RailsFormal::GenAudit.verify(
        dir,
        "tampered_full_layered.lean",
        RailsFormal::CapRailsAppVerify.lean(tampered)
      )
      assert_equal "unknown", cert["status"], cert.inspect
    end

    Dir.mktmpdir do |dir|
      report = RailsFormal::CapRailsAppVerify.run({ "scenario" => "mass_assignment_vuln" }, dir)
      assert_equal "refuted", report["status"]
      tampered = JSON.parse(JSON.generate(report))
      tampered["observed"]["admin"] = false
      cert = RailsFormal::GenAudit.verify(
        dir,
        "tampered_mass_assignment.lean",
        RailsFormal::CapRailsAppVerify.lean(tampered)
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
        { "scenario" => "full_layered_safe", "amount" => 1001 },
        { "scenario" => "full_layered_safe", "amount" => "100" },
        { "scenario" => "full_layered_safe", "key" => -1 },
        { "scenario" => "unmodeled_rack_middleware", "middleware" => "Rack::Attack" }
      ]
      bad_specs.each_with_index do |spec, index|
        path = File.join(dir, "bad_#{index}.json")
        File.binwrite(path, JSON.generate(spec))
        bad_out = File.join(dir, "bad_out_#{index}")
        _o, _e, st = Open3.capture3(RbConfig.ruby, TOOL, path, bad_out)
        assert_equal 2, st.exitstatus, spec.inspect
        refute Dir.exist?(bad_out)
        assert_raises(ArgumentError) { RailsFormal::CapRailsAppVerify.parse_spec(spec) }
      end
    end
  end

  def test_all_reports_always_emit_unknown_boundaries
    %w[full_layered_safe missing_auth_filter mass_assignment_vuln unmodeled_rack_middleware].each do |scenario|
      Dir.mktmpdir do |dir|
        report = RailsFormal::CapRailsAppVerify.run({ "scenario" => scenario }, dir)
        assert_unknowns(report)
        assert_equal scenario, report["scenario"]
        assert_equal "proved", report.dig("certificate", "status"), report.inspect
      end
    end
  end
end
