# frozen_string_literal: true

require "json"
require "minitest/autorun"
require_relative "../lib/ml50/registry"
require_relative "../lib/ml50/adapter_sdk"
require_relative "../lib/ml50/adapters"
require_relative "../lib/ml50/conformance"
require_relative "../lib/ml50/assurance"

class ML50Test < Minitest::Test
  ROOT = File.expand_path("..", __dir__)

  def test_86_registry_validates_50_unique_tiobe_languages_and_rejects_tampering
    data = ML50::Registry.load
    assert_equal 50, data.fetch("language_count")
    assert_equal (1..50).to_a, data.fetch("languages").map { |l| l.fetch("tiobe_rank") }.sort

    tampered = Marshal.load(Marshal.dump(data))
    tampered["languages"][0]["tiobe_rank"] = 2
    assert_raises(ML50::Registry::InvalidRegistry) { ML50::Registry.validate!(tampered) }

    missing = Marshal.load(Marshal.dump(data))
    missing["languages"].pop
    assert_raises(ML50::Registry::InvalidRegistry) { ML50::Registry.validate!(missing) }

    swapped = Marshal.load(Marshal.dump(data))
    first, second = swapped["languages"]
    first["issue_number"], second["issue_number"] = second["issue_number"], first["issue_number"]
    assert_raises(ML50::Registry::InvalidRegistry) { ML50::Registry.validate!(swapped) }
  end

  def lean_import_token?(line)
    # Exclude complete Lean string literals (such as emitted Objective-C headers).
    line.gsub(/"(?:[^"\\\n]|\\.)*"/, '""').match?(/\bimport\b/)
  end

  def test_87_dependency_check_distinguishes_emitted_strings
    refute lean_import_token?('  "#import <Foundation/Foundation.h>\n" ++')
    refute lean_import_token?('  "say \"import Rails\""')
    assert lean_import_token?("import ML50.Core")
    assert lean_import_token?("import Rails")
    assert lean_import_token?("  public import LeanRuby")
    assert lean_import_token?('import Rails -- "import ML50"')
    assert lean_import_token?('"unterminated import Rails')
  end

  def test_87_lean_ml50_core_does_not_import_ruby_or_rails
    base = File.join(ROOT, "formal")
    files = Dir.glob("ML50/**/*.lean", base: base) + ["ML50.lean"]
    %w[Core Syntax Semantics Simulation Profiles Proofs ExtendedIR Policy ControlFlow Effects Relational Memory Concurrency Numeric Functional Synchronous RoundTrip].each do |name|
      assert_includes files, "ML50/#{name}.lean"
    end
    files.each do |path|
      File.foreach(File.join(base, path), encoding: "utf-8") do |line|
        next unless lean_import_token?(line)

        name = line[/\Aimport (ML50(?:\.\w+)*)\s*\z/, 1]
        assert name, "unexpected dependency in #{path}: #{line}"
        assert_includes files, "#{name.tr('.', '/')}.lean"
      end
    end
  end

  def test_89_90_ir_schema_fail_closed_and_semantic_profiles
    pkt = ML50::Adapters.parse_to_ir("python", "x + 1", types: { "x" => "int" })
    assert ML50::AdapterSDK.validate_ir_packet!(pkt, expected_profile_id: "python_3_12")

    assert_raises(ML50::AdapterSDK::ProfileMismatch) do
      ML50::AdapterSDK.validate_ir_packet!(pkt, expected_profile_id: "ruby_4")
    end

    bad_ver = pkt.merge("schema_version" => 999)
    assert_raises(ML50::AdapterSDK::SchemaViolation) { ML50::AdapterSDK.validate_ir_packet!(bad_ver) }

    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) do
      ML50::Adapters.parse_to_ir("ruby", "eval('1+1')")
    end
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) do
      ML50::Adapters.parse_to_ir("python", "__import__('os').system('id')")
    end

    # Semantic profile difference: -3 / 2 == -2 in Python/Ruby (floor), -1 in C/Go/TS (trunc)
    div_ir = { "kind" => "bin", "op" => "div", "lhs" => { "kind" => "lit", "value" => -3 }, "rhs" => { "kind" => "lit", "value" => 2 } }
    assert_equal({ "status" => "ok", "value" => -2 }, ML50::AdapterSDK.eval_ir(div_ir, {}, profile_id: "python_3_12"))
    assert_equal({ "status" => "ok", "value" => -2 }, ML50::AdapterSDK.eval_ir(div_ir, {}, profile_id: "ruby_4"))
    assert_equal({ "status" => "ok", "value" => -1 }, ML50::AdapterSDK.eval_ir(div_ir, {}, profile_id: "c_17"))
    assert_equal({ "status" => "ok", "value" => -1 }, ML50::AdapterSDK.eval_ir(div_ir, {}, profile_id: "go_1_22"))

    # Division by zero and out_of_fuel and short-circuit
    zero_ir = { "kind" => "bin", "op" => "div", "lhs" => { "kind" => "lit", "value" => 1 }, "rhs" => { "kind" => "lit", "value" => 0 } }
    assert_equal({ "status" => "err", "kind" => "div_by_zero" }, ML50::AdapterSDK.eval_ir(zero_ir, {}, profile_id: "python_3_12"))
    assert_equal({ "status" => "err", "kind" => "out_of_fuel" }, ML50::AdapterSDK.eval_ir(div_ir, {}, profile_id: "python_3_12", fuel: 0))
    sc_ir = { "kind" => "bin", "op" => "and", "lhs" => { "kind" => "lit", "value" => false }, "rhs" => { "kind" => "var", "name" => "missing" } }
    assert_equal({ "status" => "ok", "value" => false }, ML50::AdapterSDK.eval_ir(sc_ir, {}, profile_id: "ruby_4"))
  end

  def test_94_95_110_153_pilot_languages_vertical_slice
    %w[ruby python typescript].each do |lang|
      spec = ML50::Assurance.default_fixture_for(lang)
      report = ML50::Conformance.verify_language(lang, **spec, pbt_trials: 100)
      assert_equal "passed", report.fetch("status"), "#{lang} failed: #{report.inspect}"
      assert_equal "passed", report.dig("differential", "status")
      assert_equal 100, report.dig("pbt", "valid_passed")
      assert_equal "killed", report.dig("mutation", "status")
      assert_equal "passed", report.dig("round_trip", "status")
    end

    # Go: if `go` is unavailable, must report partial_runtime_unavailable, never passed
    go_spec = ML50::Assurance.default_fixture_for("go")
    go_report = ML50::Conformance.verify_language("go", **go_spec, pbt_trials: 100)
    assert_includes %w[passed partial_runtime_unavailable], go_report.fetch("status")
    if go_report.dig("differential", "status") == "unavailable"
      assert_equal "partial_runtime_unavailable", go_report.fetch("status")
    end
  end

  def test_104_unidirectional_language_cannot_claim_round_trip
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) do
      ML50::Adapters.parse_to_ir("scratch", "x + 1", types: { "x" => "int" })
    end
    pkt = ML50::Adapters.parse_to_ir("ruby", "x + 1", types: { "x" => "int" })
    assert_raises(ML50::AdapterSDK::UnsupportedSyntax) do
      ML50::Adapters.emit_from_ir("scratch", pkt)
    end
  end

  def test_85_109_dashboard_covers_all_50_languages_with_zero_failures
    dashboard = JSON.parse(File.read(File.join(ROOT, "ml50/registry/dashboard.json")))
    assert_equal 50, dashboard.fetch("total_languages")
    assert_equal 0, dashboard.dig("counts", "failed").to_i
    assert_operator dashboard.dig("counts", "passed").to_i, :>=, 9
    assert_equal dashboard["languages"].group_by { |row| row["status"] }.transform_values(&:length), dashboard["counts"]
    assert_equal ML50::Registry.load.fetch("languages").map { |row| row["id"] }, dashboard["languages"].map { |row| row["id"] }
    dashboard.fetch("languages").each do |row|
      unless ML50::Adapters::LANGUAGE_PROFILES.key?(row["id"])
        assert_equal "unsupported_profile", row["status"]
        assert_nil row["profile_id"]
        assert_equal 0, row["pbt_trials"]
        assert_equal "not_run", row["mutation_status"]
        assert_equal "not_run", row["differential_status"]
        next
      end
      assert_equal ML50::Adapters.profile_for(row["id"]), row["profile_id"]
      if row.fetch("differential_status") == "unavailable"
        assert_equal "not_run", row.fetch("mutation_status")
        assert_equal "partial_runtime_unavailable", row.fetch("status")
        assert_equal 0, row["pbt_trials"]
        assert_operator row["checked_rows"], :<, row["domain_rows"]
      else
        assert_equal "passed", row["status"]
        assert_equal "passed", row["differential_status"]
        assert_equal "passed", row["round_trip_status"]
        assert_equal 100, row.fetch("pbt_trials")
        assert_equal "killed", row.fetch("mutation_status")
        assert_equal %w[branch operator], row.fetch("counterexamples").keys.sort
        assert row["counterexamples"].values.all? { |c| c["reproduced"] && !c["command"].empty? }
        assert_equal 37, row["checked_rows"]
        assert_equal row["domain_rows"], row["checked_rows"]
      end
    end
  end
end
