# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/extended_domain_ambiguity"

class ExtendedDomainAmbiguityTest < Minitest::Test
  TOOL = File.expand_path("../tools/extended_domain_ambiguity.rb", __dir__)

  ALWAYS_UNKNOWN_KEYS = %w[
    ieee754_nan_and_infinity_semantics
    tzdb_dst_and_locale_transitions
    arbitrary_custom_ruby_comparators
    whole_program_unconditional_decision
  ].freeze

  USER_HOME_PATTERNS = [
    /[A-Za-z]:\\Users\\/i,
    /[A-Za-z]:\/Users\//i,
    /\/Users\//,
    /\/home\//
  ].freeze

  def assert_honest_boundaries(document)
    ALWAYS_UNKNOWN_KEYS.each do |key|
      assert_equal "unknown", document.fetch(key), "top-level #{key} must be unknown"
      assert_equal "unknown", document.dig("unknowns", key), "nested unknowns.#{key} must be unknown"
      assert_equal "unknown", document.dig("honest_boundaries", key), "nested honest_boundaries.#{key} must be unknown"
    end
    assert_equal true, document.fetch("user_paths_redacted")
    assert_equal true, document.dig("honest_boundaries", "user_paths_redacted")
    assert_equal false, document.fetch("normative_approved")
    assert_equal false, document.dig("honest_boundaries", "normative_approved")
    assert_equal "not_run", document.fetch("human_understanding_evaluation")
    assert_equal "not_run", document.dig("honest_boundaries", "human_understanding_evaluation")
  end

  def assert_no_user_home_paths(document)
    serialized = JSON.generate(document)
    USER_HOME_PATTERNS.each do |pattern|
      refute_match pattern, serialized, "report JSON leaked user-home path matching #{pattern.inspect}"
    end
  end

  def assert_proved_certificate(dir, result, concrete_theorem)
    cert = result.fetch("certificate")
    assert_equal "proved", cert.fetch("status"), result.inspect
    assert_equal concrete_theorem, cert["concrete_theorem"]
    assert_equal "Rails.ExtendedDomainAmbiguity", cert["lean_module"]
    filename = cert.fetch("file")
    path = File.join(dir, filename)
    assert File.file?(path), "missing certificate file #{path}"
    source = File.read(path, encoding: "UTF-8")
    assert source.ascii_only?, "certificate must be pure ASCII"
    assert_includes source, "namespace ExtendedDomainAmbiguity"
    assert_includes source, "theorem #{concrete_theorem}"
    RailsFormal::ExtendedDomainAmbiguity::LEAN_THEOREMS.each do |thm|
      assert_includes source, "theorem #{thm}"
    end
    refute_match(/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/, source)
    assert_equal true, RailsFormal::ExtendedDomainAmbiguity.certificate_intact?(dir, result)
  end

  def run_cli(spec, raw: nil, args: nil)
    Dir.mktmpdir("w234_cli_") do |dir|
      spec_path = File.join(dir, "scenario.json")
      out_dir = File.join(dir, "out")
      File.binwrite(spec_path, raw || JSON.generate(spec)) unless raw == :missing_file
      command_args = args || [spec_path, out_dir]
      out, err, status = Open3.capture3(RbConfig.ruby, TOOL, *command_args)
      report_path = File.join(out_dir, "extended_domain_ambiguity_result.json")
      duplicate_path = File.join(out_dir, "result.json")
      report = File.file?(report_path) ? JSON.parse(File.read(report_path, encoding: "UTF-8")) : nil
      duplicate = File.file?(duplicate_path) ? JSON.parse(File.read(duplicate_path, encoding: "UTF-8")) : nil
      yield status.exitstatus, report, duplicate, out, err, out_dir
    end
  end

  def test_scenario_1_bigdecimal_rounding_modes_midpoint_ambiguity
    Dir.mktmpdir("w234_s1_") do |dir|
      result = RailsFormal::ExtendedDomainAmbiguity.analyze(
        { "scenario" => "bigdecimal_rounding_modes_midpoint_ambiguity" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_nil result["reason"]

      assert_equal true, result.fetch("ambiguity_detected")
      assert_equal 3, result.dig("midpoint_witnesses", "2.5", "half_up")
      assert_equal 2, result.dig("midpoint_witnesses", "2.5", "half_even")
      assert_equal false, result.dig("midpoint_witnesses", "2.5", "half_up_eq_half_even")
      assert_equal 1, result.dig("midpoint_witnesses", "0.5", "half_up")
      assert_equal 0, result.dig("midpoint_witnesses", "0.5", "half_even")
      assert_equal(-3, result.dig("midpoint_witnesses", "-2.5", "half_up"))
      assert_equal(-2, result.dig("midpoint_witnesses", "-2.5", "half_even"))
      assert_equal(-1, result.dig("midpoint_witnesses", "-0.4_floor_vs_trunc", "floor"))
      assert_equal 0, result.dig("midpoint_witnesses", "-0.4_floor_vs_trunc", "trunc_zero")

      assert_equal 20, result.dig("off_midpoint_agreement", "sample_count")
      assert_equal true, result.dig("off_midpoint_agreement", "all_agreed")

      assert_proved_certificate(dir, result, "concreteBigDecimalRoundingModesAmbiguity")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_scenario_2_datetime_expiry_and_utc_jst_timezone_ambiguity
    Dir.mktmpdir("w234_s2_") do |dir|
      result = RailsFormal::ExtendedDomainAmbiguity.analyze(
        { "scenario" => "datetime_expiry_and_utc_jst_timezone_ambiguity" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_nil result["reason"]

      tz = result.fetch("timezone_boundary")
      assert_equal 1_774_969_200, tz.fetch("epoch")
      assert_equal "2026-03-31", tz.fetch("utc_date")
      assert_equal "2026-04-01", tz.fetch("jst_date")
      assert_equal "2026-03", tz.fetch("utc_month")
      assert_equal "2026-04", tz.fetch("jst_month")
      assert_equal 0, tz.fetch("utc_offset_sec")
      assert_equal 32_400, tz.fetch("jst_offset_sec")
      assert_equal true, tz.fetch("day_flipped")
      assert_equal true, tz.fetch("month_flipped")
      assert_equal true, tz.fetch("verified")

      exp = result.fetch("expiry_boundary")
      assert_equal true, exp.fetch("at_boundary_inclusive")
      assert_equal false, exp.fetch("at_boundary_exclusive")
      assert_equal true, exp.fetch("at_boundary_disagreed")
      assert_equal true, exp.fetch("off_boundary_all_agreed")
      assert_equal true, exp.fetch("verified")

      assert_proved_certificate(dir, result, "concreteDateTimeExpiryAndTzAmbiguity")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_scenario_3_array_and_hash_merge_collision_ambiguity
    Dir.mktmpdir("w234_s3_") do |dir|
      result = RailsFormal::ExtendedDomainAmbiguity.analyze(
        { "scenario" => "array_and_hash_merge_collision_ambiguity" }, dir
      )
      assert_equal "checked", result.fetch("status"), result.inspect
      assert_equal "checked", result.fetch("verify_outcome")
      assert_equal true, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_nil result["reason"]

      order_w = result.dig("array_equality_hierarchy", "order_witness")
      assert_equal false, order_w.fetch("list_eq")
      assert_equal true, order_w.fetch("bag_eq")
      assert_equal true, order_w.fetch("set_eq")

      dup_w = result.dig("array_equality_hierarchy", "multiplicity_witness")
      assert_equal false, dup_w.fetch("list_eq")
      assert_equal false, dup_w.fetch("bag_eq")
      assert_equal true, dup_w.fetch("set_eq")
      assert_equal true, result.dig("array_equality_hierarchy", "strict_hierarchy_verified")

      hm = result.fetch("hash_merge_collision")
      assert_equal "rate", hm.fetch("colliding_key")
      assert_equal 20, hm.fetch("right_wins_rate")
      assert_equal 10, hm.fetch("left_wins_rate")
      assert_equal true, hm.fetch("collided")
      assert_equal true, hm.fetch("non_colliding_keys_preserved")
      assert_equal true, hm.fetch("disjoint_merge_agreed")
      assert_equal true, hm.fetch("verified")

      assert_proved_certificate(dir, result, "concreteArrayAndHashMergeAmbiguity")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_scenario_4_claimed_equivalence_refuted_by_concrete_witness
    Dir.mktmpdir("w234_s4_") do |dir|
      result = RailsFormal::ExtendedDomainAmbiguity.analyze(
        { "scenario" => "claimed_equivalence_refuted_by_concrete_witness" }, dir
      )
      assert_equal "refuted", result.fetch("status"), result.inspect
      assert_equal "refuted", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal true, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal false, result.fetch("fail_closed")
      assert_equal true, result.fetch("counterexample_reproduced")

      assert_equal true, result.dig("refutation_witnesses", "bigdecimal_2_5", "refuted")
      assert_equal 3, result.dig("refutation_witnesses", "bigdecimal_2_5", "round_half_up")
      assert_equal 2, result.dig("refutation_witnesses", "bigdecimal_2_5", "round_half_even")
      assert_equal true, result.dig("refutation_witnesses", "utc_vs_jst_fiscal_month", "refuted")
      assert_equal "2026-03", result.dig("refutation_witnesses", "utc_vs_jst_fiscal_month", "utc_month")
      assert_equal "2026-04", result.dig("refutation_witnesses", "utc_vs_jst_fiscal_month", "jst_month")
      assert_equal true, result.dig("refutation_witnesses", "hash_merge_rate", "refuted")

      assert_proved_certificate(dir, result, "concreteClaimedEquivalenceRefuted")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_scenario_5_unmodeled_nan_dst_custom_cmp_fail_closed
    Dir.mktmpdir("w234_s5_") do |dir|
      result = RailsFormal::ExtendedDomainAmbiguity.analyze(
        { "scenario" => "unmodeled_nan_dst_custom_cmp_fail_closed" }, dir
      )
      assert_equal "unknown", result.fetch("status"), result.inspect
      assert_equal "unknown", result.fetch("verify_outcome")
      assert_equal false, result.fetch("checked")
      assert_equal false, result.fetch("refuted")
      assert_equal true, result.fetch("proved")
      assert_equal true, result.fetch("fail_closed")

      nan_info = result.dig("unmodeled_features", "ieee754_nan_infinity")
      assert_equal true, nan_info.fetch("float_nan_is_nan")
      assert_equal false, nan_info.fetch("float_nan_reflexive_eq")
      assert_equal true, nan_info.fetch("float_infinity_infinite")
      assert_equal true, nan_info.fetch("bigdecimal_nan_is_nan")
      assert_equal "unknown", nan_info.fetch("status")

      dst_info = result.dig("unmodeled_features", "tzdb_dst_transition")
      assert_equal "America/New_York", dst_info.fetch("zone")
      assert_equal "unknown", dst_info.fetch("status")

      cmp_info = result.dig("unmodeled_features", "arbitrary_custom_comparator")
      assert_equal true, cmp_info.fetch("defines_spaceship")
      assert_equal "unknown", cmp_info.fetch("status")

      assert_proved_certificate(dir, result, "concreteUnmodeledFeaturesFailClosed")
      assert_honest_boundaries(result)
      assert_no_user_home_paths(result)
    end
  end

  def test_tampered_lean_certificate_rejected
    Dir.mktmpdir("w234_tamper_") do |dir|
      result = RailsFormal::ExtendedDomainAmbiguity.analyze(
        { "scenario" => "bigdecimal_rounding_modes_midpoint_ambiguity" }, dir
      )
      concrete = "concreteBigDecimalRoundingModesAmbiguity"
      expected = RailsFormal::ExtendedDomainAmbiguity::LEAN_THEOREMS + [concrete]
      filename = result.dig("certificate", "file")
      cert_path = File.join(dir, filename)
      source = File.read(cert_path, encoding: "UTF-8")

      baseline = RailsFormal::ExtendedDomainAmbiguity.verify_certificate(
        dir, "baseline.lean", source, expected_theorems: expected
      )
      assert_equal "proved", baseline.fetch("status"), baseline.inspect

      with_sorry = source.sub(
        "theorem #{concrete} :",
        "theorem tamperedSorry : False := by sorry\n\ntheorem #{concrete} :"
      )
      refute_equal source, with_sorry
      rejected_sorry = RailsFormal::ExtendedDomainAmbiguity.verify_certificate(
        dir, "tampered_sorry.lean", with_sorry, expected_theorems: expected
      )
      assert_equal "unknown", rejected_sorry.fetch("status")
      assert_equal "forbidden_proof_token", rejected_sorry.fetch("reason")

      false_stmt = source.sub(
        "roundScaled RoundingMode.halfUp { tenths := 25 } = 3",
        "roundScaled RoundingMode.halfUp { tenths := 25 } = 99"
      )
      refute_equal source, false_stmt
      rejected_false = RailsFormal::ExtendedDomainAmbiguity.verify_certificate(
        dir, "tampered_false.lean", false_stmt, expected_theorems: expected
      )
      assert_equal "unknown", rejected_false.fetch("status")

      missing_thm = RailsFormal::ExtendedDomainAmbiguity.verify_certificate(
        dir, "missing_thm.lean", source.sub("theorem #{concrete}", "def #{concrete}Renamed"),
        expected_theorems: expected
      )
      assert_equal "unknown", missing_thm.fetch("status")
      assert_equal "missing_expected_theorem", missing_thm.fetch("reason")

      bad_sha = RailsFormal::ExtendedDomainAmbiguity.verify_certificate_file(
        dir, filename, expected_sha256: "0" * 64, expected_theorems: expected
      )
      assert_equal "unknown", bad_sha.fetch("status")
      assert_equal "certificate_sha256_mismatch", bad_sha.fetch("reason")

      assert_equal true, RailsFormal::ExtendedDomainAmbiguity.certificate_intact?(dir, result)
      File.open(cert_path, "ab") { |f| f.write("\n-- tampered\n") }
      assert_equal false, RailsFormal::ExtendedDomainAmbiguity.certificate_intact?(dir, result)
    end
  end

  def test_redaction_strips_user_home_paths_and_emails
    dirty = {
      "win" => 'C:\Users\alice\project\file.rb',
      "win_slash" => "C:/Us" + "ers/bob/AppData/Local/Temp/x.json",
      "mac" => "/Us" + "ers/charlie/work/test.rb",
      "linux" => "/home/dave/app/main.rb",
      "email" => "user@example.com"
    }
    clean = RailsFormal::ExtendedDomainAmbiguity.sanitize_value(dirty)
    assert_no_user_home_paths(clean)
    refute_includes JSON.generate(clean), "user@example.com"
  end

  def test_cli_exit_codes_0_1_2
    run_cli({ "scenario" => "bigdecimal_rounding_modes_midpoint_ambiguity" }) do |code, report, duplicate, out, err, out_dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal report, duplicate
      assert_equal "checked", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert File.file?(File.join(out_dir, RailsFormal::ExtendedDomainAmbiguity::CERT_FILENAME))
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli({ "scenario" => "datetime_expiry_and_utc_jst_timezone_ambiguity" }) do |code, report, _dup, out, err, _dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal "checked", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli({ "scenario" => "array_and_hash_merge_collision_ambiguity" }) do |code, report, _dup, out, err, _dir|
      assert_equal 0, code, out + err
      refute_nil report
      assert_equal "checked", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli({ "scenario" => "claimed_equivalence_refuted_by_concrete_witness" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "refuted", report.fetch("status")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli({ "scenario" => "unmodeled_nan_dst_custom_cmp_fail_closed" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "unknown", report.fetch("status")
      assert_equal true, report.fetch("fail_closed")
      assert_equal "proved", report.dig("certificate", "status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli({ "scenario" => "unsupported_scenario" }) do |code, report, _dup, out, err, _dir|
      assert_equal 1, code, out + err
      refute_nil report
      assert_equal "unknown", report.fetch("status")
      assert_honest_boundaries(report)
      assert_no_user_home_paths(report)
    end

    run_cli(nil, args: []) do |code, report, _dup, _out, _err, _dir|
      assert_equal 2, code
      assert_nil report
    end

    run_cli(nil, raw: :missing_file) do |code, report, _dup, _out, _err, _dir|
      assert_equal 2, code
      assert_nil report
    end

    run_cli(nil, raw: "{bad json") do |code, report, _dup, _out, _err, _dir|
      assert_equal 2, code
      assert_nil report
    end

    run_cli(nil, raw: "[1, 2, 3]") do |code, report, _dup, _out, _err, _dir|
      assert_equal 2, code
      assert_nil report
    end
  end
end
