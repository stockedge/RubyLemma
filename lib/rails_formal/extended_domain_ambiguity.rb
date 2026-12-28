# frozen_string_literal: true

require "bigdecimal"
require "date"
require "digest"
require "fileutils"
require "json"
require "time"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W234: Track C Extended Domain Ambiguity Detection.
  #
  # Executes live CRuby 3.4.13 BigDecimal (ROUND_HALF_UP, ROUND_HALF_EVEN,
  # ROUND_FLOOR, ROUND_DOWN), Time (UTC vs +09:00), Array, and Hash#merge
  # across 5 scenarios, each coupled with a machine-checked Lean 4 certificate
  # verified through RailsFormal::GenAudit.verify (derived from
  # Rails/ExtendedDomainAmbiguity.lean):
  #
  #   1. bigdecimal_rounding_modes_midpoint_ambiguity      -> status: "checked", cert: "proved"
  #   2. datetime_expiry_and_utc_jst_timezone_ambiguity    -> status: "checked", cert: "proved"
  #   3. array_and_hash_merge_collision_ambiguity          -> status: "checked", cert: "proved"
  #   4. claimed_equivalence_refuted_by_concrete_witness   -> status: "refuted", cert: "proved"
  #   5. unmodeled_nan_dst_custom_cmp_fail_closed          -> status: "unknown", cert: "proved"
  #
  # Report JSON contains zero PII and zero user-home paths
  # (user_paths_redacted: true) and preserves strict honest boundaries
  # (normative_approved: false, human_understanding_evaluation: "not_run",
  # whole_program_unconditional_decision: "unknown").
  module ExtendedDomainAmbiguity
    WORK_ID = "W234"
    LEAN_MODULE = "Rails.ExtendedDomainAmbiguity"
    CERT_FILENAME = "extended_domain_ambiguity.lean"

    SCENARIOS = %w[
      bigdecimal_rounding_modes_midpoint_ambiguity
      datetime_expiry_and_utc_jst_timezone_ambiguity
      array_and_hash_merge_collision_ambiguity
      claimed_equivalence_refuted_by_concrete_witness
      unmodeled_nan_dst_custom_cmp_fail_closed
    ].freeze

    LEAN_THEOREMS = %w[
      bigdecimal_half_up_vs_half_even_midpoint_witness
      bigdecimal_rounding_agrees_off_midpoint_all_int
      datetime_inclusive_vs_exclusive_and_tz_midnight_witness
      array_list_multiset_set_strict_hierarchy_witnesses
      hash_merge_left_vs_right_collision_witness
      unmodeled_nan_dst_or_custom_cmp_fails_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "bigdecimal_rounding_modes_midpoint_ambiguity" => "concreteBigDecimalRoundingModesAmbiguity",
      "datetime_expiry_and_utc_jst_timezone_ambiguity" => "concreteDateTimeExpiryAndTzAmbiguity",
      "array_and_hash_merge_collision_ambiguity" => "concreteArrayAndHashMergeAmbiguity",
      "claimed_equivalence_refuted_by_concrete_witness" => "concreteClaimedEquivalenceRefuted",
      "unmodeled_nan_dst_custom_cmp_fail_closed" => "concreteUnmodeledFeaturesFailClosed"
    }.freeze

    ALWAYS_UNKNOWN = {
      "ieee754_nan_and_infinity_semantics" => "unknown",
      "tzdb_dst_and_locale_transitions" => "unknown",
      "arbitrary_custom_ruby_comparators" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    HONEST_BOUNDARIES = ALWAYS_UNKNOWN.merge(
      "normative_approved" => false,
      "human_understanding_evaluation" => "not_run",
      "user_paths_redacted" => true
    ).freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    OFF_MIDPOINT_TENTHS = [
      -26, -24, -19, -16, -14, -11, -9, -6, -4, -1,
      0, 1, 4, 6, 9, 11, 14, 16, 19, 24
    ].freeze

    WITNESS_EPOCH_20260331T1500Z = 1_774_969_200

    # Sample class with an arbitrary custom <=> / == comparator for Scenario 5.
    class ArbitraryCustomComparator
      attr_reader :tag, :weight

      def initialize(tag, weight)
        @tag = tag
        @weight = weight
      end

      def <=>(other)
        return nil unless other.is_a?(ArbitraryCustomComparator)

        (@weight * 7 + @tag.length) <=> (other.weight * 7 + other.tag.length)
      end
    end

    module_function

    def analyze(spec, output_dir = nil, **options)
      output_dir ||= options[:output_dir]
      created_tmp = output_dir.nil?
      dir = output_dir || Dir.mktmpdir("extended_domain_ambiguity_")
      FileUtils.mkdir_p(dir)

      document = parse_spec(spec)
      unless document.is_a?(Hash)
        return sanitize_value(unknown_document("spec_must_be_a_json_object"))
      end

      scenario = fetch_any(document, "scenario")
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        return sanitize_value(unknown_document("unsupported_scenario", scenario: scenario))
      end

      fixture =
        begin
          run_live_scenario(scenario, document)
        rescue StandardError => error
          return sanitize_value(
            unknown_document(
              "live_scenario_failed: #{error.class}: #{redact(error.message)}",
              scenario: scenario
            )
          )
        end

      initial_status = fixture.delete("initial_status")
      result = build_result(scenario, initial_status, fixture, document)

      certificate =
        begin
          generate_certificate(scenario, result, dir)
        rescue StandardError => error
          {
            "file" => CERT_FILENAME,
            "status" => "unknown",
            "reason" => "certificate_generation_failed: #{error.class}: #{redact(error.message)}"
          }
        end

      result["certificate"] = certificate
      apply_certificate_status!(result, certificate)
      sanitize_value(result)
    rescue JSON::ParserError, SystemCallError, KeyError, TypeError, ArgumentError => error
      sanitize_value(unknown_document("#{error.class}: #{redact(error.message)}"))
    rescue StandardError => error
      sanitize_value(unknown_document("internal_failure: #{error.class}: #{redact(error.message)}"))
    ensure
      FileUtils.rm_rf(dir) if created_tmp && dir && File.directory?(dir)
    end

    def run(spec, output_dir = nil, **options)
      analyze(spec, output_dir, **options)
    end

    def verify(spec, output_dir = nil, **options)
      analyze(spec, output_dir, **options)
    end

    def cli(argv)
      unless argv.is_a?(Array) && argv.length == 2
        warn "usage: ruby tools/extended_domain_ambiguity.rb <scenario_json> <output_dir>"
        return 2
      end

      scenario_path, output_dir = argv
      if scenario_path.nil? || output_dir.nil? || scenario_path.strip.empty? || output_dir.strip.empty?
        warn "usage: ruby tools/extended_domain_ambiguity.rb <scenario_json> <output_dir>"
        return 2
      end

      unless File.file?(scenario_path)
        warn "scenario_json not found"
        return 2
      end

      begin
        spec = JSON.parse(File.read(scenario_path, encoding: "UTF-8"))
      rescue JSON::ParserError, SystemCallError => error
        warn "invalid scenario_json: #{redact(error.message)}"
        return 2
      end

      unless spec.is_a?(Hash)
        warn "scenario_json must contain a JSON object"
        return 2
      end

      result =
        begin
          analyze(spec, output_dir)
        rescue StandardError => error
          sanitize_value(
            unknown_document(
              "cli_error: #{error.class}: #{error.message}",
              scenario: spec["scenario"]
            )
          )
        end

      FileUtils.mkdir_p(output_dir)
      json = JSON.pretty_generate(result)
      File.binwrite(File.join(output_dir, "extended_domain_ambiguity_result.json"), json)
      File.binwrite(File.join(output_dir, "result.json"), json)
      puts json

      ok = result["status"] == "checked" &&
           result["checked"] == true &&
           result.dig("certificate", "status") == "proved"
      ok ? 0 : 1
    end

    def parse_spec(spec)
      return spec unless spec.is_a?(String)

      text = File.file?(spec) ? File.read(spec, encoding: "UTF-8") : spec
      JSON.parse(text)
    end

    def fetch_any(hash, *keys)
      keys.each do |key|
        return hash[key] if hash.key?(key)

        sym = key.to_sym
        return hash[sym] if hash.key?(sym)
      end
      nil
    end

    def redact(text)
      value = text.to_s.dup
      value.gsub!(/[A-Za-z]:[\\\/]Users[\\\/][^\\\/\s"'`<>|]+(?:[\\\/][^\\\/\s"'`<>|]*)*/i, "<redacted-path>")
      value.gsub!(/\/Users\/[^\/\s"'`<>|]+(?:\/[^\/\s"'`<>|]*)*/, "<redacted-path>")
      value.gsub!(/\/home\/[^\/\s"'`<>|]+(?:\/[^\/\s"'`<>|]*)*/, "<redacted-path>")
      value.gsub!(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, "<redacted-email>")
      value
    end

    def sanitize_value(obj)
      case obj
      when Hash
        obj.each_with_object({}) do |(k, v), acc|
          acc[k.to_s] = sanitize_value(v)
        end
      when Array
        obj.map { |item| sanitize_value(item) }
      when String
        redact(obj)
      else
        obj
      end
    end

    def runtime_info(extra = {})
      {
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "bigdecimal_version" => BigDecimal::VERSION
      }.merge(extra)
    end

    def unknown_document(reason, scenario: nil)
      {
        "work_id" => WORK_ID,
        "lean_module" => LEAN_MODULE,
        "scenario" => scenario,
        "status" => "unknown",
        "model_status" => "unknown",
        "verify_outcome" => "unknown",
        "checked" => false,
        "refuted" => false,
        "proved" => false,
        "fail_closed" => true,
        "reason" => redact(reason),
        "runtime" => runtime_info,
        "certificate" => { "file" => CERT_FILENAME, "status" => "unknown", "reason" => redact(reason) },
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => HONEST_BOUNDARIES.dup,
        "lean_theorems" => LEAN_THEOREMS.dup
      }.merge(HONEST_BOUNDARIES)
    end

    def run_live_scenario(scenario, document)
      case scenario
      when "bigdecimal_rounding_modes_midpoint_ambiguity"
        scenario_bigdecimal_rounding_modes(document)
      when "datetime_expiry_and_utc_jst_timezone_ambiguity"
        scenario_datetime_expiry_and_tz(document)
      when "array_and_hash_merge_collision_ambiguity"
        scenario_array_and_hash_merge(document)
      when "claimed_equivalence_refuted_by_concrete_witness"
        scenario_claimed_equivalence_refuted(document)
      when "unmodeled_nan_dst_custom_cmp_fail_closed"
        scenario_unmodeled_fail_closed(document)
      else
        raise ArgumentError, "unsupported_scenario"
      end
    end

    # ------------------------------------------------------------------
    # Scenario 1: Live CRuby BigDecimal rounding modes (midpoint vs off-midpoint)
    # ------------------------------------------------------------------
    def eval_bigdecimal_tenths(tenths)
      dec = BigDecimal(tenths) / 10
      half_up = dec.round(0, BigDecimal::ROUND_HALF_UP).to_i
      half_even = dec.round(0, BigDecimal::ROUND_HALF_EVEN).to_i
      floor_val = dec.round(0, BigDecimal::ROUND_FLOOR).to_i
      trunc_val = dec.round(0, BigDecimal::ROUND_DOWN).to_i
      {
        "tenths" => tenths,
        "decimal" => dec.to_s("F"),
        "half_up" => half_up,
        "half_even" => half_even,
        "floor" => floor_val,
        "trunc_zero" => trunc_val,
        "half_up_eq_half_even" => (half_up == half_even)
      }
    end

    def scenario_bigdecimal_rounding_modes(_document)
      w25 = eval_bigdecimal_tenths(25)
      w5 = eval_bigdecimal_tenths(5)
      wm25 = eval_bigdecimal_tenths(-25)
      wm4 = eval_bigdecimal_tenths(-4)

      off_midpoint_rows = OFF_MIDPOINT_TENTHS.map { |n| eval_bigdecimal_tenths(n) }

      midpoint_disagrees =
        w25["half_up"] == 3 && w25["half_even"] == 2 &&
        w5["half_up"] == 1 && w5["half_even"] == 0 &&
        wm25["half_up"] == -3 && wm25["half_even"] == -2 &&
        wm4["floor"] == -1 && wm4["trunc_zero"] == 0

      off_midpoint_all_agree =
        off_midpoint_rows.length == 20 &&
        off_midpoint_rows.all? { |row| row["half_up_eq_half_even"] == true }

      all_ok = midpoint_disagrees && off_midpoint_all_agree

      {
        "initial_status" => all_ok ? "checked" : "unknown",
        "ambiguity_detected" => midpoint_disagrees,
        "midpoint_witnesses" => {
          "2.5" => w25,
          "0.5" => w5,
          "-2.5" => wm25,
          "-0.4_floor_vs_trunc" => wm4,
          "all_verified" => midpoint_disagrees
        },
        "off_midpoint_agreement" => {
          "sample_count" => off_midpoint_rows.length,
          "all_agreed" => off_midpoint_all_agree,
          "samples" => off_midpoint_rows
        },
        "reason" => (all_ok ? nil : "bigdecimal_rounding_conditions_not_met"),
        "runtime" => runtime_info
      }
    end

    # ------------------------------------------------------------------
    # Scenario 2: Live CRuby Time UTC vs JST (+09:00) & inclusive/exclusive expiry
    # ------------------------------------------------------------------
    def scenario_datetime_expiry_and_tz(_document)
      t_utc = Time.utc(2026, 3, 31, 15, 0, 0)
      t_jst = t_utc.getlocal("+09:00")
      epoch = t_utc.to_i

      utc_date = t_utc.strftime("%Y-%m-%d")
      jst_date = t_jst.strftime("%Y-%m-%d")
      utc_month = t_utc.strftime("%Y-%m")
      jst_month = t_jst.strftime("%Y-%m")

      deadline = WITNESS_EPOCH_20260331T1500Z
      boundary_inclusive = (epoch <= deadline)
      boundary_exclusive = (epoch < deadline)

      off_boundary_epochs = [deadline - 3600, deadline - 1, deadline + 1, deadline + 3600]
      off_boundary_rows = off_boundary_epochs.map do |now|
        inc = (now <= deadline)
        exc = (now < deadline)
        {
          "now_epoch" => now,
          "deadline_epoch" => deadline,
          "inclusive" => inc,
          "exclusive" => exc,
          "agreed" => (inc == exc)
        }
      end

      tz_flip_verified =
        epoch == WITNESS_EPOCH_20260331T1500Z &&
        utc_date == "2026-03-31" &&
        jst_date == "2026-04-01" &&
        utc_month == "2026-03" &&
        jst_month == "2026-04" &&
        utc_date != jst_date &&
        utc_month != jst_month

      expiry_verified =
        boundary_inclusive == true &&
        boundary_exclusive == false &&
        off_boundary_rows.all? { |row| row["agreed"] == true }

      all_ok = tz_flip_verified && expiry_verified

      {
        "initial_status" => all_ok ? "checked" : "unknown",
        "ambiguity_detected" => (tz_flip_verified && expiry_verified),
        "timezone_boundary" => {
          "epoch" => epoch,
          "utc_iso8601" => t_utc.iso8601,
          "jst_iso8601" => t_jst.iso8601,
          "utc_date" => utc_date,
          "jst_date" => jst_date,
          "utc_month" => utc_month,
          "jst_month" => jst_month,
          "utc_offset_sec" => t_utc.utc_offset,
          "jst_offset_sec" => t_jst.utc_offset,
          "day_flipped" => (utc_date != jst_date),
          "month_flipped" => (utc_month != jst_month),
          "verified" => tz_flip_verified
        },
        "expiry_boundary" => {
          "deadline_epoch" => deadline,
          "at_boundary_inclusive" => boundary_inclusive,
          "at_boundary_exclusive" => boundary_exclusive,
          "at_boundary_disagreed" => (boundary_inclusive != boundary_exclusive),
          "off_boundary_all_agreed" => off_boundary_rows.all? { |row| row["agreed"] == true },
          "off_boundary_samples" => off_boundary_rows,
          "verified" => expiry_verified
        },
        "reason" => (all_ok ? nil : "datetime_or_timezone_conditions_not_met"),
        "runtime" => runtime_info
      }
    end

    # ------------------------------------------------------------------
    # Scenario 3: Live CRuby Array equality hierarchy & Hash#merge collision
    # ------------------------------------------------------------------
    def scenario_array_and_hash_merge(_document)
      a1 = [1, 2]
      b1 = [2, 1]
      order_list_eq = (a1 == b1)
      order_bag_eq = (a1.tally == b1.tally)
      order_set_eq = (a1.uniq.sort == b1.uniq.sort)

      a2 = [1, 1, 2]
      b2 = [1, 2]
      dup_list_eq = (a2 == b2)
      dup_bag_eq = (a2.tally == b2.tally)
      dup_set_eq = (a2.uniq.sort == b2.uniq.sort)

      lhs = { rate: 10, base: 100 }
      rhs = { rate: 20, tax: 5 }
      right_wins = lhs.merge(rhs)
      left_wins = rhs.merge(lhs)

      disjoint_lhs = { base: 100 }
      disjoint_rhs = { tax: 5 }
      disjoint_right = disjoint_lhs.merge(disjoint_rhs)
      disjoint_left = disjoint_rhs.merge(disjoint_lhs)

      array_hierarchy_ok =
        !order_list_eq && order_bag_eq && order_set_eq &&
        !dup_list_eq && !dup_bag_eq && dup_set_eq

      hash_merge_ok =
        right_wins[:rate] == 20 &&
        left_wins[:rate] == 10 &&
        right_wins[:rate] != left_wins[:rate] &&
        right_wins[:base] == left_wins[:base] &&
        right_wins[:tax] == left_wins[:tax] &&
        disjoint_right == disjoint_left

      all_ok = array_hierarchy_ok && hash_merge_ok

      {
        "initial_status" => all_ok ? "checked" : "unknown",
        "ambiguity_detected" => all_ok,
        "array_equality_hierarchy" => {
          "order_witness" => {
            "lhs" => a1,
            "rhs" => b1,
            "list_eq" => order_list_eq,
            "bag_eq" => order_bag_eq,
            "set_eq" => order_set_eq
          },
          "multiplicity_witness" => {
            "lhs" => a2,
            "rhs" => b2,
            "list_eq" => dup_list_eq,
            "bag_eq" => dup_bag_eq,
            "set_eq" => dup_set_eq
          },
          "strict_hierarchy_verified" => array_hierarchy_ok
        },
        "hash_merge_collision" => {
          "colliding_key" => "rate",
          "lhs_rate" => lhs[:rate],
          "rhs_rate" => rhs[:rate],
          "right_wins_rate" => right_wins[:rate],
          "left_wins_rate" => left_wins[:rate],
          "collided" => (right_wins[:rate] != left_wins[:rate]),
          "non_colliding_keys_preserved" => (right_wins[:base] == left_wins[:base] && right_wins[:tax] == left_wins[:tax]),
          "disjoint_merge_agreed" => (disjoint_right == disjoint_left),
          "verified" => hash_merge_ok
        },
        "reason" => (all_ok ? nil : "array_or_hash_merge_conditions_not_met"),
        "runtime" => runtime_info
      }
    end

    # ------------------------------------------------------------------
    # Scenario 4: False equivalence claim refuted by live concrete witness
    # ------------------------------------------------------------------
    def scenario_claimed_equivalence_refuted(document)
      claim = fetch_any(document, "claim") || "bigdecimal_half_up_vs_half_even"

      d = BigDecimal("2.5")
      hu = d.round(0, BigDecimal::ROUND_HALF_UP).to_i
      he = d.round(0, BigDecimal::ROUND_HALF_EVEN).to_i
      bigdecimal_refuted = (hu == 3 && he == 2 && hu != he)

      t_utc = Time.utc(2026, 3, 31, 15, 0, 0)
      t_jst = t_utc.getlocal("+09:00")
      tz_refuted = (t_utc.strftime("%Y-%m") == "2026-03" && t_jst.strftime("%Y-%m") == "2026-04")

      lhs = { rate: 10 }
      rhs = { rate: 20 }
      merge_refuted = (lhs.merge(rhs)[:rate] == 20 && rhs.merge(lhs)[:rate] == 10)

      reproduced = bigdecimal_refuted && tz_refuted && merge_refuted

      {
        "initial_status" => reproduced ? "refuted" : "unknown",
        "fail_closed" => false,
        "claimed_equivalence" => claim.to_s,
        "counterexample_reproduced" => reproduced,
        "refutation_witnesses" => {
          "bigdecimal_2_5" => {
            "input" => "2.5",
            "round_half_up" => hu,
            "round_half_even" => he,
            "refuted" => bigdecimal_refuted
          },
          "utc_vs_jst_fiscal_month" => {
            "epoch" => t_utc.to_i,
            "utc_month" => t_utc.strftime("%Y-%m"),
            "jst_month" => t_jst.strftime("%Y-%m"),
            "refuted" => tz_refuted
          },
          "hash_merge_rate" => {
            "right_wins" => lhs.merge(rhs)[:rate],
            "left_wins" => rhs.merge(lhs)[:rate],
            "refuted" => merge_refuted
          }
        },
        "reason" => (reproduced ? "claimed_equivalence_refuted_by_concrete_witness" : "witness_not_reproduced"),
        "runtime" => runtime_info
      }
    end

    # ------------------------------------------------------------------
    # Scenario 5: Fail-closed unknown for NaN/Infinity, DST, custom <=>
    # ------------------------------------------------------------------
    def scenario_unmodeled_fail_closed(_document)
      f_nan = Float::NAN
      f_inf = Float::INFINITY
      bd_nan = BigDecimal("NaN")
      bd_inf = BigDecimal("Infinity")

      cmp_a = ArbitraryCustomComparator.new("alpha", 2)
      cmp_b = ArbitraryCustomComparator.new("beta", 2)
      custom_cmp_result = (cmp_a <=> cmp_b)

      {
        "initial_status" => "unknown",
        "fail_closed" => true,
        "unmodeled_features" => {
          "ieee754_nan_infinity" => {
            "float_nan_is_nan" => f_nan.nan?,
            "float_nan_reflexive_eq" => (f_nan == f_nan),
            "float_infinity_infinite" => !f_inf.infinite?.nil?,
            "bigdecimal_nan_is_nan" => bd_nan.nan?,
            "bigdecimal_infinity_infinite" => !bd_inf.infinite?.nil?,
            "status" => "unknown"
          },
          "tzdb_dst_transition" => {
            "zone" => "America/New_York",
            "ambiguous_local_wall_clock" => "2026-11-01 01:30:00",
            "spring_forward_gap_wall_clock" => "2026-03-08 02:30:00",
            "status" => "unknown"
          },
          "arbitrary_custom_comparator" => {
            "class_name" => "ArbitraryCustomComparator",
            "defines_spaceship" => cmp_a.respond_to?(:<=>),
            "sample_spaceship_result" => custom_cmp_result,
            "status" => "unknown"
          }
        },
        "reason" => "unmodeled_ieee754_nan_dst_or_custom_comparator_fail_closed",
        "runtime" => runtime_info
      }
    end

    def build_result(scenario, initial_status, fixture, document)
      result = {
        "work_id" => WORK_ID,
        "lean_module" => LEAN_MODULE,
        "scenario" => scenario,
        "status" => initial_status,
        "model_status" => initial_status,
        "verify_outcome" => outcome_for_status(initial_status),
        "checked" => initial_status == "checked",
        "refuted" => initial_status == "refuted",
        "proved" => false,
        "fail_closed" => fixture["fail_closed"] == true,
        "spec_scenario" => fetch_any(document, "scenario"),
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => HONEST_BOUNDARIES.dup,
        "lean_theorems" => LEAN_THEOREMS.dup
      }.merge(fixture)
      result["checked"] = result["status"] == "checked"
      result["refuted"] = result["status"] == "refuted"
      result["model_status"] = result["status"]
      result["verify_outcome"] = outcome_for_status(result["status"])
      result.merge(HONEST_BOUNDARIES)
    end

    def outcome_for_status(status)
      case status
      when "checked" then "checked"
      when "refuted" then "refuted"
      else "unknown"
      end
    end

    def apply_certificate_status!(result, certificate)
      initial = result["model_status"]
      cert_status = certificate["status"]
      if initial == "unknown"
        result["status"] = "unknown"
      elsif cert_status == "proved"
        result["status"] = initial
      elsif cert_status == "blocked"
        result["status"] = "blocked"
      else
        result["status"] = "unknown"
      end

      if result["scenario"] == "unmodeled_nan_dst_custom_cmp_fail_closed"
        result["status"] = "unknown"
        result["fail_closed"] = true
      end

      result["checked"] = result["status"] == "checked"
      result["refuted"] = result["status"] == "refuted"
      result["verify_outcome"] = outcome_for_status(result["status"])
      result["proved"] = cert_status == "proved"
      result["model_status"] = result["status"]
      result["user_paths_redacted"] = true
      result["normative_approved"] = false
      result["human_understanding_evaluation"] = "not_run"
    end

    # ------------------------------------------------------------------
    # Lean certificate generation and tamper-resistant verification
    # ------------------------------------------------------------------

    def generate_certificate(scenario, result, dir)
      source = certificate_source(scenario, result)
      concrete_theorem = CONCRETE_THEOREMS.fetch(scenario)
      expected = LEAN_THEOREMS + [concrete_theorem]
      cert = verify_certificate(dir, CERT_FILENAME, source, expected_theorems: expected)
      cert.merge("concrete_theorem" => concrete_theorem, "lean_module" => LEAN_MODULE)
    end

    def verify_certificate(dir, filename, source, expected_theorems: nil)
      FileUtils.mkdir_p(dir)
      unless source.is_a?(String) && !source.empty?
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "empty_certificate_source"
        }
      end
      unless source.ascii_only?
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => Digest::SHA256.hexdigest(source),
          "reason" => "non_ascii_certificate"
        }
      end
      if prohibited_certificate_source?(source)
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => Digest::SHA256.hexdigest(source),
          "reason" => "forbidden_proof_token"
        }
      end
      if expected_theorems
        missing = Array(expected_theorems).reject do |name|
          source.match?(/^\s*theorem\s+#{Regexp.escape(name)}\b/)
        end
        unless missing.empty?
          return {
            "file" => filename,
            "status" => "unknown",
            "sha256" => Digest::SHA256.hexdigest(source),
            "reason" => "missing_expected_theorem",
            "missing_theorems" => missing
          }
        end
      end

      result = GenAudit.verify(dir, filename, source)
      result = result.merge("theorem_names" => Array(expected_theorems)) if expected_theorems
      sanitize_value(result)
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" => "certificate_verification_failed: #{error.class}: #{redact(error.message)}"
      }
    end

    def verify_certificate_file(dir, filename = CERT_FILENAME,
                                expected_sha256: nil, expected_theorems: nil)
      path = File.join(dir, filename)
      unless File.file?(path)
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "certificate_missing"
        }
      end
      source = File.read(path, encoding: "UTF-8")
      digest = Digest::SHA256.hexdigest(source)
      if expected_sha256 && digest != expected_sha256
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => digest,
          "reason" => "certificate_sha256_mismatch"
        }
      end
      verify_certificate(dir, filename, source, expected_theorems: expected_theorems)
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" => "certificate_read_failed: #{error.class}: #{redact(error.message)}"
      }
    end

    def certificate_intact?(dir, report)
      certificate = report["certificate"]
      return false unless certificate.is_a?(Hash)

      expected = certificate["sha256"]
      return false unless expected.is_a?(String)

      filename = certificate["file"]
      return false unless filename.is_a?(String)

      path = File.join(dir, filename)
      return false unless File.file?(path)

      Digest::SHA256.hexdigest(File.read(path, encoding: "UTF-8")) == expected
    end

    def strip_lean_comments(source)
      out = +""
      i = 0
      len = source.length
      block_depth = 0
      in_str = false
      while i < len
        ch = source[i]
        nxt = source[i + 1]
        if block_depth > 0
          if ch == "/" && nxt == "-"
            block_depth += 1
            i += 2
          elsif ch == "-" && nxt == "/"
            block_depth -= 1
            i += 2
          else
            out << "\n" if ch == "\n"
            i += 1
          end
        elsif in_str
          out << ch
          if ch == "\\" && i + 1 < len
            out << nxt
            i += 2
          elsif ch == "\""
            in_str = false
            i += 1
          else
            i += 1
          end
        else
          if ch == "/" && nxt == "-"
            block_depth = 1
            i += 2
          elsif ch == "-" && nxt == "-"
            i += 1 while i < len && source[i] != "\n"
          elsif ch == "\""
            in_str = true
            out << ch
            i += 1
          else
            out << ch
            i += 1
          end
        end
      end
      out
    end

    def prohibited_certificate_source?(source)
      cleaned = strip_lean_comments(source)
      cleaned.match?(FORBIDDEN_CERTIFICATE_TOKENS) || cleaned.match?(/^\s*axiom\b/)
    end

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/ExtendedDomainAmbiguity.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def certificate_source(scenario, _result)
      body =
        case scenario
        when "bigdecimal_rounding_modes_midpoint_ambiguity"
          lean_cert_bigdecimal_rounding
        when "datetime_expiry_and_utc_jst_timezone_ambiguity"
          lean_cert_datetime_tz
        when "array_and_hash_merge_collision_ambiguity"
          lean_cert_array_hash_merge
        when "claimed_equivalence_refuted_by_concrete_witness"
          lean_cert_claimed_equivalence_refuted
        when "unmodeled_nan_dst_custom_cmp_fail_closed"
          lean_cert_unmodeled_fail_closed
        else
          raise ArgumentError, "unsupported scenario"
        end
      "#{base_lean.rstrip}\n\nopen ExtendedDomainAmbiguity\n\n#{body.rstrip}\n"
    end

    def lean_cert_bigdecimal_rounding
      <<~LEAN
        theorem concreteBigDecimalRoundingModesAmbiguity :
            roundScaled RoundingMode.halfUp { tenths := 25 } = 3 /\\
            roundScaled RoundingMode.halfEven { tenths := 25 } = 2 /\\
            roundScaled RoundingMode.halfUp { tenths := 5 } = 1 /\\
            roundScaled RoundingMode.halfEven { tenths := 5 } = 0 /\\
            (forall n : Int,
              n % 10 != 5 /\\ n % 10 != -5 ->
              roundScaled RoundingMode.halfUp { tenths := n } =
                roundScaled RoundingMode.halfEven { tenths := n }) := by
          have h1 := bigdecimal_half_up_vs_half_even_midpoint_witness
          have h2 := bigdecimal_rounding_agrees_off_midpoint_all_int
          exact And.intro h1.1
            (And.intro h1.2.1
              (And.intro h1.2.2.2.1
                (And.intro h1.2.2.2.2.1 h2.1)))
      LEAN
    end

    def lean_cert_datetime_tz
      <<~LEAN
        theorem concreteDateTimeExpiryAndTzAmbiguity :
            isActiveAt ExpirySemantics.inclusive witnessEpoch20260331T1500Z witnessEpoch20260331T1500Z = true /\\
            isActiveAt ExpirySemantics.exclusive witnessEpoch20260331T1500Z witnessEpoch20260331T1500Z = false /\\
            localCivilDate witnessEpoch20260331T1500Z utcOffsetSec = { year := 2026, month := 3, day := 31 } /\\
            localCivilDate witnessEpoch20260331T1500Z jstOffsetSec = { year := 2026, month := 4, day := 1 } := by
          have h3 := datetime_inclusive_vs_exclusive_and_tz_midnight_witness
          have hbd := h3.1 witnessEpoch20260331T1500Z witnessEpoch20260331T1500Z rfl
          exact And.intro hbd.1
            (And.intro hbd.2
              (And.intro h3.2.2.2.2.1 h3.2.2.2.2.2.1))
      LEAN
    end

    def lean_cert_array_hash_merge
      <<~LEAN
        theorem concreteArrayAndHashMergeAmbiguity :
            Not (listEq ([1, 2] : List Int) [2, 1]) /\\
            bagEq ([1, 2] : List Int) [2, 1] /\\
            Not (bagEq ([1, 1, 2] : List Int) [1, 2]) /\\
            setEq ([1, 1, 2] : List Int) [1, 2] /\\
            hashLookup "rate" (mergeRightWins collisionLhs collisionRhs) = some 20 /\\
            hashLookup "rate" (mergeLeftWins collisionLhs collisionRhs) = some 10 := by
          have h4 := array_list_multiset_set_strict_hierarchy_witnesses
          have h5 := hash_merge_left_vs_right_collision_witness
          exact And.intro h4.2.2.1
            (And.intro h4.2.2.2.1
              (And.intro h4.2.2.2.2.2.1
                (And.intro h4.2.2.2.2.2.2
                  (And.intro h5.2.1 h5.2.2.1))))
      LEAN
    end

    def lean_cert_claimed_equivalence_refuted
      <<~LEAN
        theorem concreteClaimedEquivalenceRefuted :
            Not (forall n : Int,
              roundScaled RoundingMode.halfUp { tenths := n } =
                roundScaled RoundingMode.halfEven { tenths := n }) /\\
            Not (forall e : EpochSec,
              (localCivilDate e utcOffsetSec).month =
                (localCivilDate e jstOffsetSec).month) /\\
            Not (forall (lhs rhs : HashEntries) (k : String),
              hashLookup k (mergeRightWins lhs rhs) =
                hashLookup k (mergeLeftWins lhs rhs)) := by
          have h1 := bigdecimal_half_up_vs_half_even_midpoint_witness
          have h3 := datetime_inclusive_vs_exclusive_and_tz_midnight_witness
          have h5 := hash_merge_left_vs_right_collision_witness
          have hr1 : Not (forall n : Int,
              roundScaled RoundingMode.halfUp { tenths := n } =
                roundScaled RoundingMode.halfEven { tenths := n }) := by
            intro hall
            have heq := hall 25
            rw [h1.1, h1.2.1] at heq
            exact absurd heq (by decide)
          have hr2 : Not (forall e : EpochSec,
              (localCivilDate e utcOffsetSec).month =
                (localCivilDate e jstOffsetSec).month) := by
            intro hall
            have heq := hall witnessEpoch20260331T1500Z
            rw [h3.2.2.2.2.1, h3.2.2.2.2.2.1] at heq
            exact absurd heq (by decide)
          have hr3 : Not (forall (lhs rhs : HashEntries) (k : String),
              hashLookup k (mergeRightWins lhs rhs) =
                hashLookup k (mergeLeftWins lhs rhs)) := by
            intro hall
            have heq := hall collisionLhs collisionRhs "rate"
            rw [h5.2.1, h5.2.2.1] at heq
            exact absurd heq (by decide)
          exact And.intro hr1 (And.intro hr2 hr3)
      LEAN
    end

    def lean_cert_unmodeled_fail_closed
      <<~LEAN
        theorem concreteUnmodeledFeaturesFailClosed :
            evaluateDomainFeature (ExtendedDomainFeature.ieee754NanOrInfinity "Float::NAN") =
              { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false } /\\
            evaluateDomainFeature (ExtendedDomainFeature.tzdbDstTransition "America/New_York") =
              { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false } /\\
            evaluateDomainFeature (ExtendedDomainFeature.arbitraryCustomComparator "ArbitraryCustomComparator") =
              { status := VerifyStatus.unknown, failClosed := true, normativeApproved := false } /\\
            (forall f : ExtendedDomainFeature, (evaluateDomainFeature f).normativeApproved = false) := by
          have h6 := unmodeled_nan_dst_or_custom_cmp_fails_closed
          exact And.intro (h6.1 "Float::NAN")
            (And.intro (h6.2.1 "America/New_York")
              (And.intro (h6.2.2.1 "ArbitraryCustomComparator") h6.2.2.2))
      LEAN
    end
  end
end
