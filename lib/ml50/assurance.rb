# frozen_string_literal: true

require "json"
require "digest"
require_relative "registry"
require_relative "adapter_sdk"
require_relative "adapters"
require_relative "conformance"

module ML50
  module Assurance
    module_function

    def build_matrix(languages: nil, pbt_trials: 100)
      snapshot = Registry.load
      targets = snapshot.fetch("languages")
      targets = targets.select { |l| languages.include?(l["id"]) } if languages

      results = targets.map do |lang|
        id = lang.fetch("id")
        unless Adapters::LANGUAGE_PROFILES.key?(id)
          next lang.slice("id", "issue_number", "tiobe_rank", "tiobe_name", "priority", "directions").merge(
            "profile_id" => nil, "status" => "unsupported_profile", "differential_status" => "not_run",
            "pbt_trials" => 0, "mutation_status" => "not_run", "round_trip_status" => "not_run",
            "ir_sha256" => nil, "lean_theorems" => [], "unmodeled_boundary" => lang.fetch("semantics_focus")
          )
        end
        spec = default_fixture_for(id)
        report = Conformance.verify_language(
          id,
          expr: spec[:expr],
          types: spec[:types],
          domains: spec[:domains],
          mutant_expr: spec[:mutant_expr],
          pbt_trials: pbt_trials
        )
        yield report if block_given?
        {
          "id" => id,
          "issue_number" => lang.fetch("issue_number"),
          "tiobe_rank" => lang.fetch("tiobe_rank"),
          "tiobe_name" => lang.fetch("tiobe_name"),
          "priority" => lang.fetch("priority"),
          "profile_id" => report.fetch("profile_id"),
          "directions" => lang.fetch("directions"),
          "status" => report.fetch("status"),
          "differential_status" => report.dig("differential", "status"),
          "checked_rows" => report.dig("differential", "checked_rows"),
          "domain_rows" => report.dig("differential", "domain_rows"),
          "pbt_trials" => report.dig("pbt", "valid_passed"),
          "mutation_status" => report.dig("mutation", "status"),
          "counterexamples" => report.fetch("counterexamples").transform_values { |c| c.slice("input", "reproduced", "command") },
          "round_trip_status" => report.dig("round_trip", "status"),
          "ir_sha256" => report.fetch("ir_sha256"),
          "lean_theorems" => report.fetch("lean_theorems"),
          "unmodeled_boundary" => lang.fetch("semantics_focus")
        }
      end

      counts = results.group_by { |r| r["status"] }.transform_values(&:size)
      {
        "schema_version" => 1,
        "kind" => "ml50_capability_dashboard",
        "snapshot_month" => snapshot.fetch("snapshot_month"),
        "total_languages" => results.length,
        "counts" => counts,
        "strict_policy" => "unavailable, timeout, and documented_boundary are never counted as passed",
        "languages" => results
      }
    end

    def default_fixture_for(lang_id)
      case lang_id.to_s
      when "fortran"
        expr = "merge((unit * qty), 0, ((unit <= 100) .and. (qty <= 50)))"
        { expr: expr, mutant_expr: expr.sub("*", "+"), types: Adapters::FEE_TYPES,
          domains: { "unit" => [0, 2, 10, 101], "qty" => [0, 3, 5, 51] } }
      when "lua"
        expr = "((((unit <= 100) and (qty <= 50)) and (unit * qty)) or 0)"
        { expr: expr, mutant_expr: expr.sub("*", "+"), types: Adapters::FEE_TYPES,
          domains: { "unit" => [0, 2, 10, 101], "qty" => [0, 3, 5, 51] } }
      when "vbscript"
        expr = "FeeIf(((unit <= 100) And (qty <= 50)), (unit * qty), 0)"
        { expr: expr, mutant_expr: expr.sub("*", "+"), types: Adapters::FEE_TYPES,
          domains: { "unit" => [0, 2, 10, 101], "qty" => [0, 3, 5, 51] } }
      when "assembly_language"
        expr = "(((unit <= 100) && (qty <= 50)) ? (unit * qty) : 0)"
        { expr: expr, mutant_expr: expr.sub("*", "+"), types: Adapters::FEE_TYPES,
          domains: { "unit" => [0, 2, 10, 101], "qty" => [0, 3, 5, 51] } }
      when "kotlin", "scala"
        expr = "(if ((unit <= 100) && (qty <= 50)) (unit * qty) else 0)"
        { expr: expr, mutant_expr: expr.sub("*", "+"), types: Adapters::FEE_TYPES,
          domains: { "unit" => [0, 2, 10, 101], "qty" => [0, 3, 5, 51] } }
      when "visual_basic"
        expr = "If(((unit <= 100) AndAlso (qty <= 50)), (unit * qty), 0)"
        { expr: expr, mutant_expr: expr.sub("*", "+"), types: Adapters::FEE_TYPES,
          domains: { "unit" => [0, 2, 10, 101], "qty" => [0, 3, 5, 51] } }
      when "perl"
        expr = '((($unit <= 100) && ($qty <= 50)) ? ($unit * $qty) : 0)'
        { expr: expr, mutant_expr: expr.sub("*", "+"), types: Adapters::PERL_TYPES,
          domains: { "unit" => [0, 2, 10, 101], "qty" => [0, 3, 5, 51] } }
      when "rust"
        {
          expr: "if unit <= 100 && qty <= 50 { unit * qty } else { 0 }",
          mutant_expr: "if unit <= 100 && qty <= 50 { unit + qty } else { 0 }",
          types: { "unit" => "int", "qty" => "int" },
          domains: { "unit" => [0, 2, 10, 101], "qty" => [0, 3, 5, 51] }
        }
      when "go"
        {
          expr: "func() int64 { if unit <= 100 && qty <= 50 { return unit * qty }; return 0 }()",
          mutant_expr: "func() int64 { if unit <= 100 && qty <= 50 { return unit + qty }; return 0 }()",
          types: { "unit" => "int", "qty" => "int" },
          domains: { "unit" => [0, 2, 10, 101], "qty" => [0, 3, 5, 51] }
        }
      when "python"
        {
          expr: "unit * qty if (unit <= 100 and qty <= 50) else 0",
          mutant_expr: "unit + qty if (unit <= 100 and qty <= 50) else 0",
          types: { "unit" => "int", "qty" => "int" },
          domains: { "unit" => [0, 2, 10, 101], "qty" => [0, 3, 5, 51] }
        }
      when "ruby"
        {
          expr: "if (unit <= 100 and qty <= 50) then unit * qty else 0 end",
          mutant_expr: "if (unit <= 100 and qty <= 50) then unit + qty else 0 end",
          types: { "unit" => "int", "qty" => "int" },
          domains: { "unit" => [0, 2, 10, 101], "qty" => [0, 3, 5, 51] }
        }
      when "sql"
        {
          expr: "CASE WHEN (unit <= 100 AND qty <= 50) THEN unit * qty ELSE 0 END",
          mutant_expr: "CASE WHEN (unit <= 100 AND qty <= 50) THEN unit + qty ELSE 0 END",
          types: { "unit" => "int", "qty" => "int" },
          domains: { "unit" => [0, 2, 10, 101], "qty" => [0, 3, 5, 51] }
        }
      else
        {
          expr: "(unit <= 100 && qty <= 50) ? (unit * qty) : 0",
          mutant_expr: "(unit <= 100 && qty <= 50) ? (unit + qty) : 0",
          types: { "unit" => "int", "qty" => "int" },
          domains: { "unit" => [0, 2, 10, 101], "qty" => [0, 3, 5, 51] }
        }
      end
    end
  end
end
