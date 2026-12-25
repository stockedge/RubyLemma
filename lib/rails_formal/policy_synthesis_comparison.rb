# frozen_string_literal: true

require "json"
require "rbconfig"
require_relative "domain_synthesis"
require_relative "policy_expression_synthesizer"

module RailsFormal
  # #23 Criterion 4: measure the old observational-only baseline against the
  # semantic-cost/SMT/SyGuS approach on identical neutral fixtures. This module
  # only orchestrates experiments; it never changes a synthesis result or
  # promotes an unavailable solver to a pass.
  module PolicySynthesisComparison
    Synthesizer = PolicyExpressionSynthesizer
    PE = PolicyExpression

    module_function

    # @param fixtures [Array<Hash>] neutral fixtures with facts/holdout and budget data
    # @return [Hash] comparable records, one per fixture
    def compare(fixtures, max_classes: Synthesizer::DEFAULT_MAX_CLASSES, check_sygus: true)
      raise ArgumentError, "fixtures must be an Array" unless fixtures.is_a?(Array)

      records = fixtures.map { |fixture| compare_fixture(fixture, max_classes:, check_sygus:) }
      {
        "schema_version" => 1,
        "kind" => "rails_formal_synthesis_baseline_comparison",
        "fixture_count" => records.length,
        "fixtures" => records,
        "environment" => environment,
        "comparable_fields" => %w[
          status expression size semantic_cost holdout_accuracy smt_status sygus_status
          search_truncated minimality_guarantee
        ],
        "note" => "Both approaches receive the same rows, grammar, and budget. Holdout rows are evaluated after synthesis and never used by either search."
      }
    end

    def compare_fixture(fixture, max_classes:, check_sygus:)
      facts = fixture.fetch("facts")
      holdout = fixture["holdout"]
      max_size = fixture.fetch("max_size", Synthesizer::DEFAULT_MAX_EXPRESSION_SIZE)
      cutoff_size = fixture["cutoff_max_size"]
      sygus_enabled = check_sygus && fixture.fetch("check_sygus", true)
      report = Synthesizer.synthesize_with_report(
        facts, max_size:, max_classes:, holdout:, check_sygus: sygus_enabled
      )
      cutoff = if cutoff_size
        Synthesizer.synthesize_with_report(
          facts, max_size: cutoff_size, max_classes:, check_sygus: false, check_distinguishability: false
        )
      end
      candidate_expressions = fixture["candidate_expressions"] || Array(report["candidates"])
      version_space = if candidate_expressions.empty?
        { "status" => "not_configured", "reason" => "no candidate expressions" }
      else
        DomainSynthesis::VersionSpace.new(
          expressions: candidate_expressions,
          rows: facts.fetch("rows"),
          holdout:,
          allowed_domain: fixture["allowed_domain"] || { "integer_domain" => "full" },
          constraints: fixture["constraints"] || [],
          assumptions: fixture["assumptions"] || []
        ).analyze
      end
      {
        "name" => fixture.fetch("name"),
        "description" => fixture.fetch("description", ""),
        "training_rows" => facts.fetch("rows").length,
        "holdout_rows" => holdout ? holdout.fetch("rows").length : 0,
        "budget" => { "max_size" => max_size, "max_classes" => max_classes, "cutoff_max_size" => cutoff_size },
        "full_budget" => record_for(report),
        "cutoff" => cutoff ? record_for(cutoff) : { "status" => "not_configured" },
        "version_space" => {
          "candidate_expressions" => candidate_expressions,
          "status" => version_space.fetch("status"),
          "combined_status" => version_space.fetch("combined_status", "not_configured"),
          "cost_minimality" => version_space["cost_minimality"],
          "semantic_uniqueness" => slim_uniqueness(version_space["semantic_uniqueness"]),
          "allowed_domain" => version_space["allowed_domain"],
          "constraints" => version_space["constraints"],
          "assumptions" => version_space["assumptions"],
          "trust_boundary" => version_space["trust_boundary"]
        },
        "approach_separation" => {
          "observational_baseline" => "size-minimal enumeration over the same grammar and budget; no semantic check",
          "new_approach" => "semantic-cost ranking plus independent SMT and, for boolean fragments, SyGuS cross-checks",
          "same_expression" => report.dig("baseline_comparison", "semantic_cost_selection", "differs_from_baseline") == false,
          "baseline_differs_from_semantic_cost" => report.dig("baseline_comparison", "semantic_cost_selection", "differs_from_baseline")
        }
      }
    end

    def slim_uniqueness(uniqueness)
      return { "status" => "not_configured" } unless uniqueness.is_a?(Hash)

      {
        "status" => uniqueness["status"],
        "any_distinguishable" => uniqueness["any_distinguishable"],
        "pairs_checked" => uniqueness["pairs_checked"],
        "pairs_total" => uniqueness["pairs_total"],
        "budget_truncated" => uniqueness["budget_truncated"],
        "scope" => uniqueness["scope"],
        "pairs" => Array(uniqueness["pairs"]).map do |pair|
          {
            "left" => pair["left"], "right" => pair["right"], "status" => pair["status"],
            "solver_status" => pair["solver_status"], "witness" => pair["witness"],
            "witness_verification" => pair.dig("witness_verification", "status"),
            "script_sha256" => pair["script_sha256"]
          }
        end
      }
    end

    def record_for(report)
      pairs = Array(report.dig("distinguishability", "pairs"))
      {
        "status" => report.fetch("status"),
        "expression" => report["expression"],
        "recommended_expression" => report["recommended_expression"],
        "recommended_selection" => report["recommended_selection"],
        "size" => report["size"],
        "candidates" => report["candidates"],
        "semantic_cost_selection" => report.dig("baseline_comparison", "semantic_cost_selection"),
        "observational_baseline" => report.dig("baseline_comparison", "baseline"),
        "holdout" => report.dig("baseline_comparison", "holdout"),
        "smt" => {
          "status" => report.dig("distinguishability", "status"),
          "any_distinguishable" => report.dig("distinguishability", "any_distinguishable"),
          "pairs_checked" => pairs.length,
          "verified_pairs" => pairs.count { _1.dig("witness_verification", "status") == "verified" },
          "witnesses" => pairs.map do |pair|
            {
              "left" => pair.fetch("left"), "right" => pair.fetch("right"),
              "status" => pair.fetch("status"), "solver_status" => pair.fetch("solver_status"),
              "witness" => pair["witness"],
              "witness_verification" => pair.dig("witness_verification", "status"),
              "script_sha256" => pair["script_sha256"]
            }
          end
        },
        "sygus" => {
          "status" => report.dig("sygus", "status"),
          "solver" => report.dig("sygus", "solver"),
          "expression" => report.dig("sygus", "expression"),
          "reason" => report.dig("sygus", "reason"),
          "script_sha256" => report.dig("sygus", "script_sha256")
        },
        "minimality" => report.fetch("minimality"),
        "budget" => report.fetch("budget"),
        "grammar" => report.fetch("grammar"),
        "version_space" => report.dig("version_space", "representation"),
        "baseline_comparison" => report.fetch("baseline_comparison")
      }
    end

    def environment
      {
        "ruby" => RUBY_VERSION,
        "platform" => RbConfig::CONFIG["host_os"],
        "z3_version" => tool_version(ENV["Z3_BIN"] || PolicyExpressionDistinguisher::Z3_EXECUTABLE),
        "cvc5_version" => cvc5_version
      }
    end

    def tool_version(executable)
      output = IO.popen([executable, "--version"], err: File::NULL, &:read).to_s
      output.lines.first.to_s.strip
    rescue SystemCallError
      nil
    end

    def cvc5_version
      binary = ENV["CVC5_BIN"].to_s
      return nil if binary.empty?

      output = if Synthesizer::SyGuS.wsl_required?(binary)
        IO.popen(["wsl", "-e", binary, "--version"], err: File::NULL, &:read).to_s
      else
        IO.popen([binary, "--version"], err: File::NULL, &:read).to_s
      end
      output.lines.first.to_s.strip
    rescue SystemCallError
      nil
    end
  end
end
