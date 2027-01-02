# frozen_string_literal: true

module ML50
  # #95 U1 / #197 G101: explicit, denominator-preserving reuse accounting.
  # This describes and scores evidence; it does not claim that the planned
  # native/framework evaluations have run.
  module RuntimeReusePlan
    LANES = {
      "legacy" => %w[ruby python go typescript].freeze,
      "priority" => %w[rust python ruby kotlin].freeze
    }.freeze
    CASES = %w[authorization_fee_approval multi_module native_extension real_framework].freeze
    REQUIRED_METRICS = %w[handwritten_rules properties_covered properties_total reusable_theorems
                          required_theorems misses false_positives unknowns elapsed_ms peak_rss_bytes
                          custom_bindings handwritten_api_exceptions unresolved].freeze

    module_function

    def plan
      {
        "issue_ids" => [95, 197],
        "lanes" => LANES,
        "cases" => CASES,
        "frameworks" => %w[rails django spring],
        "native_pairs" => %w[CRuby+C CPython+C CPython+Rust Kotlin+JVM+Rust],
        "metrics" => {
          "required_theorems" => "count of distinct required core theorem IDs; language bindings are not theorem IDs",
          "reusable_theorems" => "required core theorem IDs checked for the prior consumer and independently rechecked for the later consumer",
          "reuse_rate" => "reusable_theorems / required_theorems; null and explicitly N/A when denominator is zero",
          "custom_bindings" => "distinct custom runtime bindings required by the method",
          "handwritten_api_exceptions" => "API or dependency behaviors requiring handwritten method-specific rules",
          "unresolved" => "count of requirements left unresolved, skipped, or unknown",
          "misses" => "holdout cases where the method failed to detect a labeled defect",
          "false_positives" => "holdout cases where the method reported a defect absent from the independent label"
        },
        "comparison_dimensions" => %w[setup second_language dependency dependency_version_change],
        "development_scope" => "SQLite deterministic integer query and error observations only; compare Ruby and Python only when both load the same SQLite binary, otherwise report separate builds; no database-wide claims",
        "status" => "not_run",
        "protocol" => ["pin source/dependency revisions and licenses", "freeze unseen multi-module and framework holdouts",
                       "run identical independent inputs and guarantee budgets for handwritten and shared adapters",
                       "record native artifacts, theorem IDs, observations, counterexamples, timings, and peak RSS",
                       "keep blocked, skipped, timed out, and unknown cases in denominators"],
        "interpretation" => "Plans and metrics do not promote small-function results to application guarantees."
      }
    end

    # Each row is one required theorem/application pair in the later consumer.
    # A theorem is reusable only when both consumers' checks are explicit true.
    def summarize(rows)
      raise ArgumentError, "rows must be an array" unless rows.is_a?(Array)
      ids = rows.map { |r| r.is_a?(Hash) && r["id"] }
      raise ArgumentError, "each required theorem needs a unique id" if ids.any? { |id| !id.is_a?(String) || id.empty? } || ids.uniq.size != ids.size
      rows.each do |row|
        raise ArgumentError, "invalid theorem row" unless row.is_a?(Hash) && %w[prior_checked later_rechecked covered].all? { |k| [true, false].include?(row[k]) }
      end
      required = rows.size
      reusable = rows.count { |r| r["prior_checked"] && r["later_rechecked"] && r["covered"] }
      {
        "required_theorems" => required,
        "reusable_theorems" => reusable,
        "reuse_rate" => required.zero? ? nil : reusable.to_f / required,
        "reuse_rate_status" => required.zero? ? "N/A: denominator is zero" : "descriptive only",
        "misses" => rows.count { |r| !r["covered"] },
        "not_revalidated" => rows.count { |r| r["covered"] && r["prior_checked"] && !r["later_rechecked"] }
      }
    end

    def validate_run(run)
      raise ArgumentError, "run must be an object" unless run.is_a?(Hash)
      missing = REQUIRED_METRICS - run.keys
      raise ArgumentError, "missing metrics: #{missing.join(', ')}" unless missing.empty?
      REQUIRED_METRICS.each do |key|
        value = run.fetch(key)
        raise ArgumentError, "#{key} must be a nonnegative integer" unless value.is_a?(Integer) && value >= 0
      end
      raise ArgumentError, "properties_covered exceeds properties_total" if run["properties_covered"] > run["properties_total"]
      raise ArgumentError, "reusable_theorems exceeds required_theorems" if run["reusable_theorems"] > run["required_theorems"]
      raise ArgumentError, "unknowns must remain explicit" unless run.key?("status") && %w[complete blocked unknown error timeout not_run].include?(run["status"])
      raise ArgumentError, "complete requires at least one required property" if run["status"] == "complete" && run["properties_total"].zero?
      raise ArgumentError, "complete requires every required property covered and no unresolved counts" if run["status"] == "complete" &&
        (run["properties_covered"] != run["properties_total"] || run["unknowns"] != 0 || run["unresolved"] != 0 ||
         run["misses"] != 0 || run["false_positives"] != 0)
      run
    end

    # Summarize supplied JSON measurements for description only. This method
    # validates arithmetic consistency but does not authenticate evidence.
    def summarize_run(run)
      validate_run(run)
      summary = run.slice(*REQUIRED_METRICS)
      required = run.fetch("required_theorems")
      reusable = run.fetch("reusable_theorems")
      summary["reuse_rate"] = required.zero? ? nil : reusable.to_f / required
      summary["reuse_rate_status"] = required.zero? ? "N/A: denominator is zero" : "descriptive only; assertions are not evidence"
      summary["status"] = "not_run"
      summary["input_status"] = run.fetch("status")
      summary
    end
  end
end
