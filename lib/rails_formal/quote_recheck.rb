# frozen_string_literal: true

require_relative "proof_carrying"
require_relative "quote_reference"

module RailsFormal
  module QuoteRecheck
    module_function

    # Only the pure relation between a concrete input, response and #95
    # is shareable. Neither execution nor proof is cached across reports.
    def context
      ProofCarrying::Incremental.cache_key(
        semantic_version: "quote-reference-v1", toolchain: { "ruby" => RUBY_DESCRIPTION },
        inputs: { "evaluator" => Digest::SHA256.file(__FILE__).hexdigest },
        contracts: { "reference" => Digest::SHA256.file(File.join(__dir__, "quote_reference.rb")).hexdigest },
        checker_version: Digest::SHA256.file(File.join(__dir__, "quote_impact.rb")).hexdigest,
        scope: "roles=0..3,amounts=0..751"
      )
    end

    # Index observed dependencies, not a claim that the loader graph is complete.
    def invalidations(base, head, side)
      bindings = {
        "native_call" => %w[ruby runtime_revision executable_sha256 loaded_gems sqlite wrapper forwarder_source_sha256 forwarder backend backend_source flags symbol],
        "rails_response" => %w[ruby wrapper source forwarder backend symbol],
        "oracle_comparison" => %w[oracle quote_contract],
        "abi_comparison" => %w[native_contract symbol]
      }
      index = Hash.new { |hash, key| hash[key] = [] }
      bindings.each do |property, inputs|
        paths = ProofCarrying::Invalidation.binding_inputs("implementation" => { "files" => inputs })
        paths.each { |path| index[path] << property }
      end
      # Responses and both comparisons consume the native observation.
      index.each_value do |affected|
        affected << "rails_response" if affected.include?("native_call")
        affected << "abi_comparison" if affected.include?("native_call")
        affected << "oracle_comparison" if affected.include?("rails_response")
        affected.uniq!
      end
      records = [[base, "before"], [head, side]].map do |report, stage|
        quote = report.fetch("native_quote")
        native = quote.fetch(stage).fetch("native")
        runtime = quote.fetch(stage).fetch("runtime", {})
        report.slice("native_contract", "quote_contract").merge(
          "ruby" => runtime.fetch("description", report["ruby"]), "runtime_revision" => runtime["revision"],
          "executable_sha256" => runtime["executable_sha256"], "loaded_gems" => runtime["gems"],
          "sqlite" => runtime["sqlite"],
          "wrapper" => quote["wrapper_sha256"], "source" => quote.dig("static_rule", "source", "sha256"),
          "forwarder_source_sha256" => quote["forwarder_source_sha256"], "forwarder" => native["library_sha256"],
          "backend" => native["dependency_sha256"], "symbol" => quote["symbol"], "oracle" => report["oracle_sha256"],
          "backend_source" => report[stage == "before" ? "source_sha256" : "changed_source_sha256"],
          "flags" => quote["backend_flags"]
        )
      end
      changes = index.select { |key, _| records.first[key] != records.last[key] }
      missing = index.keys.select { |key| records.any? { |record| Array(record[key]).join.strip.empty? } }
      { changed_dependencies: changes, missing_dependencies: missing, rerun: bindings.keys,
        fallback: "unresolved_transitive_dependencies", retained_runtime_properties: [] }
    end

    def measured
      start = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      result = yield
      [result, Process.clock_gettime(Process::CLOCK_MONOTONIC) - start]
    end

    def compare(left, right, base_key)
      key = context
      incremental, elapsed = measured do
        changed = right.fetch(:decisions).select do |input, response|
          base_key != key || left.fetch(:decisions).fetch(input) != response
        end
        retained = left.fetch(:reference).fetch(:differences).reject { |row| changed.key?(row.fetch(:input)) }
        fresh = QuoteReference.review(changed).fetch(:differences)
        [changed.keys.sort, (retained + fresh).sort_by { |row| row.fetch(:input) }]
      end
      inputs, differences = incremental
      full, full_elapsed = measured { QuoteReference.review(right.fetch(:decisions)) }
      raise ArgumentError, "reference context changed during comparison" unless key == context
      raise ArgumentError, "incomplete reference scan" unless full.fetch(:compared) == right.fetch(:decisions).size
      raise ArgumentError, "incremental counterexamples diverged" unless differences == full.fetch(:differences)

      right[:reference] = full
      { scope: "in_process_reference_only", context_sha256: key, base_context_sha256: base_key,
        recomputed_inputs: inputs, reused_rows: full.fetch(:compared) - inputs.size,
        incremental_seconds: elapsed, full_seconds: full_elapsed, full_rows: full.fetch(:compared),
        counterexamples_equal: true, runtime_evidence_reused: 0 }
    end
  end
end
