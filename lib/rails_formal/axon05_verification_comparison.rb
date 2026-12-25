# frozen_string_literal: true

require "digest"
require "json"
require_relative "verification_portfolio"
require_relative "evaluation_matrix"

module RailsFormal
  # AXON-05 C1-C4: reproducible comparison of Rails verification methods.
  #
  # The module consumes raw per-record observations collected under one
  # commit, one input, and one budget. It reuses the neutral Record/Cohort
  # vocabulary established by #38 mutation evaluation (detected/missed plus
  # not_applicable/not_run/unknown/timeout/error kept separate), and it never
  # upgrades finite detection counts into a general defect-free claim.
  #
  # It reports cumulative addition, standalone results, leave-one-out ablation,
  # and explicit order dependence; separates published real defects from
  # artificial mutants; preserves unmeasured costs/times as unmeasured rather
  # than zero; and renders JSON/Markdown tables directly from the raw document.
  module Axon05VerificationComparison
    class InvalidComparison < ArgumentError; end

    SCHEMA_VERSION = 1
    RAW_KIND = "axon05_verification_comparison_raw"
    REPORT_KIND = "axon05_verification_comparison_report"
    ISSUE_ID = 209
    TASK_ID = "AXON-05"
    FEATURE_ID = "AXON-05"
    CRITERIA = %w[AXON-05.C1 AXON-05.C2 AXON-05.C3 AXON-05.C4 AXON-05.G1].freeze

    REQUIRED_METHODS = %w[
      rspec pbt differential quint lean proof_carrying_checker
    ].freeze
    BASELINE_METHOD = "rspec"
    COHORTS = %w[published_real_defect artificial_mutant].freeze
    GROUND_TRUTHS = %w[defective clean].freeze
    OBSERVATION_STATUSES = %w[
      detected missed false_positive not_applicable not_run
      unknown unverifiable timeout error
    ].freeze
    UNVERIFIABLE_STATUSES = %w[unknown unverifiable timeout error].freeze
    MEASUREMENT_KEYS = %w[
      elapsed_ms manual_minutes proof_repair_minutes_after_spec_change
    ].freeze
    # Reuse the #38 MutationRunner adapter vocabulary rather than defining a
    # second execution protocol. differential and proof_carrying_checker use
    # structured pbt_json reports; Quint and Lean keep their native adapters.
    METHOD_ADAPTER_MAP = {
      "rspec" => "rspec",
      "pbt" => "pbt_json",
      "differential" => "pbt_json",
      "quint" => "quint",
      "lean" => "lean",
      "proof_carrying_checker" => "pbt_json"
    }.freeze
    HASH_PATTERN = /\A[0-9a-f]{64}\z/

    module_function

    def unmeasured?(value)
      value.nil? || value == "unmeasured"
    end

    def load_json(path, label)
      raise InvalidComparison, "#{label} file not found: #{path}" unless File.file?(path)

      JSON.parse(File.read(path, encoding: "utf-8"))
    rescue JSON::ParserError => error
      raise InvalidComparison, "invalid #{label} JSON: #{error.message}"
    end

    def canonical_value(value)
      case value
      when Hash
        value.keys.map(&:to_s).sort.to_h do |key|
          original = value.key?(key) ? value[key] : value[key.to_sym]
          [key, canonical_value(original)]
        end
      when Array
        value.map { |item| canonical_value(item) }
      else
        value
      end
    end

    def canonical_json(value)
      JSON.generate(canonical_value(value))
    end

    def canonical_sha256(value)
      Digest::SHA256.hexdigest(canonical_json(value))
    end

    def normalize_number(value)
      value.is_a?(Float) ? value.round(9) : value
    end

    def require_string!(value, context)
      unless value.is_a?(String) && !value.strip.empty?
        raise InvalidComparison, "#{context} must be a non-empty string"
      end

      value
    end

    def require_hash!(value, context)
      raise InvalidComparison, "#{context} must be an object" unless value.is_a?(Hash)

      value
    end

    def measurement_state(hash, key, context, allow_array: false, repetitions: nil)
      raw = hash.key?(key) ? hash[key] : "unmeasured"
      if raw.is_a?(Array)
        raise InvalidComparison, "#{context}.#{key} is an array but arrays are not allowed here" unless allow_array

        unless raw.length == repetitions
          raise InvalidComparison, "#{context}.#{key} must have #{repetitions} repetition value(s)"
        end
        values = []
        unmeasured_count = 0
        raw.each_with_index do |entry, index|
          if unmeasured?(entry)
            unmeasured_count += 1
          elsif entry.is_a?(Numeric) && entry.finite? && entry >= 0
            values << entry
          else
            raise InvalidComparison, "#{context}.#{key}[#{index}] must be a nonnegative finite number, null, or \"unmeasured\""
          end
        end
        { "values" => values, "unmeasured_count" => unmeasured_count }
      elsif unmeasured?(raw)
        { "values" => [], "unmeasured_count" => 1 }
      elsif raw.is_a?(Numeric) && raw.finite? && raw >= 0
        { "values" => [raw], "unmeasured_count" => 0 }
      else
        raise InvalidComparison, "#{context}.#{key} must be a nonnegative finite number, null, or \"unmeasured\""
      end
    end

    def measurement_summary(values, unmeasured_count)
      values = values.map { |value| normalize_number(value) }
      count = values.length
      status = if unmeasured_count.zero?
        "measured"
      elsif count.zero?
        "unmeasured"
      else
        "partial_unmeasured"
      end
      summary = {
        "status" => status,
        "measured_count" => count,
        "unmeasured_count" => unmeasured_count,
        "total" => unmeasured_count.zero? ? normalize_number(values.sum) : nil,
        "mean" => nil,
        "variance" => nil,
        "sample_variance" => nil,
        "stddev" => nil,
        "min" => nil,
        "max" => nil
      }
      return summary if count.zero?

      mean = values.sum.to_f / count
      variance = values.sum { |value| (value - mean)**2 } / count
      summary["mean"] = mean.round(9)
      summary["variance"] = variance.round(9)
      summary["sample_variance"] = count > 1 ? (values.sum { |value| (value - mean)**2 } / (count - 1)).round(9) : nil
      summary["stddev"] = Math.sqrt(variance).round(9)
      summary["min"] = normalize_number(values.min)
      summary["max"] = normalize_number(values.max)
      summary
    end

    def read_token_field(hash, key, context)
      raw = hash.key?(key) ? hash[key] : "unmeasured"
      return { "state" => "unmeasured", "value" => nil } if unmeasured?(raw)

      unless raw.is_a?(Numeric) && raw.finite? && raw >= 0
        raise InvalidComparison, "#{context}.#{key} must be a nonnegative finite number, null, or \"unmeasured\""
      end

      { "state" => "measured", "value" => raw }
    end

    def pricing_llm_rates(pricing)
      return { "state" => "unmeasured", "reason" => "missing_unit_price" } unless pricing.is_a?(Hash)

      llm = pricing["llm"]
      return { "state" => "unmeasured", "reason" => "missing_unit_price" } unless llm.is_a?(Hash)

      input_state = read_token_field(llm, "input_per_million", "pricing.llm")
      output_state = read_token_field(llm, "output_per_million", "pricing.llm")
      if input_state["state"] != "measured" || output_state["state"] != "measured"
        return { "state" => "unmeasured", "reason" => "missing_unit_price" }
      end

      {
        "state" => "measured",
        "input_per_million" => input_state["value"],
        "output_per_million" => output_state["value"]
      }
    end

    def normalize_llm_usage(observation, pricing, context)
      raw = observation.key?("llm_usage") ? observation["llm_usage"] : "unmeasured"
      if unmeasured?(raw)
        return {
          "input" => { "state" => "unmeasured", "value" => nil },
          "output" => { "state" => "unmeasured", "value" => nil },
          "cost" => { "state" => "unmeasured", "value" => nil, "reason" => "unmeasured_llm_usage" }
        }
      end
      raise InvalidComparison, "#{context}.llm_usage must be an object, null, or \"unmeasured\"" unless raw.is_a?(Hash)

      input = read_token_field(raw, "input_tokens", "#{context}.llm_usage")
      output = read_token_field(raw, "output_tokens", "#{context}.llm_usage")
      explicit_cost = read_token_field(raw, "cost_usd", "#{context}.llm_usage")
      cost = if explicit_cost["state"] == "measured"
        { "state" => "measured", "value" => explicit_cost["value"] }
      elsif input["state"] == "measured" && output["state"] == "measured"
        rates = pricing_llm_rates(pricing)
        if rates["state"] == "measured"
          amount = (input["value"] / 1_000_000.0) * rates["input_per_million"] +
                   (output["value"] / 1_000_000.0) * rates["output_per_million"]
          { "state" => "measured", "value" => amount }
        else
          { "state" => "unmeasured", "value" => nil, "reason" => "missing_unit_price" }
        end
      else
        { "state" => "unmeasured", "value" => nil, "reason" => "unmeasured_llm_usage" }
      end
      { "input" => input, "output" => output, "cost" => cost }
    end

    def llm_summary(records, method, pricing)
      inputs = []
      outputs = []
      costs = []
      input_unmeasured = 0
      output_unmeasured = 0
      cost_unmeasured = 0
      reasons = []
      records.each do |record|
        observation = record.fetch("methods").fetch(method)
        normalized = normalize_llm_usage(observation, pricing, "record #{record['id']} method #{method}")
        %w[input output].each do |kind|
          entry = normalized.fetch(kind)
          if entry["state"] == "measured"
            (kind == "input" ? inputs : outputs) << entry["value"]
          elsif kind == "input"
            input_unmeasured += 1
          else
            output_unmeasured += 1
          end
        end
        cost_entry = normalized.fetch("cost")
        if cost_entry["state"] == "measured"
          costs << cost_entry["value"]
        else
          cost_unmeasured += 1
          reasons << cost_entry["reason"] if cost_entry["reason"]
        end
      end
      {
        "input_tokens" => measurement_summary(inputs, input_unmeasured),
        "output_tokens" => measurement_summary(outputs, output_unmeasured),
        "cost_usd" => measurement_summary(costs, cost_unmeasured).merge(
          "reason" => reasons.uniq.length == 1 ? reasons.first : (reasons.empty? ? nil : reasons.uniq.sort.join(","))
        ),
        "pricing" => pricing
      }
    end

    def method_measurements(records, method_order, pricing, repetitions)
      method_order.to_h do |method|
        observations = records.map { |record| record.fetch("methods").fetch(method) }
        metrics = MEASUREMENT_KEYS.to_h do |key|
          values = []
          unmeasured_count = 0
          observations.each_with_index do |observation, index|
            state = measurement_state(observation, key, "record observations[#{index}] method #{method}",
                                      allow_array: true, repetitions: repetitions)
            values.concat(state.fetch("values"))
            unmeasured_count += state.fetch("unmeasured_count")
          end
          [key, measurement_summary(values, unmeasured_count)]
        end
        [method, metrics.merge("llm" => llm_summary(records, method, pricing))]
      end
    end

    # Raw elapsed/manual fields can be scalar or an array with one entry per
    # repetition. Validate array length against the raw document repetitions.
    def validate_and_normalize_measurements!(raw)
      repetitions = raw["repetitions"]
      unless repetitions.is_a?(Integer) && repetitions.positive?
        raise InvalidComparison, "raw.repetitions must be a positive integer"
      end
      records = raw.fetch("records")
      records.each do |record|
        record.fetch("methods").each do |method, observation|
          MEASUREMENT_KEYS.each do |key|
            next unless observation.key?(key)

            value = observation[key]
            if value.is_a?(Array)
              unless value.length == repetitions
                raise InvalidComparison,
                      "record #{record['id']} method #{method} #{key} must have #{repetitions} repetition value(s)"
              end
              value.each_with_index do |entry, index|
                next if unmeasured?(entry)
                unless entry.is_a?(Numeric) && entry.finite? && entry >= 0
                  raise InvalidComparison,
                        "record #{record['id']} method #{method} #{key}[#{index}] must be a nonnegative finite number, null, or \"unmeasured\""
                end
              end
            elsif !unmeasured?(value) && !(value.is_a?(Numeric) && value.finite? && value >= 0)
              raise InvalidComparison,
                    "record #{record['id']} method #{method} #{key} must be a nonnegative finite number, null, or \"unmeasured\""
            end
          end
          normalize_llm_usage(observation, raw["pricing"], "record #{record['id']} method #{method}")
        end
      end
    end

    def validate_raw!(raw)
      require_hash!(raw, "raw")
      unless raw["schema_version"] == SCHEMA_VERSION && raw["kind"] == RAW_KIND
        raise InvalidComparison, "raw kind/schema_version must be #{RAW_KIND} v#{SCHEMA_VERSION}"
      end
      require_string!(raw["commit"], "raw.commit")
      require_hash!(raw["input"], "raw.input")
      require_string!(raw["input"]["id"], "raw.input.id")
      require_hash!(raw["budget"], "raw.budget")
      raise InvalidComparison, "raw.budget must not be empty" if raw["budget"].empty?
      require_hash!(raw["environment"], "raw.environment")

      method_order = raw["method_order"]
      unless method_order.is_a?(Array) && method_order.length == method_order.uniq.length &&
             method_order.all? { |method| method.is_a?(String) && !method.empty? }
        raise InvalidComparison, "raw.method_order must be a unique string array"
      end
      unless method_order.first == BASELINE_METHOD
        raise InvalidComparison, "raw.method_order must start with baseline #{BASELINE_METHOD.inspect}"
      end
      missing_methods = REQUIRED_METHODS - method_order
      unless missing_methods.empty?
        raise InvalidComparison, "raw.method_order is missing required method(s): #{missing_methods.join(', ')}"
      end
      METHOD_ADAPTER_MAP.each do |method, adapter|
        next if VerificationPortfolio::MutationRunner::ADAPTERS.include?(adapter)

        raise InvalidComparison,
              "AXON-05 method #{method} adapter #{adapter.inspect} is not supported by #38 MutationRunner"
      end
      if raw.key?("method_metadata")
        metadata = require_hash!(raw["method_metadata"], "raw.method_metadata")
        metadata.each do |method, entry|
          next unless method_order.include?(method)

          require_hash!(entry, "raw.method_metadata.#{method}")
          next unless entry.key?("adapter")

          unless VerificationPortfolio::MutationRunner::ADAPTERS.include?(entry["adapter"].to_s)
            raise InvalidComparison,
                  "raw.method_metadata.#{method}.adapter must be a #38 MutationRunner adapter"
          end
        end
      end

      seeds = raw["seeds"]
      if seeds.nil?
        seed = raw["seed"]
        raise InvalidComparison, "raw.seed must be an integer" unless seed.is_a?(Integer)
        seeds = [seed]
      else
        unless seeds.is_a?(Array) && !seeds.empty? && seeds.all? { |seed_value| seed_value.is_a?(Integer) } &&
               seeds.uniq.length == seeds.length
          raise InvalidComparison, "raw.seeds must be a nonempty array of unique integers"
        end
      end
      repetitions = raw["repetitions"]
      unless repetitions.is_a?(Integer) && repetitions == seeds.length
        raise InvalidComparison, "raw.repetitions must equal raw.seeds.length"
      end
      if raw.key?("seed") && !seeds.include?(raw["seed"])
        raise InvalidComparison, "raw.seed must be included in raw.seeds"
      end

      if raw.key?("pricing")
        require_hash!(raw["pricing"], "raw.pricing")
        require_string!(raw["pricing"]["price_date"], "raw.pricing.price_date") if raw["pricing"].key?("price_date")
      end

      records = raw["records"]
      raise InvalidComparison, "raw.records must be a nonempty array" unless records.is_a?(Array) && !records.empty?

      ids = {}
      records.each_with_index do |record, index|
        require_hash!(record, "raw.records[#{index}]")
        id = require_string!(record["id"], "raw.records[#{index}].id")
        raise InvalidComparison, "duplicate record id #{id.inspect}" if ids.key?(id)

        ids[id] = true
        unless COHORTS.include?(record["cohort"])
          raise InvalidComparison, "record #{id} cohort must be one of #{COHORTS.join(', ')}"
        end
        unless GROUND_TRUTHS.include?(record["ground_truth"])
          raise InvalidComparison, "record #{id} ground_truth must be one of #{GROUND_TRUTHS.join(', ')}"
        end
        require_hash!(record["source"], "record #{id}.source")
        %w[commit input budget].each do |key|
          next unless record.key?(key)

          unless canonical_json(record[key]) == canonical_json(raw[key])
            raise InvalidComparison, "record #{id} #{key} differs from the shared raw #{key}"
          end
        end
        methods = require_hash!(record["methods"], "record #{id}.methods")
        missing = method_order - methods.keys
        unless missing.empty?
          raise InvalidComparison, "record #{id} is missing method observation(s): #{missing.join(', ')}"
        end
        extra = methods.keys - method_order
        unless extra.empty?
          raise InvalidComparison, "record #{id} has unknown method observation(s): #{extra.join(', ')}"
        end
        methods.each do |method, observation|
          require_hash!(observation, "record #{id} method #{method}")
          unless OBSERVATION_STATUSES.include?(observation["status"])
            raise InvalidComparison,
                  "record #{id} method #{method} status must be one of #{OBSERVATION_STATUSES.join(', ')}"
          end
          if record["ground_truth"] == "clean" && observation["status"] == "detected"
            raise InvalidComparison,
                  "clean control #{id} method #{method} must record false_positive instead of detected"
          end
        end
      end

      unless records.any? { |record| record["ground_truth"] == "defective" }
        raise InvalidComparison, "raw.records must contain at least one defective record"
      end
      validate_and_normalize_measurements!(raw)
      true
    end

    def observation_status(record, method)
      record.fetch("methods").fetch(method).fetch("status")
    end

    def record_ids(records, cohort: nil, ground_truth: nil)
      selected = records
      selected = selected.select { |record| record["cohort"] == cohort } if cohort
      selected = selected.select { |record| record["ground_truth"] == ground_truth } if ground_truth
      selected.map { |record| record.fetch("id") }
    end

    def detected_ids_for(records, method, cohort: nil)
      matches = records.select do |record|
        (cohort.nil? || record["cohort"] == cohort) &&
          record["ground_truth"] == "defective" &&
          observation_status(record, method) == "detected"
      end
      matches.map { |record| record.fetch("id") }
    end

    def false_positive_ids_for(records, method, cohort: nil)
      matches = records.select do |record|
        (cohort.nil? || record["cohort"] == cohort) &&
          observation_status(record, method) == "false_positive"
      end
      matches.map { |record| record.fetch("id") }
    end

    def method_summary(records, method, method_order, cohort: nil)
      selected = cohort ? records.select { |record| record["cohort"] == cohort } : records
      defects = selected.select { |record| record["ground_truth"] == "defective" }
      clean = selected.select { |record| record["ground_truth"] == "clean" }
      statuses = selected.map { |record| observation_status(record, method) }
      defect_statuses = defects.map { |record| observation_status(record, method) }
      detected_ids = defects.select { |record| observation_status(record, method) == "detected" }
                          .map { |record| record.fetch("id") }
      other_detected_matches = defects.select do |record|
        method_order.any? do |other|
          other != method && observation_status(record, other) == "detected"
        end
      end
      other_detected_ids = other_detected_matches.map { |record| record.fetch("id") }
      unique_ids = detected_ids - other_detected_ids
      duplicate_ids = detected_ids & other_detected_ids
      denominator = defects.length
      {
        "cohort" => cohort || "all",
        "method" => method,
        "record_count" => selected.length,
        "defect_denominator" => denominator,
        "clean_control_count" => clean.length,
        "detected" => detected_ids.length,
        "unique_detections" => unique_ids.length,
        "duplicate_detections" => duplicate_ids.length,
        "missed" => defect_statuses.count("missed"),
        "false_positives" => statuses.count("false_positive"),
        "unverifiable" => statuses.count { |status| UNVERIFIABLE_STATUSES.include?(status) },
        "not_applicable" => statuses.count("not_applicable"),
        "not_run" => statuses.count("not_run"),
        "defects_without_detection" => denominator - detected_ids.length,
        "detection_rate" => denominator.zero? ? nil : (detected_ids.length.to_f / denominator).round(6),
        "detection_rate_denominator" => denominator,
        "detected_ids" => detected_ids,
        "unique_detection_ids" => unique_ids,
        "duplicate_detection_ids" => duplicate_ids,
        "not_success_statuses" => %w[missed false_positive not_applicable not_run unknown unverifiable timeout error]
      }
    end

    def by_cohort_counts(records, ids)
      COHORTS.to_h do |cohort|
        cohort_ids = record_ids(records, cohort: cohort)
        selected = ids & cohort_ids
        [cohort, {
          "count" => selected.length,
          "ids" => selected,
          "defect_denominator" => record_ids(records, cohort: cohort, ground_truth: "defective").length
        }]
      end
    end

    def sequential_addition(records, method_order)
      cumulative_ids = []
      cumulative_false_positives = []
      method_order.each_with_index.map do |method, index|
        detected = detected_ids_for(records, method)
        added = detected - cumulative_ids
        duplicate = detected & cumulative_ids
        cumulative_ids = (cumulative_ids + detected).uniq
        false_positives = false_positive_ids_for(records, method)
        added_false_positives = false_positives - cumulative_false_positives
        cumulative_false_positives = (cumulative_false_positives + false_positives).uniq
        statuses = records.map { |record| observation_status(record, method) }
        {
          "step" => index,
          "method" => method,
          "is_baseline" => index.zero?,
          "method_detected_ids" => detected,
          "remaining_defect_ids" => record_ids(records, ground_truth: "defective") - cumulative_ids,
          "added_unique_ids" => added,
          "added_unique_count" => added.length,
          "duplicate_ids" => duplicate,
          "duplicate_count" => duplicate.length,
          "cumulative_detected_ids" => cumulative_ids.dup,
          "cumulative_detected_count" => cumulative_ids.length,
          "false_positive_ids" => false_positives,
          "added_false_positive_ids" => added_false_positives,
          "cumulative_false_positive_count" => cumulative_false_positives.length,
          "unverifiable_count" => statuses.count { |status| UNVERIFIABLE_STATUSES.include?(status) },
          "not_applicable_count" => statuses.count("not_applicable"),
          "not_run_count" => statuses.count("not_run"),
          "by_cohort" => COHORTS.to_h do |cohort|
            cohort_defect_denominator = record_ids(records, cohort: cohort, ground_truth: "defective").length
            cohort_cumulative = cumulative_ids & record_ids(records, cohort: cohort)
            [cohort, {
              "defect_denominator" => cohort_defect_denominator,
              "added_unique_count" => by_cohort_counts(records, added).dig(cohort, "count"),
              "added_unique_ids" => by_cohort_counts(records, added).dig(cohort, "ids"),
              "duplicate_count" => by_cohort_counts(records, duplicate).dig(cohort, "count"),
              "cumulative_detected_count" => cohort_cumulative.length,
              "cumulative_detected_ids" => cohort_cumulative
            }]
          end
        }
      end
    end

    def leave_one_out(records, method_order)
      full_ids = method_order.flat_map { |method| detected_ids_for(records, method) }.uniq
      result = method_order.to_h do |method|
        remaining = method_order - [method]
        union = remaining.flat_map { |other| detected_ids_for(records, other) }.uniq
        lost = full_ids - union
        [method, {
          "remaining_methods" => remaining,
          "detected_ids" => union,
          "detected_count" => union.length,
          "lost_ids" => lost,
          "lost_count" => lost.length,
          "by_cohort" => COHORTS.to_h do |cohort|
            cohort_ids = record_ids(records, cohort: cohort)
            [cohort, {
              "lost_count" => (lost & cohort_ids).length,
              "lost_ids" => lost & cohort_ids,
              "detected_count" => (union & cohort_ids).length,
              "defect_denominator" => record_ids(records, cohort: cohort, ground_truth: "defective").length
            }]
          end
        }]
      end
      result.merge("full_detected_ids" => full_ids, "full_detected_count" => full_ids.length)
    end

    def order_dependence(records, method_order, steps, leave_one_out_report)
      baseline_ids = detected_ids_for(records, BASELINE_METHOD)
      full_ids = leave_one_out_report.fetch("full_detected_ids")
      earlier_overlap = {}
      later_overlap = {}
      early_position = {}
      method_order.each_with_index do |method, index|
        ids = detected_ids_for(records, method)
        earlier_ids = method_order[0...index].flat_map { |other| detected_ids_for(records, other) }.uniq
        later_ids = method_order[(index + 1)..].flat_map { |other| detected_ids_for(records, other) }.uniq
        earlier_overlap[method] = ids & earlier_ids
        later_overlap[method] = ids & later_ids
        next if index.zero?

        right_after_baseline = ids - baseline_ids
        sequential_added = steps.find { |step| step["method"] == method }.fetch("added_unique_ids")
        early_position[method] = {
          "ids_if_added_right_after_baseline" => right_after_baseline,
          "count_if_added_right_after_baseline" => right_after_baseline.length,
          "sequential_added_count" => sequential_added.length,
          "delta" => right_after_baseline.length - sequential_added.length
        }
      end
      standalone_unique = method_order.to_h do |method|
        others = method_order.reject { |other| other == method }.flat_map { |other| detected_ids_for(records, other) }.uniq
        ids = detected_ids_for(records, method) - others
        [method, { "count" => ids.length, "ids" => ids }]
      end
      depends = method_order.any? do |method|
        method != BASELINE_METHOD &&
          (earlier_overlap.fetch(method).any? || later_overlap.fetch(method).any?)
      end
      {
        "baseline" => BASELINE_METHOD,
        "depends_on_order" => depends,
        "full_detected_ids" => full_ids,
        "sequential_added_counts" => steps.to_h { |step| [step.fetch("method"), step.fetch("added_unique_count")] },
        "standalone_unique_counts" => standalone_unique.transform_values { |entry| entry.fetch("count") },
        "standalone_unique" => standalone_unique,
        "leave_one_out_lost_counts" => method_order.to_h do |method|
          [method, leave_one_out_report.fetch(method).fetch("lost_count")]
        end,
        "earlier_overlap_ids" => earlier_overlap,
        "later_overlap_ids" => later_overlap,
        "early_position_comparison" => early_position,
        "order_sensitive_methods" => method_order.select do |method|
          method != BASELINE_METHOD &&
            (earlier_overlap.fetch(method).any? || later_overlap.fetch(method).any?)
        end,
        "reason" => if depends
          "At least one method detects records already detected by another method; its incremental unique contribution therefore changes with method order."
        else
          "No overlapping detection was observed in this raw data set; order dependence is not demonstrated by these records."
        end
      }
    end

    def compare(raw)
      validate_raw!(raw)
      method_order = raw.fetch("method_order")
      records = raw.fetch("records")
      pricing = raw["pricing"]
      measurements = method_measurements(records, method_order, pricing, raw.fetch("repetitions"))

      standalone = method_order.to_h do |method|
        cohorts = COHORTS.to_h do |cohort|
          [cohort, method_summary(records, method, method_order, cohort: cohort)]
        end
        [method, cohorts.merge("all" => method_summary(records, method, method_order))]
      end
      steps = sequential_addition(records, method_order)
      steps.each { |step| step["measurements"] = measurements.fetch(step.fetch("method")) }
      leave_one_out_report = leave_one_out(records, method_order)
      order_report = order_dependence(records, method_order, steps, leave_one_out_report)
      reported_executed = raw.dig("provenance", "kind") == "executed"

      cohort_denominators = COHORTS.to_h do |cohort|
        selected = records.select { |record| record["cohort"] == cohort }
        defects = selected.select { |record| record["ground_truth"] == "defective" }
        clean = selected.select { |record| record["ground_truth"] == "clean" }
        [cohort, {
          "record_count" => selected.length,
          "defect_denominator" => defects.length,
          "clean_control_count" => clean.length,
          "defect_ids" => defects.map { |record| record.fetch("id") },
          "clean_control_ids" => clean.map { |record| record.fetch("id") }
        }]
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "issue_id" => raw.fetch("issue_id", ISSUE_ID),
        "task_id" => raw.fetch("task_id", TASK_ID),
        "feature_id" => raw.fetch("feature_id", FEATURE_ID),
        "criteria" => raw.fetch("criteria", CRITERIA),
        "provenance" => raw["provenance"],
        "raw_sha256" => canonical_sha256(raw),
        "status" => reported_executed ? "reported_executed" : "reference_fixture",
        "commit" => raw.fetch("commit"),
        "input" => raw.fetch("input"),
        "budget" => raw.fetch("budget"),
        "seed" => raw.key?("seed") ? raw["seed"] : raw.fetch("seeds").first,
        "seeds" => raw.key?("seeds") ? raw["seeds"] : [raw.fetch("seed")],
        "repetitions" => raw.fetch("repetitions"),
        "environment" => raw.fetch("environment"),
        "pricing" => pricing,
        "method_order" => method_order,
        "baseline" => BASELINE_METHOD,
        "cohorts" => COHORTS,
        "denominators" => cohort_denominators,
        "records_total" => records.length,
        "standalone" => standalone,
        "sequential_addition" => steps,
        "leave_one_out" => leave_one_out_report,
        "order_dependence" => order_report,
        "measurements" => measurements,
        "reused_components" => {
          "issue_38_mutation_runner_adapters" => VerificationPortfolio::MutationRunner::ADAPTERS,
          "method_adapter_map" => METHOD_ADAPTER_MAP,
          "issue_38_evaluation_matrix_artifact_kind" => EvaluationMatrix::ARTIFACT_KIND,
          "issue_38_evaluation_matrix_schema_version" => EvaluationMatrix::ARTIFACT_SCHEMA_VERSION,
          "axons_artifacts_referenced" => %w[AXON-01 AXON-02 AXON-03 AXON-04]
        },
        "claims" => {
          "general_defect_free_guarantee" => false,
          "scope" => "Only the recorded neutral fixture, commit, input, budget, seeds, and environments are described. Detection counts do not establish general absence of defects.",
          "zero_additional_effect_preserved" => true,
          "cost_increase_preserved" => true,
          "not_applicable_or_not_run_counted_as_success" => false,
          "unmeasured_distinct_from_zero" => true
        },
        "limitations" => [
          "Published real defects and artificial mutants are separate cohorts and are never merged into a real-defect rate.",
          "not_applicable, not_run, unknown, unverifiable, timeout, and error outcomes are never counted as successful detections.",
          "Unmeasured elapsed time, LLM usage/cost, manual time, and proof repair time remain unmeasured rather than zero.",
          "Detection counts are finite observations over the recorded inputs; they do not prove general defect-free correctness.",
          "The comparison consumes raw observations and does not itself invent missing measurements or rerun skipped methods."
        ]
      }
    end

    def format_number(value)
      return "unmeasured" if value.nil?

      if value.is_a?(Float)
        value == value.to_i ? value.to_i.to_s : format("%.6f", value).sub(/0+\z/, "").sub(/\.\z/, "")
      else
        value.to_s
      end
    end

    def format_summary(summary)
      return "unmeasured" if summary.nil?

      case summary["status"]
      when "unmeasured"
        "unmeasured"
      when "partial_unmeasured"
        "unmeasured (measured samples=#{summary['measured_count']}, unmeasured=#{summary['unmeasured_count']})"
      else
        format_number(summary["total"])
      end
    end

    def markdown_table(headers, rows)
      lines = []
      lines << "| #{headers.join(' | ')} |"
      lines << "| #{headers.map { '---' }.join(' | ')} |"
      rows.each { |row| lines << "| #{row.map { |cell| cell.to_s.gsub('|', '\\|') }.join(' | ')} |" }
      lines.join("\n")
    end

    def render_markdown(report)
      lines = []
      lines << "# AXON-05 verification method comparison"
      lines << ""
      lines << "- status: `#{report.fetch('status')}`"
      lines << "- issue/task: `#{report.fetch('issue_id')}` / `#{report.fetch('task_id')}`"
      lines << "- commit: `#{report.fetch('commit')}`"
      lines << "- input: `#{report.dig('input', 'id')}` (`#{report.dig('input', 'path')}`)"
      lines << "- seed(s): `#{report.fetch('seeds').join(', ')}`; repetitions: `#{report.fetch('repetitions')}`"
      lines << "- budget: `#{canonical_json(report.fetch('budget'))}`"
      lines << "- environment: `#{canonical_json(report.fetch('environment'))}`"
      lines << "- baseline: `#{report.fetch('baseline')}`"
      lines << ""
      lines << "## Denominators by cohort"
      lines << ""
      lines << markdown_table(
        %w[cohort records defect_denominator clean_controls],
        COHORTS.map do |cohort|
          entry = report.dig("denominators", cohort)
          [cohort, entry.fetch("record_count"), entry.fetch("defect_denominator"), entry.fetch("clean_control_count")]
        end
      )
      lines << ""
      lines << "## Sequential addition (baseline + methods)"
      lines << ""
      rows = report.fetch("sequential_addition").map do |step|
        measurements = step.fetch("measurements")
        [
          step.fetch("step"),
          step.fetch("method"),
          step.fetch("added_unique_count"),
          step.fetch("duplicate_count"),
          step.fetch("cumulative_detected_count"),
          step.fetch("cumulative_false_positive_count"),
          step.fetch("unverifiable_count"),
          step.fetch("not_applicable_count"),
          step.fetch("not_run_count"),
          format_summary(measurements.fetch("elapsed_ms")),
          format_summary(measurements.dig("llm", "cost_usd")),
          format_summary(measurements.fetch("manual_minutes")),
          format_summary(measurements.fetch("proof_repair_minutes_after_spec_change"))
        ]
      end
      lines << markdown_table(
        %w[step method added_unique duplicate cumulative_unique cumulative_fp unverifiable not_applicable not_run elapsed_ms llm_cost_usd manual_minutes proof_repair_minutes],
        rows
      )
      lines << ""
      lines << "Additional effects of zero and cost increases are shown as measured; they are not hidden or reclassified."
      lines << ""
      lines << "## Standalone and ablation results by cohort"
      lines << ""
      cohort_rows = []
      COHORTS.each do |cohort|
        report.fetch("method_order").each do |method|
          entry = report.dig("standalone", method, cohort)
          cohort_rows << [
            cohort,
            method,
            entry.fetch("defect_denominator"),
            entry.fetch("detected"),
            entry.fetch("unique_detections"),
            entry.fetch("duplicate_detections"),
            entry.fetch("missed"),
            entry.fetch("false_positives"),
            entry.fetch("unverifiable"),
            entry.fetch("not_applicable"),
            entry.fetch("not_run"),
            entry.fetch("detection_rate").nil? ? "n/a" : format_summary({ "status" => "measured", "total" => entry.fetch("detection_rate") })
          ]
        end
      end
      lines << markdown_table(
        %w[cohort method defect_denominator detected unique duplicate missed false_positive unverifiable not_applicable not_run detection_rate],
        cohort_rows
      )
      lines << ""
      lines << "## Standalone, leave-one-out, and order dependence"
      lines << ""
      order_rows = report.fetch("method_order").map do |method|
        early = report.dig("order_dependence", "early_position_comparison", method)
        [
          method,
          report.dig("order_dependence", "standalone_unique_counts", method),
          report.dig("order_dependence", "leave_one_out_lost_counts", method),
          report.dig("order_dependence", "sequential_added_counts", method),
          early ? early.fetch("delta") : 0,
          order_dependence?(report, method)
        ]
      end
      lines << markdown_table(
        %w[method standalone_unique leave_one_out_lost sequential_added early_position_delta order_sensitive],
        order_rows
      )
      lines << ""
      lines << "- order dependence demonstrated: `#{report.dig('order_dependence', 'depends_on_order')}`"
      lines << "- order sensitive methods: `#{report.dig('order_dependence', 'order_sensitive_methods').join(', ')}`"
      lines << "- #{report.dig('order_dependence', 'reason')}"
      lines << ""
      lines << "## Measurements (unmeasured is distinct from zero)"
      lines << ""
      measurement_rows = []
      report.fetch("method_order").each do |method|
        (MEASUREMENT_KEYS + ["llm_cost_usd"]).each do |metric|
          summary = if metric == "llm_cost_usd"
            report.dig("measurements", method, "llm", "cost_usd")
          else
            report.dig("measurements", method, metric)
          end
          measurement_rows << [
            method,
            metric,
            summary.fetch("status"),
            format_summary(summary),
            summary["mean"].nil? ? "n/a" : format_number(summary["mean"]),
            summary["variance"].nil? ? "n/a" : format_number(summary["variance"]),
            summary["stddev"].nil? ? "n/a" : format_number(summary["stddev"]),
            summary.fetch("measured_count"),
            summary.fetch("unmeasured_count")
          ]
        end
      end
      lines << markdown_table(
        %w[method metric status total mean variance stddev measured_count unmeasured_count],
        measurement_rows
      )
      lines << ""
      lines << "## Claims and limitations"
      lines << ""
      lines << "- General defect-free guarantee claimed: `#{report.dig('claims', 'general_defect_free_guarantee')}`"
      lines << "- 検出数から一般的な無欠陥保証を主張しない (detection counts are not a general defect-free guarantee)."
      report.fetch("limitations").each { |limitation| lines << "- #{limitation}" }
      lines << ""
      lines.join("\n")
    end

    def order_dependence?(report, method)
      return false if method == BASELINE_METHOD

      report.dig("order_dependence", "order_sensitive_methods").include?(method)
    end
  end
end
