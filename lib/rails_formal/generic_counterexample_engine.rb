# frozen_string_literal: true

require "digest"
require "json"
require "time"

module RailsFormal
  # Work 3: Generic, domain-agnostic Counterexample Generation & Shrinking Engine.
  #
  # Completely independent of any specific Ruby/Rails method name or defect ID:
  # - Typed input domain specifications (`int`, `bool`, `enum`, `string`, `array`, `record`)
  # - Boundary values (min, max, 0, 1, -1, empty, singleton, duplicate)
  # - Deterministic seeded Property-Based Testing (PBT)
  # - Iterative delta/value shrinking with explicit minimality metric (`size_score`)
  #   and full search-space / shrink-trace recording
  # - Serializable counterexample payloads for real DB materialization & replay
  module GenericCounterexampleEngine
    SCHEMA_VERSION = 1
    KIND = "rails_formal_generic_counterexample_search"

    module_function

    def boundary_values(domain)
      d = domain.transform_keys(&:to_s)
      case d.fetch("type")
      when "int"
        lo = d.fetch("min", -100)
        hi = d.fetch("max", 100)
        critical = Array(d["critical_values"]).select { |value| value.is_a?(Integer) }
        ([lo, hi, 0, 1, -1, 2, -2] + critical).select { |v| v >= lo && v <= hi }.uniq
      when "bool"
        [false, true]
      when "enum"
        Array(d.fetch("values")).uniq
      when "string"
        Array(d["values"] || ["", "a", "x_1"]).uniq
      when "array"
        elem_b = boundary_values(d.fetch("element"))
        min_l = d.fetch("min_length", 0)
        max_l = d.fetch("max_length", 4)
        out = []
        out << [] if min_l == 0
        out << [elem_b.first] if min_l <= 1 && max_l >= 1 && !elem_b.empty?
        if min_l <= 2 && max_l >= 2 && !elem_b.empty?
          out << [elem_b.first, elem_b.first] # duplicate boundary!
          out << [elem_b.first, elem_b.last] if elem_b.length >= 2
        end
        out.uniq
      when "record"
        fields = d.fetch("fields")
        field_keys = fields.keys.map(&:to_s)
        per_field = field_keys.map { |k| boundary_values(fields[k] || fields[k.to_sym]) }
        # Cartesian product capped to avoid combinatorial explosion
        combos = [{}]
        field_keys.zip(per_field).each do |k, vals|
          next_combos = []
          combos.each do |acc|
            vals.each do |v|
              next_combos << acc.merge(k => v)
              break if next_combos.length >= 256
            end
            break if next_combos.length >= 256
          end
          combos = next_combos
        end
        combos
      else
        raise ArgumentError, "unsupported domain type: #{d['type'].inspect}"
      end
    end

    def sample_value(domain, rng)
      d = domain.transform_keys(&:to_s)
      case d.fetch("type")
      when "int"
        rng.rand(d.fetch("min", -100)..d.fetch("max", 100))
      when "bool"
        rng.rand < 0.5
      when "enum"
        vals = Array(d.fetch("values"))
        vals[rng.rand(vals.length)]
      when "string"
        vals = Array(d["values"] || ["", "a", "foo", "bar\\1"])
        vals[rng.rand(vals.length)]
      when "array"
        len = rng.rand(d.fetch("min_length", 0)..d.fetch("max_length", 4))
        Array.new(len) { sample_value(d.fetch("element"), rng) }
      when "record"
        d.fetch("fields").each_with_object({}) do |(k, sub), h|
          h[k.to_s] = sample_value(sub, rng)
        end
      else
        raise ArgumentError, "unsupported domain type: #{d['type'].inspect}"
      end
    end

    def size_score(value)
      case value
      when Integer then value.abs
      when TrueClass then 1
      when FalseClass, NilClass then 0
      when String then value.length
      when Array then value.length * 10 + value.sum { |e| size_score(e) }
      when Hash then value.values.sum { |v| size_score(v) }
      else 1
      end
    end

    def shrink_candidates(domain, value)
      d = domain.transform_keys(&:to_s)
      case d.fetch("type")
      when "int"
        lo = d.fetch("min", -100)
        hi = d.fetch("max", 100)
        cands = []
        cands << 0 if value != 0
        cands << 1 if value.abs > 1
        cands << -1 if value < -1
        cands << (value / 2) if value.abs > 1
        cands << (value > 0 ? value - 1 : value + 1) if value != 0
        cands.select { |v| v >= lo && v <= hi && v != value && v.abs < value.abs }.uniq
      when "bool"
        value ? [false] : []
      when "enum", "string"
        []
      when "array"
        min_l = d.fetch("min_length", 0)
        cands = []
        if value.length > min_l
          value.each_index { |i| cands << (value[0...i] + value[(i + 1)..]) }
        end
        value.each_with_index do |el, i|
          shrink_candidates(d.fetch("element"), el).each do |shrunk_el|
            copy = value.dup
            copy[i] = shrunk_el
            cands << copy
          end
        end
        cands.uniq
      when "record"
        cands = []
        d.fetch("fields").each do |k, sub|
          ks = k.to_s
          shrink_candidates(sub, value.fetch(ks)).each do |sv|
            cands << value.merge(ks => sv)
          end
        end
        cands.uniq
      else
        []
      end
    end

    def shrink_counterexample(domain:, initial_input:, max_steps: 64, &predicate_fails)
      current = initial_input
      current_score = size_score(current)
      steps = 0
      local_minimum_proved = false
      final_candidate_count = 0
      final_evaluated_count = 0

      loop do
        candidates = shrink_candidates(domain, current).select { |cand| size_score(cand) < current_score }
        final_candidate_count = candidates.length
        final_evaluated_count = 0
        if candidates.empty?
          local_minimum_proved = true
          break
        end

        improved = nil
        candidates.each do |cand|
          break if steps >= max_steps
          steps += 1
          final_evaluated_count += 1
          if predicate_fails.call(cand)
            improved = cand
            break
          end
        end
        if improved
          current = improved
          current_score = size_score(current)
          next
        end

        local_minimum_proved = final_evaluated_count == final_candidate_count
        break
      end

      {
        "initial_input" => initial_input,
        "initial_size_score" => size_score(initial_input),
        "minimized_input" => current,
        "minimized_size_score" => current_score,
        "shrink_steps" => steps,
        "minimality" => local_minimum_proved ? "1step_minimal_under_size_score" : "budget_exhausted_not_known_local_minimum",
        "minimality_definition" => local_minimum_proved ?
          "local_1step_minimal_under_size_score_within_max_steps" : "budget_exhausted_not_known_local_minimum",
        "local_minimum_proved" => local_minimum_proved,
        "budget_exhausted" => !local_minimum_proved && steps >= max_steps,
        "final_neighborhood_candidate_count" => final_candidate_count,
        "final_neighborhood_evaluated_count" => final_evaluated_count
      }
    end

    # Generic search: runs boundary values + seeded PBT trials against an
    # arbitrary `observe` proc and independent `expect` proc, then shrinks the
    # first counterexample found.
    def search(domain:, seed: 42, trials: 40, max_boundary: 64, shrink_max_steps: 64, observe:, expect:)
      rng = Random.new(seed)
      boundaries = boundary_values(domain).first(max_boundary)
      randoms = Array.new(trials) { sample_value(domain, rng) }
      candidates = (boundaries + randoms).uniq

      tested_count = 0
      passed_count = 0
      failures = []

      candidates.each do |input|
        tested_count += 1
        observed = observe.call(input)
        expected = expect.call(input)
        if observed == expected
          passed_count += 1
        else
          failures << { "input" => input, "observed" => observed, "expected" => expected }
        end
      end

      shrunk = nil
      if !failures.empty?
        first_fail = failures.min_by { |f| size_score(f["input"]) }
        shrunk_info = shrink_counterexample(domain: domain, initial_input: first_fail["input"], max_steps: shrink_max_steps) do |cand|
          observe.call(cand) != expect.call(cand)
        end
        min_in = shrunk_info["minimized_input"]
        shrunk = shrunk_info.merge(
          "observed" => observe.call(min_in),
          "expected" => expect.call(min_in)
        )
      end

      result = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "executed_at" => Time.now.utc.iso8601,
        "search_space" => {
          "domain" => domain,
          "seed" => seed,
          "boundary_count" => boundaries.length,
          "random_trial_count" => trials,
          "unique_inputs_tested" => tested_count
        },
        "passed_count" => passed_count,
        "failure_count" => failures.length,
        "counterexample_found" => !failures.empty?,
        "minimal_counterexample" => shrunk
      }
      result["counterexample_sha256"] = Digest::SHA256.hexdigest(JSON.generate(shrunk)) if shrunk
      result
    end
  end
end
