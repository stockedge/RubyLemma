# frozen_string_literal: true

require "digest"
require "json"
require_relative "gen03"
require_relative "gen04"

module RailsFormal
  # GEN-07.W1: search for an unobserved input over the common applicability
  # domain where two typed Gen04 candidates predict different values, replay
  # that input through a caller-supplied callable, and fail closed as unknown
  # when no witness or replay is available.
  module Gen07
    SCHEMA_VERSION = 1
    DEFAULT_MAX_TRIALS = 10_000

    module_function

    def distinguish(group, left, right, domain:, replay:, max_trials: DEFAULT_MAX_TRIALS)
      left_id = left.is_a?(Hash) ? left["id"] : nil
      right_id = right.is_a?(Hash) ? right["id"] : nil
      left_compiled = nil
      right_compiled = nil

      unless replay.respond_to?(:call)
        return unknown(reason: "replay_not_callable", left_id: left_id, right_id: right_id)
      end

      begin
        context = Gen03.normalize_group(group)
        variables = context.fetch(:variables)
        unless variables.length == 1
          return unknown(reason: "unsupported_input_arity", left_id: left_id, right_id: right_id)
        end

        variable = variables.keys.first
        input_type = context.fetch(:input_type)
        output_type = context.fetch(:output_type)

        left_compiled = Gen04.compile(group, left)
        right_compiled = Gen04.compile(group, right)
      rescue ArgumentError => error
        return unknown(
          reason: "invalid_candidate_or_group",
          left_id: left_id,
          right_id: right_id,
          detail: error.message,
          left_compiled: left_compiled,
          right_compiled: right_compiled
        )
      end

      left_payload = left_compiled.fetch("payload_sha256")
      right_payload = right_compiled.fetch("payload_sha256")
      left_lean = sha256(left_compiled.fetch("lean_source"))
      right_lean = sha256(right_compiled.fetch("lean_source"))
      hashes = {
        left_id: left_id,
        right_id: right_id,
        left_payload: left_payload,
        right_payload: right_payload,
        left_lean: left_lean,
        right_lean: right_lean
      }

      limit = max_trials
      unless limit.is_a?(Integer) && limit >= 0
        return unknown(reason: "invalid_search_budget", **hashes)
      end

      observed_inputs = {}
      context.fetch(:expectations).each do |row|
        ok, scalar = scalar_for_input(row["input"], variable, input_type)
        observed_inputs[[input_type, scalar]] = true if ok
      end

      trials = 0
      limited = false
      begin
        each_domain_value(domain) do |raw_input|
          if trials >= limit
            limited = true
            break
          end
          trials += 1

          ok, scalar = scalar_for_input(raw_input, variable, input_type)
          next unless ok
          next if observed_inputs.key?([input_type, scalar])

          begin
            left_pre = Gen04.evaluate(left.fetch("pre"), scalar, variable: variable)
            right_pre = Gen04.evaluate(right.fetch("pre"), scalar, variable: variable)
          rescue ArgumentError => error
            return unknown(
              reason: "candidate_evaluation_failed",
              input: raw_input,
              trials_used: trials,
              detail: error.message,
              **hashes
            )
          end
          next unless left_pre == true && right_pre == true

          begin
            left_prediction = Gen04.evaluate(left.fetch("body"), scalar, variable: variable)
            right_prediction = Gen04.evaluate(right.fetch("body"), scalar, variable: variable)
          rescue ArgumentError => error
            return unknown(
              reason: "candidate_evaluation_failed",
              input: raw_input,
              trials_used: trials,
              detail: error.message,
              **hashes
            )
          end
          next if left_prediction == right_prediction

          begin
            observed = replay.call(raw_input)
          rescue StandardError => error
            return unknown(
              reason: "replay_failure",
              input: raw_input,
              left: left_prediction,
              right: right_prediction,
              observed: nil,
              trials_used: trials,
              detail: "#{error.class}: #{error.message}",
              **hashes
            )
          end

          return build_result(
            status: "distinguished",
            input: raw_input,
            left: left_prediction,
            right: right_prediction,
            observed: observed,
            trials_used: trials,
            search_is_exhaustive: true,
            **hashes
          )
        end
      rescue ArgumentError => error
        return unknown(reason: "invalid_domain", detail: error.message, **hashes)
      end

      unknown(
        reason: limited ? "search_limit_exhausted" : "no_distinguishing_input_in_domain",
        search_is_exhaustive: !limited,
        trials_used: trials,
        **hashes
      )
    end

    # Reproposal always uses a new candidate id. Every proof attached to the
    # superseded id is returned as invalidated together with an explicit
    # recheck request; this does not approve the new candidate.
    def repropose(group, old_candidate = nil, new_candidate = nil, **options)
      old_arg = options[:old_candidate_id] || options[:old_candidate] || old_candidate
      new_arg = options[:new_candidate] || new_candidate
      old_id = old_arg.is_a?(Hash) ? old_arg["id"] : old_arg
      raise ArgumentError, "old candidate id is required" unless old_id.is_a?(String) && !old_id.empty?
      raise ArgumentError, "new candidate is required" if new_arg.nil?

      new_id = new_arg.is_a?(Hash) ? new_arg["id"] : nil
      raise ArgumentError, "new candidate id is required" unless new_id.is_a?(String) && !new_id.empty?
      raise ArgumentError, "reproposal requires a new candidate id" if new_id == old_id

      compiled = Gen04.compile(group, new_arg)
      proofs = options[:old_proofs] || (options[:old_proof] ? [options[:old_proof]] : [])
      invalidated = Array(proofs).map do |proof|
        if proof.is_a?(Hash)
          proof.merge(
            "status" => "invalidated",
            "old_proof_status" => "invalidated",
            "invalidated_by" => new_id
          )
        else
          { "status" => "invalidated", "old_candidate_id" => old_id, "invalidated_by" => new_id }
        end
      end

      recheck_request = {
        "required" => true,
        "reason" => "stale_candidate_id",
        "old_candidate_id" => old_id,
        "new_candidate_id" => new_id,
        "recheck_required" => true,
        "connection_status" => "pending_work_08_and_gen05"
      }

      {
        "schema_version" => SCHEMA_VERSION,
        "status" => "reproposed",
        "group_id" => group.is_a?(Hash) ? group["id"] : nil,
        "old_candidate_id" => old_id,
        "new_candidate_id" => new_id,
        "new_payload_sha256" => compiled.fetch("payload_sha256"),
        "new_lean_sha256" => sha256(compiled.fetch("lean_source")),
        "old_proof_status" => "invalidated",
        "invalidated_proofs" => invalidated,
        "recheck_request" => recheck_request
      }
    end

    def unknown(reason:, input: nil, left: nil, right: nil, observed: nil,
                left_id: nil, right_id: nil, left_payload: nil, right_payload: nil,
                left_lean: nil, right_lean: nil, left_compiled: nil, right_compiled: nil,
                trials_used: nil, search_is_exhaustive: nil,
                detail: nil, **)
      left_payload ||= left_compiled && left_compiled["payload_sha256"]
      right_payload ||= right_compiled && right_compiled["payload_sha256"]
      left_lean ||= left_compiled && sha256(left_compiled["lean_source"])
      right_lean ||= right_compiled && sha256(right_compiled["lean_source"])
      build_result(
        status: "unknown",
        input: input,
        left: left,
        right: right,
        observed: observed,
        left_id: left_id,
        right_id: right_id,
        left_payload: left_payload,
        right_payload: right_payload,
        left_lean: left_lean,
        right_lean: right_lean,
        trials_used: trials_used,
        search_is_exhaustive: search_is_exhaustive,
        detail: detail,
        reason: reason
      )
    end

    def build_result(status:, input: nil, left: nil, right: nil, observed: nil,
                     left_id: nil, right_id: nil, left_payload: nil, right_payload: nil,
                     left_lean: nil, right_lean: nil, trials_used: nil,
                     search_is_exhaustive: nil, detail: nil, reason: nil)
      result = {
        "schema_version" => SCHEMA_VERSION,
        "status" => status,
        "input" => input,
        "left" => left,
        "right" => right,
        "observed" => observed,
        "left_id" => left_id,
        "right_id" => right_id,
        "left_payload_sha256" => left_payload,
        "right_payload_sha256" => right_payload,
        "payload_hashes" => {
          "left" => left_payload,
          "right" => right_payload
        },
        "left_lean_sha256" => left_lean,
        "right_lean_sha256" => right_lean,
        "input_sha256" => input.nil? ? nil : sha256(JSON.generate(canonical(input))),
        "trials_used" => trials_used,
        "search_is_exhaustive" => search_is_exhaustive,
        "reason" => reason
      }
      result["detail"] = detail if detail
      result
    end

    def each_domain_value(domain, &block)
      case domain
      when Hash
        if domain.key?("values")
          values = domain.fetch("values")
          raise ArgumentError, "domain.values must be enumerable" unless values.respond_to?(:each)

          values.each(&block)
        elsif domain.key?("min") && domain.key?("max")
          min = domain.fetch("min")
          max = domain.fetch("max")
          step = domain.fetch("step", 1)
          raise ArgumentError, "domain bounds must be integers" unless min.is_a?(Integer) && max.is_a?(Integer)
          raise ArgumentError, "domain step must be a positive integer" unless step.is_a?(Integer) && step.positive?

          value = min
          while value <= max
            block.call(value)
            value += step
          end
        else
          raise ArgumentError, "domain hash must contain values or min/max"
        end
      when Range
        domain.each(&block)
      else
        raise ArgumentError, "domain must be enumerable" unless domain.respond_to?(:each)

        domain.each(&block)
      end
    end

    def scalar_for_input(input, variable, input_type)
      value = case input
              when Array
                return [false, nil] unless input.length == 1

                input.first
              when Hash
                if input.key?(variable)
                  input.fetch(variable)
                elsif input.length == 1
                  input.values.first
                else
                  return [false, nil]
                end
              else
                input
              end
      return [false, nil] unless literal_type(value) == input_type

      [true, value]
    end

    def literal_type(value)
      return "Int" if value.is_a?(Integer)
      return "Bool" if value == true || value == false

      nil
    end

    def canonical(value)
      case value
      when Hash
        value.keys.map(&:to_s).sort.to_h do |key|
          original = value.key?(key) ? key : value.keys.find { |k| k.to_s == key }
          [key, canonical(value.fetch(original))]
        end
      when Array
        value.map { |child| canonical(child) }
      else
        value
      end
    end

    def sha256(text)
      Digest::SHA256.hexdigest(text.to_s)
    end
  end
end
