# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  # Bind two stateful Rails projections to the request that preceded each read.
  # Only observed inputs enter LookupRules. No general query semantics are inferred.
  module LeaveReadObservations
    module_function

    COLUMNS = {
      "LeaveRequestRecord" => %w[id employee_id request_key requested_days],
      "LeaveAuditRecord" => %w[request_id event]
    }.freeze

    def applicable?(klass, method, expectations)
      method == "pluck" && COLUMNS.key?(klass) && expectations.any? do |exp|
        exp.dig("operation", "args") == columns(klass)
      end
    end

    def columns(klass)
      COLUMNS.fetch(klass).map { |name| { "type" => "symbol", "name" => name } }
    end

    def rows(report, klass, expectations)
      probe = report.fetch("runtime_probe")
      trace = probe.fetch("trace_payload")
      digest = Digest::SHA256.hexdigest(JSON.pretty_generate(trace))
      return [] unless probe["passed"] && probe["observer_complete"] && probe["trace_digest"] == digest &&
                       report["observation_status"] == "source_unchanged"

      examples = trace.fetch("examples")
      by_id = examples.to_h { |example| [example.fetch("id"), example] }
      return [] unless by_id.size == examples.size

      used = {}
      training = expectations.flat_map do |exp|
        return [] unless exp.dig("operation", "args") == columns(klass) && exp["execution_status"] == "passed" &&
                         exp["runtime_match_status"] == "matched" && exp["stubs_and_mocks"] == [] &&
                         exp["runtime_evidence"].is_a?(Array) && exp["runtime_evidence"].any?

        example = by_id.fetch(exp.fetch("runtime_example_id"))
        exp.fetch("runtime_evidence").map do |event|
          ordinal = event.fetch("runtime_call_ordinal")
          key = [example.fetch("id"), ordinal]
          return [] if used[key] || event["runtime_example_id"] != key.first ||
                       event["expectation_id"] != exp["expectation_id"] || event["trace_digest"] != digest ||
                       event["source_digest"] != report["source_digest"]

          used[key] = true
          row = bind(example, klass, event, ordinal)
          return [] unless row

          row
        end
      end
      reads = examples.sum do |example|
        example.fetch("calls").count { |call| call["target_class"] == klass && call["target_method"] == "pluck" }
      end
      training.size == reads ? training : []
    rescue KeyError, TypeError, IndexError, NoMethodError
      []
    end

    def bind(example, klass, event, ordinal)
      return unless ordinal.is_a?(Integer) && ordinal.positive? &&
                    event["runtime_example_id"] == example["id"] && event["runtime_call_ordinal"] == ordinal

      calls = example.fetch("calls").select do |call|
        call["target_class"] == klass && call["target_method"] == "pluck" &&
          call.dig("leave_read", "expectation_ordinal") == ordinal
      end
      return unless calls.one?

      call = calls.first
      read = call.fetch("leave_read")
      requests = example.fetch("leave_requests")
      index = requests.rindex { |request| request.fetch("after_expectations") < ordinal }
      return unless index && index == read["request_index"]

      request = requests.fetch(index)
      return unless read["request"] == request

      params = request.fetch("params")
      return unless request["method"] == "POST" && request["path"] == "/leave/requests" &&
                    request["status"].is_a?(Integer) && %w[employee_id requested_days idempotency_key].all? { |k| params[k].is_a?(String) }

      assertion = example.fetch("expectation_calls").fetch(ordinal - 1)
      state = read["rows"]
      return unless state.is_a?(Array) && state.all? { |row| row.is_a?(Hash) }


      projected = state.map { |record| record.fetch_values(*COLUMNS.fetch(klass)) }
      return unless call["args_serializable"] && call["returned_serializable"] && call["kwargs"] == {} &&
                    assertion["expected_arg_serializable"] && assertion["target_serializable"] &&
                    event["target_serializable"] && event["expected_argument_serializable"] &&
                    call["args"] == columns(klass) && call["raised"].nil? && call["returned"] == projected &&
                    assertion["iteration"] == ordinal && assertion["outcome"] == "passed" &&
                    assertion["verb"] == "to" && assertion["matcher_class"] == "RSpec::Matchers::BuiltIn::Eq" &&
                    assertion["observed_target"] == projected && assertion["expected_arg"] == projected &&
                    event["observed_value"] == projected && event["expected_argument"] == projected &&
                    event["outcome"] == "passed" && event["call_site"] == assertion["call_site"]

      { "input" => [klass, COLUMNS.fetch(klass), request.except("after_expectations"), state],
        "output" => projected, "polarity" => "to", "operator" => "==",
        "request_index" => index, "evidence_id" => event.fetch("execution_id") }
    end
  end
end
