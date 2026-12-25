# frozen_string_literal: true

require "json"

module RailsFormal
  # An incomplete observation cannot establish either a kill or survival.
  module NeutralObservation
    class Incomplete < StandardError; end
    module_function

    # The harness decodes ":read" as a Symbol. JSON alone loses that type.
    def encode_argument(value)
      case value
      when Symbol then ":#{value}"
      when Array then value.map { |item| encode_argument(item) }
      else value
      end
    end

    def failures(run, expected)
      unless run["status"] == "ok" && run["command_status"].eql?(0) &&
             !run["timed_out"] && run["exception"].nil?
        raise Incomplete, "runtime failed (exit #{run['command_status'].inspect}): #{run['stderr'].to_s[0, 300]}"
      end
      values = JSON.parse(run["stdout"].to_s)
      unless values.is_a?(Array) && !expected.empty? && values.length == expected.length
        raise Incomplete, "expected exactly #{expected.length} vector results"
      end
      expected.each_with_index.filter_map do |value, index|
        actual = values[index]
        { "index" => index, "expected" => value, "actual" => actual } unless actual.eql?(value)
      end
    rescue JSON::ParserError
      raise Incomplete, "runtime output was not JSON"
    end

    def check_harness!(command, payload, count)
      unless command["success"] == true && payload.is_a?(Hash) && payload["passed"] == true &&
             count.positive? && payload["vectors"].eql?(count) && payload["failures"] == [] &&
             payload["results"].is_a?(Array) && payload["results"].length == count &&
             payload["results"].all? { |row| row.is_a?(Hash) && row["passed"] == true }
        raise Incomplete, "coverage harness did not confirm all #{count} vectors"
      end
    end
  end
end
