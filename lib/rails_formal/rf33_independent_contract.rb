# frozen_string_literal: true

require "digest"
require "json"

module RailsFormal
  # Independent relational oracle for the real Rails and Quint observations
  # exported by test/rf33_request_replay_test.rb. This checks business outcomes
  # from submitted calls and durable row observations, without using the PBT
  # generator or the request-trial verifier.
  module Rf33IndependentContract
    module_function

    def verify!(result)
      raise ArgumentError, "invalid RF33 result" unless result.is_a?(Hash)

      traces = result.fetch("traces")
      quint = result.fetch("quint")
      commands = result.fetch("commands")
      raise ArgumentError, "expected nonempty seeded execution commands" unless
        commands.is_a?(Array) && commands.size >= 2 && commands.all? { |row| valid_command?(row) }

      # These fields are reported metadata. The test that invokes this checker
      # separately captures the subprocess exit; this checker never treats the
      # receipt itself as attestation that an execution took place.
      rails_commands = commands.select { |row| rails_property_command?(row.fetch("argv")) }
      quint_commands = commands.select { |row| quint_model_command?(row.fetch("argv")) }
      raise ArgumentError, "expected distinct Rails property and Quint model command records" unless
        rails_commands.one? && quint_commands.one? && (rails_commands + quint_commands).uniq.size == commands.size

      raise ArgumentError, "expected 32 nonempty Rails request histories" unless
        traces.is_a?(Array) && traces.length == 32 && traces.all? { |trace| trace.is_a?(Array) && trace.length == 5 }
      raise ArgumentError, "Quint output does not cover every Rails observation" unless
        quint.is_a?(Array) && quint.length == 160

      expected_quint = []
      create_count = replay_count = conflict_count = 0
      traces.each_with_index do |trace, trial|
        first = trace.first
        key = first.fetch("key")
        first_days = first.fetch("days")
        raise ArgumentError, "empty request key or invalid payload" unless
          key.is_a?(String) && !key.empty? && trace.all? { |call| call.fetch("key") == key && call.fetch("days").is_a?(Integer) }

        trace.each_with_index do |call, step|
          expected_status = if step.zero?
                              201
                            elsif call.fetch("days") == first_days
                              200
                            else
                              409
                            end
          actual = call.values_at("key", "status", "stored_key", "stored_days", "audits", "used")
          expected = [key, expected_status, key, first_days, 1, 0]
          raise ArgumentError, "Rails retry/conflict or durable-row mismatch at #{trial}:#{step}" unless actual == expected

          create_count += 1 if expected_status == 201
          replay_count += 1 if expected_status == 200
          conflict_count += 1 if expected_status == 409
          expected_quint << [key, expected_status, first_days, 1, 0]
        end
      end
      raise ArgumentError, "Quint output diverges from independent expected rows" unless quint == expected_quint
      raise ArgumentError, "empty retry/conflict coverage" unless create_count.positive? && replay_count.positive? && conflict_count.positive?

      { "status" => "observations_match", "close_allowed" => false, "attestation" => false,
        "seed" => 33, "histories" => traces.length,
        "calls" => expected_quint.length, "created" => create_count,
        "replayed" => replay_count, "conflicted" => conflict_count,
        "observations_sha256" => Digest::SHA256.hexdigest(JSON.generate([traces, quint])) }
    rescue KeyError, NoMethodError, TypeError
      raise ArgumentError, "malformed RF33 observation result"
    end

    def valid_command?(row)
      row.is_a?(Hash) && row["argv"].is_a?(Array) && !row["argv"].empty? && row["exit_code"] == 0 &&
        row["stdout_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/) &&
        row["stderr_sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
    end
    private_class_method :valid_command?

    def rails_property_command?(argv)
      argv.is_a?(Array) && argv.include?("spec/request_idempotency_property_spec.rb") &&
        argv.each_cons(2).any? { |option, value| option == "--seed" && value == "33" } &&
        argv.each_cons(2).any? { |option, value| option == "--format" && value == "json" }
    end
    private_class_method :rails_property_command?

    def quint_model_command?(argv)
      argv.is_a?(Array) && argv[1] == "run" && argv[2].is_a?(String) &&
        File.basename(argv[2]) == "request_retries.qnt" && argv.include?("--backend=typescript") &&
        argv.include?("--seed=33") && argv.include?("--max-samples=1") &&
        argv.include?("--max-steps=160") && argv.include?("--out-itf")
    end
    private_class_method :quint_model_command?
  end
end
