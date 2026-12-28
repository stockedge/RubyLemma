# frozen_string_literal: true

require "json"
require "digest"
require "time"
require "fileutils"

require_relative "../stable_digest"

module RailsFormal
  # ML50 common IR support: stable digests, statuses, bounded execution, and
  # ITF (Informal Trace Format) documents. The IRs in this directory are
  # deliberately bounded subsets; every unsupported construct is reported as
  # `unsupported`, never silently approximated.
  module Ml50Ir
    SCHEMA_VERSION = 1
    STATUSES = %w[passed failed unsupported blocked_external unknown empty_domain timeout].freeze

    class Unsupported < StandardError
      attr_reader :construct, :reason

      def initialize(construct, reason)
        @construct = construct
        @reason = reason
        super("#{construct}: #{reason}")
      end

      def to_h
        { "status" => "unsupported", "construct" => construct, "reason" => reason }
      end
    end

    class BoundExceeded < StandardError; end

    module Common
      module_function

      def sha256(value)
        StableDigest.sha256(value)
      end

      def file_sha256(path)
        StableDigest.file_sha256(path, normalize_newlines: true)
      end

      def canonical_json(value)
        StableDigest.canonical_json(value)
      end

      def status_report(status, details = {})
        unless STATUSES.include?(status)
          raise ArgumentError, "unknown ML50 status #{status.inspect}"
        end
        { "status" => status }.merge(stringify_keys(details))
      end

      def stringify_keys(value)
        case value
        when Hash
          value.each_with_object({}) { |(key, child), out| out[key.to_s] = stringify_keys(child) }
        when Array
          value.map { |child| stringify_keys(child) }
        else
          value
        end
      end

      def deep_copy(value)
        Marshal.load(Marshal.dump(value))
      end

      def read_json(path)
        JSON.parse(File.read(path, encoding: "utf-8"))
      end

      def write_json(path, value)
        FileUtils.mkdir_p(File.dirname(path))
        File.write(path, JSON.pretty_generate(stringify_keys(value)) + "\n", encoding: "utf-8")
      end

      # Minimal ITF v1 document. Quint and Veil both consume ITF traces; this
      # writer only claims the structural format, not that a given trace was
      # produced by Quint.
      def itf_document(source:, vars:, states:, metadata: {})
        {
          "#meta" => {
            "format" => "ITF",
            "format-description" => "https://apalache-mc.org/docs/adapter/format_json/",
            "source" => source
          }.merge(stringify_keys(metadata)),
          "vars" => vars,
          "states" => states.each_with_index.map do |state, index|
            {
              "#meta" => { "index" => index }
            }.merge(stringify_keys(state))
          end
        }
      end

      def validate_itf!(document)
        raise ArgumentError, "ITF document must be an object" unless document.is_a?(Hash)
        meta = document["#meta"]
        raise ArgumentError, "ITF #meta is missing" unless meta.is_a?(Hash)
        raise ArgumentError, "ITF format must be ITF" unless meta["format"] == "ITF"

        vars = document["vars"]
        raise ArgumentError, "ITF vars must be an array" unless vars.is_a?(Array)
        raise ArgumentError, "ITF vars must be strings" unless vars.all? { |name| name.is_a?(String) }

        states = document["states"]
        raise ArgumentError, "ITF states must be an array" unless states.is_a?(Array)
        states.each_with_index do |state, index|
          raise ArgumentError, "ITF state #{index} must be an object" unless state.is_a?(Hash)
          raise ArgumentError, "ITF state #{index} must carry #meta" unless state["#meta"].is_a?(Hash)
        end
        document
      end

      # Turning a state sequence into trace events. A producer may either bind
      # `lastAction` per state (Quint style action labels) or record the growing
      # `trace` list. Both are supported and checked for consistency.
      def itf_actions(document)
        validate_itf!(document)
        states = document.fetch("states")
        previous_trace = []
        states.each_with_index do |state, index|
          trace = state["trace"]
          next unless trace.is_a?(Array)

          if trace.length < previous_trace.length || trace.first(previous_trace.length) != previous_trace
            raise ArgumentError, "ITF trace is not monotone at state #{index}"
          end
          previous_trace = trace
        end
        # A producer that supplies explicit transition labels is authoritative:
        # a growing trace variable is then a consistency check, not a second
        # source of actions. Only trace-only producers derive actions by diff.
        labeled = states.any? { |state| state["lastAction"] }
        if labeled
          states.filter_map { |state| state["lastAction"] }
        else
          actions = []
          previous = []
          states.each do |state|
            trace = state["trace"]
            next unless trace.is_a?(Array)

            actions.concat(trace.drop(previous.length))
            previous = trace
          end
          actions
        end
      end

      def within_timeout(seconds)
        raise ArgumentError, "timeout must be positive" unless seconds.is_a?(Numeric) && seconds.positive?

        require "timeout"
        Timeout.timeout(seconds.to_f) { yield }
      rescue Timeout::Error
        status_report("timeout", "reason" => "operation exceeded #{seconds}s")
      end

      def tcp_open?(host, port, timeout: 1)
        require "socket"
        socket = Socket.tcp(host, port, connect_timeout: timeout)
        socket.close
        true
      rescue StandardError
        false
      end
    end
  end
end
