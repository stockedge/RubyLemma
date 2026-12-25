# frozen_string_literal: true

require "json"
require "optparse"
require_relative "host"
require_relative "registry"
require_relative "schema"
require_relative "selftest"
require_relative "version"

module ML50
  module SDK
    # Shared host CLI.  Every language uses the same flags and result shape;
    # adapters implement the smaller --request/--response contract.
    class CLI
      def initialize(argv, root:)
        @argv = argv.dup
        @root = root
        @registry = Registry.new(root: root)
      end

      def run
        command = @argv.shift
        case command
        when nil, "help", "--help", "-h"
          puts help_text
          EXIT_OK
        when "version", "--version"
          emit(
            "schema_version" => RESULT_SCHEMA_VERSION,
            "command" => "version",
            "sdk_version" => SDK_VERSION,
            "ir_schema_version" => IR_SCHEMA_VERSION,
            "protocol_version" => PROTOCOL_VERSION
          )
          EXIT_OK
        when "capabilities"
          emit(@registry.capabilities)
          EXIT_OK
        when "run"
          run_command
        when "validate"
          validate_command
        when "selftest"
          selftest_command
        else
          config_error("E_UNKNOWN_COMMAND", "unknown command #{command.inspect}", command)
        end
      rescue OptionParser::ParseError => e
        config_error("E_ARGUMENT", e.message, command)
      rescue StandardError => e
        config_error("E_INTERNAL", "#{e.class}: #{e.message}", command)
      end

      private

      def run_command
        options = { stage: "all", timeout_ms: 10_000, allow_extension_mismatch: false }
        parser = OptionParser.new do |opts|
          opts.banner = "usage: ml50_adapter_sdk.rb run --language LANG --source PATH [options]"
          opts.on("--language LANG", "ruby, python, typescript, go, rust, or kotlin") { |value| options[:language] = value }
          opts.on("--source PATH", "source fixture") { |value| options[:source] = value }
          opts.on("--stage STAGE", "parse, typecheck, diagnostics, lower, emit, execute, all") { |value| options[:stage] = value }
          opts.on("--timeout-ms N", Integer, "adapter wall-clock budget (default 10000)") { |value| options[:timeout_ms] = value }
          opts.on("--allow-extension-mismatch", "skip the extension/language preflight (negative tests)") { options[:allow_extension_mismatch] = true }
          opts.on("--out PATH", "write the result JSON (standalone evidence)") { |value| options[:out] = value }
          opts.on("--help", "show this help") { puts opts; exit EXIT_OK }
        end
        parser.parse!(@argv)
        unless options[:language] && options[:source]
          return config_error("E_ARGUMENT", "--language and --source are required", "run")
        end

        host = Host.new(root: @root, registry: @registry)
        result = host.run(
          language: options[:language],
          source_path: options[:source],
          stage: options[:stage],
          timeout_ms: options[:timeout_ms],
          allow_extension_mismatch: options[:allow_extension_mismatch]
        )
        write_json(options[:out], result) if options[:out]
        emit(result)
        result.fetch("exit_code")
      end

      def validate_command
        options = {}
        parser = OptionParser.new do |opts|
          opts.banner = "usage: ml50_adapter_sdk.rb validate --response PATH [--request PATH]"
          opts.on("--response PATH", "response envelope to validate") { |value| options[:response] = value }
          opts.on("--request PATH", "request envelope for cross-checks") { |value| options[:request] = value }
        end
        parser.parse!(@argv)
        return config_error("E_ARGUMENT", "--response is required", "validate") unless options[:response]

        response = JSON.parse(File.binread(options[:response]))
        request = options[:request] ? JSON.parse(File.binread(options[:request])) : nil
        result = Schema.validate_response(response, request: request)
        codes = result.codes
        exit_code = if codes.intersect?(VERSION_ERRORS)
                      EXIT_UNSUPPORTED_VERSION
                    else
                      result.valid? ? EXIT_OK : EXIT_REJECTED
                    end
        emit(
          "schema_version" => RESULT_SCHEMA_VERSION,
          "command" => "validate",
          "valid" => result.valid?,
          "exit_code" => exit_code,
          "errors" => result.errors,
          "warnings" => result.warnings
        )
        exit_code
      rescue JSON::ParserError => e
        config_error("E_PARTIAL_OUTPUT", "response is not complete JSON: #{e.message[0, 200]}", "validate")
      end

      def selftest_command
        options = { timeout_ms: 10_000 }
        parser = OptionParser.new do |opts|
          opts.banner = "usage: ml50_adapter_sdk.rb selftest [--out-dir PATH] [--timeout-ms N]"
          opts.on("--out-dir PATH", "evidence directory") { |value| options[:out_dir] = value }
          opts.on("--timeout-ms N", Integer, "per-case timeout (default 10000)") { |value| options[:timeout_ms] = value }
        end
        parser.parse!(@argv)
        selftest = SelfTest.new(root: @root, out_dir: options[:out_dir], timeout_ms: options[:timeout_ms])
        report = selftest.run
        manifest = report.fetch("manifest")
        emit(
          "schema_version" => RESULT_SCHEMA_VERSION,
          "command" => "selftest",
          "evidence_path" => report.fetch("evidence_path"),
          "summary" => manifest.fetch("summary"),
          "criteria" => manifest.fetch("criteria"),
          "exit_code" => manifest.fetch("summary").fetch("all_matched") ? EXIT_OK : 1
        )
        manifest.fetch("summary").fetch("all_matched") ? EXIT_OK : 1
      end

      def config_error(code, message, command)
        emit(
          "schema_version" => RESULT_SCHEMA_VERSION,
          "command" => command || "unknown",
          "outcome" => "config_error",
          "success" => false,
          "failure" => true,
          "timed_out" => false,
          "exit_code" => EXIT_REJECTED,
          "diagnostics" => [{ "code" => code, "severity" => "error", "message" => message }]
        )
        EXIT_REJECTED
      end

      def write_json(path, value)
        File.binwrite(path, JSON.pretty_generate(value) + "\n")
      end

      def emit(value)
        $stdout.write(JSON.pretty_generate(value) + "\n")
      end

      def help_text
        <<~TEXT
          ML50 Language Adapter SDK (issue #89)

          Commands:
            capabilities   Detect runtimes and show adapter availability/blockers
            run            Run one adapter: --language LANG --source PATH [--stage S] [--timeout-ms N] [--out PATH]
            validate       Validate a response envelope: --response PATH [--request PATH]
            selftest       Execute positives/negatives and write evidence: [--out-dir PATH]
            version        Print schema and SDK versions

          Exit codes: 0 ok, 2 rejected/config, 3 unsupported version, 4 unsupported,
          5 blocked, 65 protocol/partial output, 70 crash, 124 timeout.
          A timeout is reported as outcome "timeout" and is neither success nor failure.
        TEXT
      end
    end
  end
end
