# frozen_string_literal: true

require "fileutils"
require "json"
require "tmpdir"
require_relative "canonical_json"
require_relative "diagnostics"
require_relative "process_runner"
require_relative "registry"
require_relative "schema"
require_relative "version"

module ML50
  module SDK
    # Host side of the adapter contract.  It builds a versioned request, runs
    # one adapter as a scrubbed child process, validates the response, and maps
    # the outcome to a three-way classification in which timeout is neither a
    # success nor a failure.
    class Host
      MAX_SOURCE_BYTES = 1_048_576
      DEFAULT_MAX_STEPS = 10_000
      RESULT_OUTCOMES = %w[ok rejected unsupported blocked timeout crash protocol_error invalid_response unsupported_version config_error].freeze

      def initialize(root:, registry: nil)
        @root = root
        @registry = registry || Registry.new(root: root)
      end

      attr_reader :registry

      def run(language:, source_path:, stage: "all", timeout_ms: 10_000, allow_extension_mismatch: false,
              sandbox_root: nil, artifact_dir: nil)
        started = monotonic
        language = language.to_s
        stage = stage.to_s
        base = {
          "schema_version" => RESULT_SCHEMA_VERSION,
          "command" => "run",
          "issue" => 89,
          "sdk_version" => SDK_VERSION,
          "ir_schema_version" => IR_SCHEMA_VERSION,
          "protocol_version" => PROTOCOL_VERSION,
          "toolchain" => @registry.toolchain.to_h,
          "language" => language,
          "stage" => stage,
          "source_path" => source_path,
          "timeout_ms" => timeout_ms
        }
        adapter = @registry.fetch(language)
        unless adapter
          return finish(base, outcome: "config_error", exit_code: EXIT_REJECTED,
                        host_diagnostics: [host_error("E_UNKNOWN_LANGUAGE", "unknown language #{language.inspect}")],
                        started: started)
        end
        base["adapter"] = {
          "id" => adapter.adapter_id,
          "label" => adapter.label,
          "profile" => adapter.profile,
          "status" => adapter.status,
          "runtime" => adapter.runtime,
          "origin" => adapter.origin
        }

        unless adapter.available?
          return finish(base, outcome: "blocked", exit_code: EXIT_BLOCKED,
                        host_diagnostics: [host_unsupported("E_ADAPTER_BLOCKED", adapter.reason || "adapter blocked")],
                        started: started)
        end
        unless STAGES.include?(stage)
          return finish(base, outcome: "config_error", exit_code: EXIT_REJECTED,
                        host_diagnostics: [host_error("E_STAGE", "stage must be one of #{STAGES.join(', ')}")],
                        started: started)
        end
        unless timeout_ms.is_a?(Integer) && timeout_ms.positive?
          return finish(base, outcome: "config_error", exit_code: EXIT_REJECTED,
                        host_diagnostics: [host_error("E_TIMEOUT", "timeout_ms must be a positive integer")],
                        started: started)
        end

        source = preflight_source(source_path, adapter, allow_extension_mismatch)
        if source.is_a?(Hash) && source["error"]
          return finish(base, outcome: "config_error", exit_code: EXIT_REJECTED,
                        host_diagnostics: [source["error"]], started: started)
        end
        base["source"] = {
          "name" => source["name"],
          "content_sha256" => source["content_sha256"],
          "byte_size" => source["byte_size"]
        }

        request_id = deterministic_request_id(language, stage, source["content_sha256"])
        request = {
          "schema_version" => REQUEST_SCHEMA_VERSION,
          "protocol_version" => PROTOCOL_VERSION,
          "request_id" => request_id,
          "language" => language,
          "adapter_id" => adapter.adapter_id,
          "source" => source,
          "options" => {
            "stage" => stage,
            "max_steps" => DEFAULT_MAX_STEPS
          }
        }
        request_errors = Schema.validate_request(request)
        unless request_errors.valid?
          return finish(base, outcome: "config_error", exit_code: EXIT_PROTOCOL_ERROR,
                        host_diagnostics: request_errors.errors, started: started)
        end

        sandbox_root ||= Dir.tmpdir
        FileUtils.mkdir_p(sandbox_root)
        sandbox = Dir.mktmpdir("ml50-#{language}-", sandbox_root)
        request_path = File.join(sandbox, "request.json")
        response_path = File.join(sandbox, "response.json")
        CanonicalJSON.dump(request).then { |json| File.binwrite(request_path, json) }
        request_bytes = File.binread(request_path)
        base["request"] = {
          "request_id" => request_id,
          "sha256" => CanonicalJSON.sha256(request_bytes),
          "byte_size" => request_bytes.bytesize
        }
        save_artifact(artifact_dir, "request.json", request_bytes)

        args = ["--protocol-version", PROTOCOL_VERSION.to_s, "--request", request_path, "--response", response_path]
        argv = adapter.command + args
        runner = ProcessRunner.new(stdout_path: File.join(sandbox, "stdout.txt"),
                                   stderr_path: File.join(sandbox, "stderr.txt"))
        if language == "go" && adapter.origin != "override"
          # Build only the trusted adapter. Running the binary directly preserves
          # SDK exit codes that go run would collapse into a generic failure.
          argv = adapter.command
          process = runner.run(argv, timeout_ms: timeout_ms, cwd: sandbox,
                               extra_env: { "GOTOOLCHAIN" => "local", "GOPROXY" => "off", "GOENV" => "off", "GOWORK" => "off" })
          base["build"] = { "argv" => argv, "duration_ms" => process.duration_ms,
                            "exit_code" => process.exit_code, "timed_out" => process.timed_out? }
          if process.exit_code == 0 && !process.timed_out?
            remaining = timeout_ms - process.duration_ms.ceil
            if remaining.positive?
              argv = [File.join(sandbox, "ml50-go.exe")] + args
              process = runner.run(argv, timeout_ms: remaining, cwd: sandbox)
            else
              process.timed_out = true
            end
          end
        else
          process = runner.run(argv, timeout_ms: timeout_ms, cwd: sandbox)
        end
        stdout_bytes = File.binread(File.join(sandbox, "stdout.txt"))
        stderr_bytes = File.binread(File.join(sandbox, "stderr.txt"))
        response_bytes = File.file?(response_path) ? File.binread(response_path) : nil
        save_artifact(artifact_dir, "stdout.txt", stdout_bytes)
        save_artifact(artifact_dir, "stderr.txt", stderr_bytes)
        save_artifact(artifact_dir, "response.json", response_bytes) if response_bytes

        base["argv"] = argv
        base["process"] = {
          "exit_code" => process.exit_code,
          "signal" => process.signal,
          "duration_ms" => process.duration_ms,
          "timed_out" => process.timed_out?,
          "stdout_sha256" => CanonicalJSON.sha256(stdout_bytes),
          "stderr_sha256" => CanonicalJSON.sha256(stderr_bytes),
          "stdout_truncated" => process.stdout_truncated,
          "stderr_truncated" => process.stderr_truncated
        }
        base["response_sha256"] = response_bytes ? CanonicalJSON.sha256(response_bytes) : nil

        result =
          if process.timed_out?
            outcome("timeout", EXIT_TIMEOUT, timed_out: true,
                    host_diagnostics: [host_error("E_TIMEOUT",
                                                  "adapter exceeded #{timeout_ms}ms; timeout is neither success nor failure")])
          elsif !process.spawned?
            outcome("config_error", EXIT_REJECTED,
                    host_diagnostics: [host_error("E_ADAPTER_SPAWN", process.spawn_error.to_s)])
          elsif response_bytes.nil? || response_bytes.empty?
            if process.exit_code && process.exit_code != 0
              outcome("crash", EXIT_CRASH,
                      host_diagnostics: [host_error("E_ADAPTER_CRASH",
                                                    "adapter exited #{process.exit_code} without a response: #{tail(process.stderr)}")])
            else
              outcome("protocol_error", EXIT_PROTOCOL_ERROR,
                      host_diagnostics: [host_error("E_MISSING_OUTPUT", "adapter exited without a response file")])
            end
          else
            evaluate_response(response_bytes, request, adapter, process)
          end

        result["stdout"] = process.stdout
        result["stderr"] = process.stderr
        finish(base, started: started, **result.transform_keys(&:to_sym))
      ensure
        begin
          FileUtils.remove_entry(sandbox) if sandbox && File.directory?(sandbox)
        rescue SystemCallError
          # A Windows child can briefly hold a log file after being killed.  The
          # result has already been read; do not turn cleanup into a failure.
          nil
        end
      end

      private

      def evaluate_response(response_bytes, request, adapter, process)
        response = begin
          JSON.parse(response_bytes)
        rescue JSON::ParserError => e
          return outcome("protocol_error", EXIT_PROTOCOL_ERROR,
                         host_diagnostics: [host_error("E_PARTIAL_OUTPUT",
                                                       "response is not complete JSON (#{response_bytes.bytesize} bytes): #{e.message[0, 200]}")])
        end
        validation = Schema.validate_response(response, request: request)
        if !validation.valid?
          codes = validation.codes
          if codes.intersect?(VERSION_ERRORS)
            return outcome("unsupported_version", EXIT_UNSUPPORTED_VERSION,
                           response: response, host_diagnostics: validation.errors)
          end
          return outcome("invalid_response", EXIT_REJECTED,
                         response: response, host_diagnostics: validation.errors)
        end

        expected_exit = { "ok" => 0, "rejected" => EXIT_REJECTED, "unsupported" => EXIT_UNSUPPORTED, "blocked" => EXIT_BLOCKED }
        protocol_codes = response["diagnostics"].map { |diagnostic| diagnostic["code"] }
        if protocol_codes.intersect?(VERSION_ERRORS)
          return outcome("unsupported_version", EXIT_UNSUPPORTED_VERSION,
                         response: response,
                         host_diagnostics: [host_error("E_UNSUPPORTED_VERSION",
                                                       "adapter rejected the request schema/protocol version")])
        end
        unless process.exit_code == expected_exit.fetch(response["status"])
          return outcome("invalid_response", EXIT_REJECTED, response: response,
                         host_diagnostics: [host_error("E_EXIT_STATUS_MISMATCH",
                                                       "status #{response['status'].inspect} requires exit #{expected_exit.fetch(response['status'])}, got #{process.exit_code.inspect}")])
        end

        case response["status"]
        when "ok"
          outcome("ok", EXIT_OK, response: response)
        when "rejected"
          outcome("rejected", EXIT_REJECTED, response: response)
        when "unsupported"
          outcome("unsupported", EXIT_UNSUPPORTED, response: response)
        when "blocked"
          outcome("blocked", EXIT_BLOCKED, response: response)
        else
          outcome("invalid_response", EXIT_REJECTED, response: response,
                 host_diagnostics: [host_error("E_ADAPTER_STATUS", "unknown adapter status #{response['status'].inspect}")])
        end
      end

      def preflight_source(path, adapter, allow_extension_mismatch)
        unless path.is_a?(String) && File.file?(path)
          return { "error" => host_error("E_SOURCE_MISSING", "source file not found: #{path.inspect}") }
        end
        bytes = File.binread(path)
        if bytes.bytesize > MAX_SOURCE_BYTES
          return { "error" => host_error("E_SOURCE_TOO_LARGE", "source exceeds #{MAX_SOURCE_BYTES} bytes") }
        end
        text = bytes.dup.force_encoding(Encoding::UTF_8)
        unless text.valid_encoding?
          return { "error" => host_error("E_SOURCE_ENCODING", "source is not valid UTF-8") }
        end
        extension = File.extname(path).downcase
        unless allow_extension_mismatch || adapter.extensions.include?(extension)
          return { "error" => host_error("E_SOURCE_LANGUAGE_MISMATCH",
                                         "source extension #{extension.inspect} does not belong to #{adapter.language.inspect} (#{adapter.extensions.join(', ')})") }
        end
        {
          "name" => File.basename(path),
          "text" => text,
          "content_sha256" => CanonicalJSON.sha256(bytes),
          "byte_size" => bytes.bytesize
        }
      end

      def deterministic_request_id(language, stage, source_sha)
        "req-#{CanonicalJSON.sha256("#{language}\0#{stage}\0#{source_sha}")[0, 20]}"
      end

      def outcome(name, exit_code, timed_out: false, response: nil, host_diagnostics: [])
        {
          "outcome" => name,
          "exit_code" => exit_code,
          "timed_out" => timed_out,
          "response" => response,
          "host_diagnostics" => host_diagnostics
        }
      end

      def finish(base, outcome:, exit_code:, started:, timed_out: false, response: nil, host_diagnostics: [], stdout: nil, stderr: nil)
        adapter_diagnostics = response.is_a?(Hash) ? Array(response["diagnostics"]) : []
        result = base.merge(
          "outcome" => outcome,
          "exit_code" => exit_code,
          "success" => outcome == "ok",
          "failure" => %w[crash protocol_error invalid_response unsupported_version config_error].include?(outcome),
          "timed_out" => timed_out,
          "duration_ms" => ((monotonic - started) * 1000).round,
          "host_diagnostics" => host_diagnostics,
          "diagnostics" => host_diagnostics + adapter_diagnostics
        )
        result["response"] = response if response
        result["stdout"] = stdout unless stdout.nil?
        result["stderr"] = stderr unless stderr.nil?
        result
      end

      def host_error(code, message)
        Diagnostics.error(code, message)
      end

      def host_unsupported(code, message)
        Diagnostics.unsupported(code, message)
      end

      def save_artifact(dir, name, bytes)
        return if dir.nil? || bytes.nil?

        FileUtils.mkdir_p(dir)
        File.binwrite(File.join(dir, name), bytes)
      end

      def tail(text, limit = 400)
        text.to_s.gsub(/\s+/, " ").strip[0, limit]
      end

      def monotonic
        Process.clock_gettime(Process::CLOCK_MONOTONIC)
      end
    end
  end
end
