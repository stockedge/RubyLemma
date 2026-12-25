# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "rbconfig"
require_relative "canonical_json"
require_relative "evidence"
require_relative "host"
require_relative "registry"
require_relative "schema"

module ML50
  module SDK
    # Self-verification is execution evidence, not a claim derived from file
    # presence.  Positive cases run the real adapters; protocol negatives run a
    # fixture adapter that misbehaves in one controlled way; schema negatives
    # validate checked-in invalid fixtures.
    class SelfTest
      POSITIVE = %w[ruby python typescript go].freeze
      FAKE_MODES = {
        "timeout" => { outcome: "timeout", timed_out: true },
        "crash" => { outcome: "crash" },
        "partial" => { outcome: "protocol_error", codes: ["E_PARTIAL_OUTPUT"] },
        "wrong_language" => { outcome: "invalid_response", codes: ["E_ADAPTER_MISROUTING"] },
        "unknown_version" => { outcome: "unsupported_version", codes: ["E_UNSUPPORTED_SCHEMA_VERSION"] },
        "unknown_node" => { outcome: "invalid_response", codes: ["E_UNKNOWN_NODE"] },
        "missing_span" => { outcome: "invalid_response", codes: ["E_MISSING_SPAN"] },
        "missing_type" => { outcome: "invalid_response", codes: ["E_MISSING_TYPE"] },
        "missing_symbol" => { outcome: "invalid_response", codes: ["E_MISSING_SYMBOL"] },
        "missing_hash" => { outcome: "invalid_response", codes: ["E_MISSING_HASH"] }
      }.freeze
      INVALID_FIXTURES = {
        "unknown_node.json" => "E_UNKNOWN_NODE",
        "unknown_version.json" => "E_UNSUPPORTED_SCHEMA_VERSION",
        "missing_span.json" => "E_MISSING_SPAN",
        "missing_type.json" => "E_MISSING_TYPE",
        "missing_symbol.json" => "E_MISSING_SYMBOL",
        "missing_hash.json" => "E_MISSING_HASH"
      }.freeze

      def initialize(root:, out_dir: nil, timeout_ms: 10_000, seed: nil)
        @root = root
        @out_dir = out_dir || File.join(root, ".ml50-evidence")
        @timeout_ms = timeout_ms
        @seed = seed || Integer(ENV.fetch("SEED", "20261213"))
        @toolchain = Toolchain.new(root: root)
        @registry = Registry.new(root: root, toolchain: @toolchain)
        @manifest = Evidence::Manifest.new(root: root, toolchain: @toolchain, seed: @seed)
      end

      attr_reader :manifest

      def run
        FileUtils.mkdir_p(@out_dir)
        run_positive_cases
        run_language_negatives
        run_fake_protocol_cases
        run_schema_fixture_cases
        evidence_path = @manifest.write(@out_dir)
        { "evidence_path" => evidence_path, "manifest" => @manifest.to_h }
      end

      private

      def run_positive_cases
        POSITIVE.each do |language|
          adapter = @registry.fetch(language)
          source = File.join(@root, "test/fixtures/ml50/positive", fixture_name(language, "arith"))
          if adapter.available?
            record_run(
              id: "positive_#{language}",
              kind: "positive",
              criterion_ids: %w[ML50-04-SCHEMA ML50-04-CLI ML50-04-SANDBOX],
              language: language,
              source: source,
              expected: { outcome: "ok" },
              timeout_ms: @timeout_ms,
              registry: @registry
            )
          else
            result = Host.new(root: @root, registry: @registry)
                             .run(language: language, source_path: source, timeout_ms: @timeout_ms)
            record_blocked(id: "positive_#{language}", language: language, source: source, result: result,
                           criterion_ids: %w[ML50-04-CLI], expected_reason: adapter.reason)
          end
        end

        if @registry.fetch("go").available?
          record_run(id: "negative_go_unsupported", kind: "negative", language: "go",
                     source: File.join(@root, "test/fixtures/ml50/negative/hello.go"),
                     expected: { outcome: "unsupported", codes: ["E_UNSUPPORTED_SYNTAX"] },
                     criterion_ids: %w[ML50-04-NEGATIVE], registry: @registry)
        end
      end

      def run_language_negatives
        record_run(
          id: "negative_ruby_type_error",
          kind: "negative",
          criterion_ids: %w[ML50-04-FAILCLOSED],
          language: "ruby",
          source: File.join(@root, "test/fixtures/ml50/negative/type_error.rb"),
          expected: { outcome: "rejected", codes: ["E_TYPE_MISMATCH"] },
          registry: @registry
        )
        record_run(
          id: "negative_ruby_unsupported",
          kind: "negative",
          criterion_ids: %w[ML50-04-FAILCLOSED],
          language: "ruby",
          source: File.join(@root, "test/fixtures/ml50/negative/unsupported.rb"),
          expected: { outcome: "unsupported", codes: ["E_UNSUPPORTED_SYNTAX"] },
          registry: @registry
        )
        record_run(
          id: "negative_python_type_error",
          kind: "negative",
          criterion_ids: %w[ML50-04-FAILCLOSED],
          language: "python",
          source: File.join(@root, "test/fixtures/ml50/negative/type_error.py"),
          expected: { outcome: "rejected", codes: ["E_TYPE_MISMATCH"] },
          registry: @registry
        )
        record_run(
          id: "negative_typescript_type_error",
          kind: "negative",
          criterion_ids: %w[ML50-04-FAILCLOSED],
          language: "typescript",
          source: File.join(@root, "test/fixtures/ml50/negative/type_error.ts"),
          expected: { outcome: "rejected", codes: ["E_TYPE_MISMATCH"] },
          registry: @registry
        )
        record_run(
          id: "negative_source_language_mismatch",
          kind: "preflight",
          criterion_ids: %w[ML50-04-NEGATIVE],
          language: "ruby",
          source: File.join(@root, "test/fixtures/ml50/positive/arith.py"),
          expected: { outcome: "config_error", codes: ["E_SOURCE_LANGUAGE_MISMATCH"] },
          registry: @registry
        )
      end

      def run_fake_protocol_cases
        fake = File.join(@root, "test/fixtures/ml50/fake_adapter.rb")
        FAKE_MODES.each do |mode, expectation|
          overrides = { "ruby" => [RbConfig.ruby, "-W0", fake, mode] }
          registry = Registry.new(root: @root, toolchain: @toolchain, overrides: overrides)
          record_run(
            id: "negative_#{mode}",
            kind: "negative",
            criterion_ids: %w[ML50-04-SANDBOX ML50-04-NEGATIVE],
            language: "ruby",
            source: File.join(@root, "test/fixtures/ml50/positive/arith.rb"),
            expected: expectation,
            timeout_ms: mode == "timeout" ? 1500 : @timeout_ms,
            registry: registry
          )
        end
      end

      def run_schema_fixture_cases
        INVALID_FIXTURES.each do |name, code|
          path = File.join(@root, "test/fixtures/ml50/invalid", name)
          bytes = File.binread(path)
          response = JSON.parse(bytes)
          result = Schema.validate_response(response)
          codes = result.codes
          matched = codes.include?(code)
          @manifest.add_case(
            "id" => "fixture_#{File.basename(name, '.json')}",
            "kind" => "schema",
            "criterion_ids" => %w[ML50-04-FAILCLOSED ML50-04-NEGATIVE],
            "language" => nil,
            "source" => relative(path),
            "fixture_sha256" => CanonicalJSON.sha256(bytes),
            "expected" => { "code" => code },
            "outcome" => result.valid? ? "ok" : "invalid_response",
            "validation_codes" => codes,
            "matched" => matched,
            "exit_code" => codes.intersect?(VERSION_ERRORS) ? EXIT_UNSUPPORTED_VERSION : EXIT_REJECTED,
            "adapter_status" => nil,
            "executed" => true
          )
        end
      end

      def record_run(id:, kind:, criterion_ids:, language:, source:, expected:, registry:, timeout_ms: @timeout_ms)
        artifact_dir = File.join(@out_dir, "cases", id)
        result = Host.new(root: @root, registry: registry).run(
          language: language,
          source_path: source,
          timeout_ms: timeout_ms,
          artifact_dir: artifact_dir
        )
        codes = result["diagnostics"].map { |diagnostic| diagnostic["code"] }.uniq
        matched = result["outcome"] == expected.fetch(:outcome) &&
                  Array(expected[:codes]).all? { |code| codes.include?(code) } &&
                  (expected[:timed_out].nil? || result["timed_out"] == expected[:timed_out]) &&
                  result["success"] == (expected.fetch(:outcome) == "ok")
        entry = {
          "id" => id,
          "kind" => kind,
          "criterion_ids" => criterion_ids,
          "language" => language,
          "source" => relative(source),
          "source_sha256" => result.dig("source", "content_sha256") || file_sha(source),
          "expected" => stringify(expected),
          "outcome" => result["outcome"],
          "matched" => matched,
          "exit_code" => result["exit_code"],
          "success" => result["success"],
          "failure" => result["failure"],
          "timed_out" => result["timed_out"],
          "adapter_status" => result.dig("adapter", "status") || registry.fetch(language)&.status,
          "adapter" => result["adapter"],
          "command" => result["argv"],
          "request_sha256" => result.dig("request", "sha256"),
          "response_sha256" => result["response_sha256"],
          "stdout_sha256" => result.dig("process", "stdout_sha256"),
          "stderr_sha256" => result.dig("process", "stderr_sha256"),
          "duration_ms" => result["duration_ms"],
          "diagnostics" => codes,
          "artifacts" => relative_artifacts(artifact_dir),
          "spawned" => result.key?("process"),
          "executed" => !%w[blocked config_error].include?(result["outcome"]) && result.key?("process")
        }
        @manifest.add_case(entry)
        entry
      end

      def record_blocked(id:, language:, source:, result:, criterion_ids:, expected_reason:)
        matched = result["outcome"] == "blocked"
        @manifest.add_case(
          "id" => id,
          "kind" => "blocked",
          "criterion_ids" => criterion_ids,
          "language" => language,
          "source" => relative(source),
          "source_sha256" => file_sha(source),
          "expected" => { "outcome" => "blocked", "reason" => expected_reason },
          "outcome" => result["outcome"],
          "matched" => matched,
          "exit_code" => result["exit_code"],
          "success" => false,
          "failure" => false,
          "timed_out" => false,
          "adapter_status" => "blocked",
          "adapter" => result["adapter"],
          "command" => nil,
          "request_sha256" => nil,
          "response_sha256" => nil,
          "stdout_sha256" => nil,
          "stderr_sha256" => nil,
          "duration_ms" => result["duration_ms"],
          "diagnostics" => result["diagnostics"].map { |diagnostic| diagnostic["code"] }.uniq,
          "artifacts" => nil,
          "executed" => false
        )
      end

      def fixture_name(language, stem)
        { "ruby" => "#{stem}.rb", "python" => "#{stem}.py", "typescript" => "#{stem}.ts", "go" => "#{stem}.go" }.fetch(language)
      end

      def file_sha(path)
        File.file?(path) ? Digest::SHA256.file(path).hexdigest : nil
      end

      def relative(path)
        path.delete_prefix(@root + File::SEPARATOR).tr("\\", "/")
      end

      def relative_artifacts(dir)
        return nil unless File.directory?(dir)

        relative(dir)
      end

      def stringify(hash)
        hash.each_with_object({}) { |(key, value), out| out[key.to_s] = value }
      end
    end
  end
end
