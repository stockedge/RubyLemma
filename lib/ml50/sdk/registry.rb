# frozen_string_literal: true

require "digest"
require "json"
require_relative "version"
require_relative "toolchain"

module ML50
  module SDK
    # The adapter registry is the single place that decides whether a language
    # can be executed.  A blocked language has no command and is never spawned.
    # ML50_ADAPTER_<LANGUAGE> is a test hook: it accepts a JSON argv array so
    # protocol failures can be exercised without a shell.
    class Registry
      Adapter = Struct.new(
        :language, :adapter_id, :label, :profile, :status, :command, :runtime,
        :reason, :limitations, :extensions, :adapter_path, :origin,
        keyword_init: true
      ) do
        def available?
          status == "available"
        end

        def to_h
          {
            "language" => language,
            "adapter_id" => adapter_id,
            "label" => label,
            "profile" => profile,
            "status" => status,
            "command" => command,
            "runtime" => runtime,
            "reason" => reason,
            "limitations" => limitations,
            "extensions" => extensions,
            "adapter_path" => adapter_path,
            "adapter_sha256" => adapter_sha256,
            "origin" => origin
          }
        end

        def adapter_sha256
          return nil unless adapter_path && File.file?(adapter_path)

          Digest::SHA256.file(adapter_path).hexdigest
        end
      end

      LANGUAGES = {
        "ruby" => {
          adapter_id: "ml50-ruby",
          label: "Ruby",
          profile: "ruby-subset/1",
          extensions: [".rb"],
          adapter_path: "adapters/ml50/ruby/adapter.rb",
          toolchain: :ruby,
          limitations: [
            "subset: local variable bindings, integer/string/boolean literals, arithmetic and comparisons",
            "execution is the adapter's LIR interpreter, not the native Ruby runtime",
            "no classes, methods, blocks, exceptions, or I/O"
          ]
        },
        "python" => {
          adapter_id: "ml50-python",
          label: "Python",
          profile: "python-subset/1",
          extensions: [".py"],
          adapter_path: "adapters/ml50/python/adapter.py",
          toolchain: :python,
          limitations: [
            "subset: annotated local assignments, literals, arithmetic and comparisons",
            "execution is the adapter's LIR interpreter, not the native CPython runtime",
            "no functions, imports, classes, or I/O"
          ]
        },
        "typescript" => {
          adapter_id: "ml50-typescript",
          label: "TypeScript",
          profile: "typescript-subset/1",
          extensions: [".ts"],
          adapter_path: "adapters/ml50/typescript/adapter.js",
          toolchain: :node,
          limitations: [
            "subset: typed let/const declarations, literals, arithmetic and comparisons",
            "parsed by a checked-in Node-only subset parser; no tsc typechecker is claimed",
            "execution is the adapter's LIR interpreter, not the native Node runtime",
            "no functions, modules, classes, async, or I/O"
          ]
        },
        "go" => {
          adapter_id: "ml50-go",
          label: "Go",
          profile: "go-int64/1",
          extensions: [".go"],
          adapter_path: "adapters/ml50/go/adapter.go",
          toolchain: :go,
          limitations: ["Go 1.22 int64 declarations, +, - and * in fixture.Eval",
                        "execution interprets lowered instructions"]
        },
        "rust" => {
          adapter_id: "ml50-rust",
          label: "Rust",
          profile: "rust-mir-int64/1",
          extensions: [".rs"],
          adapter_path: "adapters/ml50/rust/adapter.rb",
          toolchain: :rust,
          limitations: [
            "subset: fn eval() -> i64 or bool with typed local bindings, integer/boolean literals, arithmetic and comparisons",
            "types, return signature, constants and operations are checked against MIR emitted by the local rustc",
            "execution runs a native binary compiled and launched by the local rustc, not a source interpreter",
            "MIR text is not a stable public ABI; unsupported constructs fail closed"
          ]
        },
        "kotlin" => {
          adapter_id: "ml50-kotlin",
          label: "Kotlin",
          profile: "kotlin-jvm-subset/1",
          extensions: [".kt"],
          adapter_path: "adapters/ml50/kotlin/adapter.rb",
          toolchain: :kotlin,
          limitations: [
            "subset: fun eval(): Long or Boolean with typed val bindings, literals, arithmetic, comparisons and return",
            "types and digests come from the local kotlinc class-file output; execution runs the compiled JVM jar",
            "a missing kotlinc is reported as blocked, never as an executed or cached success",
            "general Kotlin syntax, classes, calls and effects are outside this profile"
          ]
        }
      }.freeze

      attr_reader :root, :toolchain

      def initialize(root:, overrides: nil, toolchain: nil)
        @root = root
        @toolchain = toolchain || Toolchain.new(root: root)
        @overrides = normalise_overrides(overrides || env_overrides)
      end

      def fetch(language)
        descriptor = LANGUAGES[language.to_s]
        return nil unless descriptor

        command, origin, override_reason = resolve_command(language.to_s, descriptor)
        toolchain_detection = @toolchain.public_send(descriptor[:toolchain])
        blocked_reason = nil
        if descriptor[:adapter_path] && !File.file?(File.join(@root, descriptor[:adapter_path]))
          blocked_reason = "adapter file is missing: #{descriptor[:adapter_path]}"
        end
        if command.nil? && blocked_reason.nil?
          blocked_reason = toolchain_detection.available? ? "adapter command could not be resolved" : toolchain_detection.reason
        end
        status = blocked_reason ? "blocked" : "available"

        Adapter.new(
          language: language.to_s,
          adapter_id: descriptor[:adapter_id],
          label: descriptor[:label],
          profile: descriptor[:profile],
          status: status,
          command: status == "available" ? command : nil,
          runtime: runtime_description(descriptor[:toolchain], toolchain_detection, origin),
          reason: blocked_reason || override_reason,
          limitations: descriptor[:limitations] + (origin == "override" ? ["command supplied by test override; not a production execution claim"] : []),
          extensions: descriptor[:extensions],
          adapter_path: descriptor[:adapter_path] ? File.join(@root, descriptor[:adapter_path]) : nil,
          origin: origin
        )
      end

      def capabilities
        adapters = LANGUAGES.keys.sort.map { |language| fetch(language).to_h }
        {
          "schema_version" => CAPABILITIES_SCHEMA_VERSION,
          "sdk_version" => SDK_VERSION,
          "ir_schema_version" => IR_SCHEMA_VERSION,
          "protocol_version" => PROTOCOL_VERSION,
          "toolchain" => @toolchain.to_h,
          "adapters" => adapters,
          "notes" => [
            "status available is a detection result, not an execution claim",
            "run `ruby tools/ml50_adapter_sdk.rb selftest` for executed evidence",
            "timeout is reported as its own outcome and is never counted as success or failure"
          ]
        }
      end

      private

      def runtime_description(toolchain_name, detection, origin)
        if origin == "override"
          { "name" => "override", "version" => "test-hook" }
        elsif detection.available?
          { "name" => toolchain_name.to_s, "version" => detection.version }
        else
          { "name" => toolchain_name.to_s, "version" => "unavailable" }
        end
      end

      def resolve_command(language, descriptor)
        if @overrides[language]
          return [@overrides[language], "override", "adapter command overridden for protocol testing"]
        end
        return [nil, "detection", nil] unless descriptor[:adapter_path]

        detection = @toolchain.public_send(descriptor[:toolchain])
        return [nil, "detection", nil] unless detection.available?

        adapter_path = File.join(@root, descriptor[:adapter_path])
        command = case language
                  when "ruby"
                    [RbConfig.ruby, "-W0", adapter_path]
                  when "python"
                    [detection.command.first, "-I", adapter_path]
                  when "typescript"
                    [detection.command.first, "--no-warnings", adapter_path]
                  when "go"
                    [detection.command.first, "build", "-o", "ml50-go.exe", adapter_path]
                  when "rust"
                    [RbConfig.ruby, "-W0", adapter_path, "--rustc", detection.command.first]
                  when "kotlin"
                    [RbConfig.ruby, "-W0", adapter_path, "--kotlinc", detection.command.first]
                  else
                    nil
                  end
        [command, "detection", nil]
      end

      def env_overrides
        LANGUAGES.keys.each_with_object({}) do |language, out|
          key = "ML50_ADAPTER_#{language.upcase}"
          value = ENV[key]
          next if value.nil? || value.empty?

          parsed = begin
            JSON.parse(value)
          rescue JSON::ParserError
            [value]
          end
          raise ArgumentError, "#{key} must decode to a non-empty argv array" unless parsed.is_a?(Array) && !parsed.empty? && parsed.all? { |part| part.is_a?(String) }

          out[language] = parsed
        end
      end

      def normalise_overrides(overrides)
        overrides.each_with_object({}) do |(language, command), out|
          argv = command.is_a?(String) ? [command] : command
          raise ArgumentError, "override for #{language} must be an argv array" unless argv.is_a?(Array) && !argv.empty? && argv.all? { |part| part.is_a?(String) }

          out[language.to_s] = argv
        end
      end
    end
  end
end
