# frozen_string_literal: true

require "rbconfig"
require "tmpdir"
require_relative "process_runner"

module ML50
  module SDK
    # Detects the interpreters this checkout can actually run.  Detection is a
    # preflight only: a detected toolchain is not an execution claim.  The
    # selftest records which adapters really ran.
    class Toolchain
      Detection = Struct.new(:status, :command, :version, :path, :reason, :origin, keyword_init: true) do
        def available?
          status == "available"
        end

        def to_h
          {
            "status" => status,
            "command" => command,
            "version" => version,
            "path" => path,
            "reason" => reason,
            "origin" => origin
          }
        end
      end

      def initialize(root:)
        @root = root
        @cache = {}
      end

      def ruby
        @cache[:ruby] ||= begin
          command = [RbConfig.ruby]
          probe("ruby", command, version_argument: ["--version"], minimum: "3.2")
        end
      end

      def python
        @cache[:python] ||= begin
          candidates = []
          candidates << [ENV["ML50_PYTHON"], "env:ML50_PYTHON"] if ENV["ML50_PYTHON"] && !ENV["ML50_PYTHON"].empty?
          local = ENV["LOCALAPPDATA"]
          if local
            %w[Python313 Python312 Python311 Python310].each do |dir|
              exe = File.join(local, "Programs", "Python", dir, "python.exe")
              candidates << [exe, "path:#{exe}"] if File.exist?(exe)
            end
          end
          %w[C:\\Python313\\python.exe C:\\Python312\\python.exe C:\\Python311\\python.exe].each do |exe|
            candidates << [exe, "path:#{exe}"] if File.exist?(exe)
          end
          candidates << ["python3.13", "PATH:python3.13"]
          candidates << ["python3.12", "PATH:python3.12"]
          candidates << ["python3", "PATH:python3"]
          candidates << ["python", "PATH:python"]
          probe_first("python", candidates, version_argument: ["--version"], minimum: "3.9")
        end
      end

      def node
        @cache[:node] ||= begin
          candidates = []
          candidates << [ENV["ML50_NODE"], "env:ML50_NODE"] if ENV["ML50_NODE"] && !ENV["ML50_NODE"].empty?
          candidates << ["node", "PATH:node"]
          candidates << ["C:\\Program Files\\nodejs\\node.exe", "path:C:\\Program Files\\nodejs\\node.exe"]
          probe_first("node", candidates, version_argument: ["--version"], minimum: "18")
        end
      end

      def go
        @cache[:go] ||= begin
          candidates = []
          candidates << [ENV["ML50_GO"], "env:ML50_GO"] if ENV["ML50_GO"] && !ENV["ML50_GO"].empty?
          candidates << ["go", "PATH:go"]
          candidates << ["C:\\Program Files\\Go\\bin\\go.exe", "path:C:\\Program Files\\Go\\bin\\go.exe"]
          probe_first("go", candidates, version_argument: ["version"], minimum: "1.22")
        end
      end

      def rust
        @cache[:rust] ||= begin
          candidates = []
          configured = ENV["ML50_RUSTC"]
          if configured && !configured.empty?
            # An explicit configuration is authoritative: a broken override
            # must report blocked instead of silently falling back to PATH.
            candidates << [configured, "env:ML50_RUSTC"]
          else
            candidates << ["rustc", "PATH:rustc"]
            home = ENV["USERPROFILE"] || ENV["HOME"]
            if home
              exe = File.join(home, ".cargo", "bin", Gem.win_platform? ? "rustc.exe" : "rustc")
              candidates << [exe, "path:#{exe}"] if File.exist?(exe)
            end
          end
          probe_first("rust", candidates, version_argument: ["-V"], minimum: "1.60")
        end
      end

      def kotlin
        @cache[:kotlin] ||= begin
          candidates = []
          configured = ENV["ML50_KOTLINC"]
          if configured && !configured.empty?
            candidates << [configured, "env:ML50_KOTLINC"]
          else
            candidates << ["kotlinc", "PATH:kotlinc"]
            if Gem.win_platform?
              candidates << ["kotlinc.bat", "PATH:kotlinc.bat"]
              common = "C:\\Program Files\\Kotlin\\kotlinc\\bin\\kotlinc.bat"
              candidates << [common, "path:#{common}"] if File.exist?(common)
            end
          end
          probe_first("kotlin", candidates, version_argument: ["-version"], minimum: "1.8")
        end
      end

      def to_h
        {
          "ruby" => ruby.to_h,
          "python" => python.to_h,
          "node" => node.to_h,
          "go" => go.to_h,
          "rust" => rust.to_h,
          "kotlin" => kotlin.to_h,
          "tsc" => {
            "status" => "not_detected",
            "reason" => "TypeScript adapter uses a checked-in subset parser; no external tsc is claimed"
          }
        }
      end

      private

      def probe_first(name, candidates, version_argument:, minimum:)
        reasons = []
        candidates.each do |command, origin|
          next if command.nil? || command.empty?

          detection = probe(name, [command], version_argument: version_argument, minimum: minimum, origin: origin)
          return detection if detection.available?

          reasons << "#{origin}: #{detection.reason}"
        end
        Detection.new(status: "blocked", command: nil, version: nil, path: nil,
                      reason: "no usable #{name}: #{reasons.join('; ')}", origin: "detection")
      end

      def probe(name, command, version_argument:, minimum:, origin: "detected")
        Dir.mktmpdir("ml50-probe-") do |dir|
          runner = ProcessRunner.new(stdout_path: File.join(dir, "out"), stderr_path: File.join(dir, "err"))
          result = runner.run(command + version_argument, timeout_ms: 3000, cwd: dir)
          if result.timed_out?
            return Detection.new(status: "blocked", command: command, version: nil, path: nil,
                                 reason: "version probe timed out", origin: origin)
          end
          if !result.spawned?
            return Detection.new(status: "blocked", command: command, version: nil, path: nil,
                                 reason: result.spawn_error, origin: origin)
          end
          if result.exit_code != 0
            detail = result.stderr.strip.empty? ? result.stdout.strip : result.stderr.strip
            return Detection.new(status: "blocked", command: command, version: nil, path: nil,
                                 reason: "version probe exited #{result.exit_code}: #{detail[0, 300]}", origin: origin)
          end
          output = [result.stdout, result.stderr].map(&:strip).reject(&:empty?).join(" ")
          version = extract_version(name, output)
          unless version
            return Detection.new(status: "blocked", command: command, version: nil, path: nil,
                                 reason: "could not parse version from #{output[0, 200].inspect}", origin: origin)
          end
          if minimum && Gem::Version.new(version) < Gem::Version.new(minimum)
            return Detection.new(status: "blocked", command: command, version: version, path: nil,
                                 reason: "#{name} #{version} is older than #{minimum}", origin: origin)
          end
          Detection.new(status: "available", command: command, version: version,
                        path: command.first, reason: nil, origin: origin)
        end
      rescue ArgumentError => e
        Detection.new(status: "blocked", command: command, version: nil, path: nil,
                      reason: "version comparison failed: #{e.message}", origin: origin)
      end

      def extract_version(name, output)
        pattern = case name
                  when "ruby" then /(\d+\.\d+\.\d+)/
                  when "python" then /Python\s+(\d+\.\d+\.\d+)/
                  when "node" then /v(\d+\.\d+\.\d+)/
                  when "go" then /go(\d+\.\d+(?:\.\d+)?)/
                  when "rust" then /rustc\s+(\d+\.\d+\.\d+)/
                  when "kotlin" then /kotlinc(?:-jvm)?\s+(\d+\.\d+(?:\.\d+)?)/i
                  else /(\d+\.\d+(?:\.\d+)?)/
                  end
        match = output.match(pattern)
        match && match[1]
      end
    end
  end
end
