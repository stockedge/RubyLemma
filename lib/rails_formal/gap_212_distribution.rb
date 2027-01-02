# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "optparse"
require "rbconfig"
require "rubygems"
require "shellwords"
require "time"
require "tmpdir"
require_relative "read_only_inventory"

module RailsFormal
  # Issue #212 OPS4.C1-OPS4.C4: distribution packaging, offline installation,
  # read-only diagnosis of an external neutral Rails checkout, v1/v2 upgrade,
  # rollback, corrupt-update recovery, #198 reference verdict comparison, and
  # executable Japanese/English installation documents.
  #
  # The package is a self-contained directory plus a deterministic POSIX tar
  # archive, manifest.json, and SHA256SUMS.  Diagnosis is static read-only and
  # never executes target Ruby code, never connects to the network, and records
  # before/after SHA-256 digests and the complete file list of the target.
  module Gap212Distribution
    SCHEMA_VERSION = 1
    ISSUE_ID = 212
    PARENT_ISSUE_ID = 50
    WORK_IDS = %w[OPS4.C1 OPS4.C2 OPS4.C3 OPS4.C4].freeze
    MODULE_VERSION = "1.0.0"
    PACKAGE_NAME = "rails_formal_diagnostic_cli"
    PACKAGE_KIND = "rails_formal_gap_212_distribution_manifest"
    SUPPORTED_VERSIONS = %w[1.0.0 2.0.0].freeze
    VERSION_ALIASES = {
      "v1" => "1.0.0", "1" => "1.0.0", "1.0" => "1.0.0", "1.0.0" => "1.0.0",
      "v1.0.0" => "1.0.0",
      "v2" => "2.0.0", "2" => "2.0.0", "2.0" => "2.0.0", "2.0.0" => "2.0.0",
      "v2.0.0" => "2.0.0"
    }.freeze
    RELEASE_CHANNELS = { "1.0.0" => "v1", "2.0.0" => "v2" }.freeze
    REPOSITORY_ROOT = File.expand_path("../..", __dir__)
    DOC_PATHS = {
      "JA" => "docs/rails_formal/INSTALL_JA.md",
      "EN" => "docs/rails_formal/INSTALL_EN.md"
    }.freeze
    DEFAULT_CONFIG = {
      "diagnostic_timeout_seconds" => 60,
      "output_format" => "json",
      "repository_label" => "neutral_rails_app",
      "preserve_target_read_only" => true
    }.freeze
    PINNED_DEPENDENCIES = [
      {
        "name" => "prism", "version" => ">= 1.0.0", "required" => true, "bundled" => false,
        "source" => "pre-fetched ruby gem (no runtime network fetch)",
        "purpose" => "static Ruby AST parsing in Issue #198 ReadOnlyInventory"
      },
      {
        "name" => "rbs", "version" => ">= 3.0.0", "required" => false, "bundled" => false,
        "source" => "pre-fetched ruby gem (optional parser)",
        "purpose" => "RBS signature parsing; absent or unavailable RBS files stay unparsed"
      },
      {
        "name" => "psych", "version" => "stdlib", "required" => true, "bundled" => false,
        "source" => "Ruby standard library",
        "purpose" => "YAML configuration parsing"
      },
      {
        "name" => "git", "version" => "system", "required" => false, "bundled" => false,
        "source" => "host tool (read-only commands only)",
        "purpose" => "HEAD/status inspection; non-git targets are reported as unversioned"
      }
    ].freeze

    HASH_PATTERN = /\A[0-9a-f]{64}\z/.freeze

    class InvalidInput < ArgumentError; end

    class PackageError < StandardError
      attr_reader :reason, :detail

      def initialize(reason, detail = nil)
        @reason = reason.to_s
        @detail = detail || @reason
        super(@detail)
      end
    end

    # External connection prohibition hook.  The hook replaces Ruby socket
    # constructors with a fail-closed denial and counts attempted connections.
    module OfflineGuard
      class NetworkDisabledError < StandardError; end

      @attempts = 0
      @installed = false

      class << self
        attr_accessor :attempts

        def installed?
          @installed == true
        end

        def installed!
          @installed = true
        end

        def denied!(operation = "network")
          self.attempts = attempts.to_i + 1
          raise NetworkDisabledError,
                "external network access is forbidden in RailsFormal offline diagnosis (#{operation})"
        end
      end
    end

    module_function

    # ---- Generic helpers ----------------------------------------------------------------

    def deep_copy(value)
      case value
      when Hash
        value.each_with_object({}) { |(key, item), copy| copy[key] = deep_copy(item) }
      when Array
        value.map { |item| deep_copy(item) }
      else
        value
      end
    end

    def canonical_value(value)
      case value
      when Hash
        value.keys.sort_by(&:to_s).to_h { |key| [key.to_s, canonical_value(value[key])] }
      when Array
        value.map { |item| canonical_value(item) }
      else
        value
      end
    end

    def canonical_json(value)
      JSON.generate(canonical_value(value))
    end

    def digest_json(value)
      Digest::SHA256.hexdigest(canonical_json(value))
    end

    def sha256_bytes(bytes)
      Digest::SHA256.hexdigest(bytes.to_s)
    end

    def sha256_file(path)
      Digest::SHA256.file(path).hexdigest
    end

    def normalize_relative_path(path)
      path.to_s.tr("\\", "/")
    end

    def relative_path?(path)
      value = normalize_relative_path(path)
      !value.empty? && !value.start_with?("/") && !value.match?(/\A[A-Za-z]:/) &&
        !value.split("/").include?("..")
    end

    def portable_relpath(path, base)
      candidate = normalize_relative_path(File.expand_path(path.to_s))
      root = normalize_relative_path(File.expand_path(base.to_s)).sub(%r{/\z}, "")
      if Gem.win_platform?
        return candidate[root.length + 1..] if candidate.downcase.start_with?("#{root.downcase}/")
      elsif candidate.start_with?("#{root}/")
        return candidate[root.length + 1..]
      end
      File.basename(candidate)
    end

    def inside_directory?(candidate, base)
      c = normalize_relative_path(File.expand_path(candidate.to_s)).sub(%r{/\z}, "")
      b = normalize_relative_path(File.expand_path(base.to_s)).sub(%r{/\z}, "")
      if Gem.win_platform?
        c = c.downcase
        b = b.downcase
      end
      c == b || c.start_with?("#{b}/")
    end

    def load_json_file(path, label = "JSON")
      raise InvalidInput, "missing_file: #{label} not found: #{path}" unless File.file?(path)

      JSON.parse(File.read(path, encoding: "utf-8"))
    rescue JSON::ParserError => error
      raise InvalidInput, "invalid_json: #{label}: #{error.message}"
    end

    def write_file_atomic(path, bytes)
      FileUtils.mkdir_p(File.dirname(path))
      temporary = "#{path}.tmp.#{Process.pid}.#{Time.now.to_f}"
      File.binwrite(temporary, bytes)
      begin
        File.rename(temporary, path)
      rescue Errno::EEXIST, Errno::EACCES, Errno::EPERM
        File.delete(path) if File.exist?(path)
        File.rename(temporary, path)
      end
    ensure
      File.delete(temporary) if temporary && File.exist?(temporary)
    end

    def write_json_atomic(path, document)
      write_file_atomic(path, "#{JSON.pretty_generate(document)}\n")
    end

    def normalize_version(version)
      key = version.to_s.strip.downcase
      normalized = VERSION_ALIASES[key]
      unless normalized
        raise PackageError.new(
          "unsupported_version",
          "unsupported package version #{version.inspect}; supported versions: v1 (1.0.0), v2 (2.0.0)"
        )
      end
      normalized
    end

    def release_channel(version)
      RELEASE_CHANNELS.fetch(normalize_version(version))
    end

    def normalize_config(raw)
      return {} if raw.nil?
      raise InvalidInput, "config must be a JSON object" unless raw.is_a?(Hash)

      deep_copy(raw).each_with_object({}) { |(key, value), out| out[key.to_s] = value }
    end

    def now_iso8601
      Time.now.utc.iso8601
    end

    # ---- Offline environment and external connection prohibition hook --------------------

    def offline_environment(base_env: ENV, home: nil)
      keep = %w[
        PATH Path SystemRoot SYSTEMROOT windir SystemDrive ComSpec COMSPEC PATHEXT
        TEMP TMP TMPDIR LANG LC_ALL GEM_HOME GEM_PATH GEM_ROOT RUBY_HOME
        ProgramFiles ProgramFiles(x86) CommonProgramFiles APPDATA LOCALAPPDATA
        NUMBER_OF_PROCESSORS PROCESSOR_ARCHITECTURE OS
      ]
      env = {}
      keep.each do |key|
        env[key] = base_env[key] if base_env[key] && !base_env[key].to_s.empty?
      end
      home_value = home ? File.expand_path(home.to_s) : File.expand_path(Dir.tmpdir)
      env["HOME"] = home_value
      env["USERPROFILE"] = home_value if Gem.win_platform?
      env.merge!(
        "RAILS_FORMAL_OFFLINE" => "1",
        "DISABLE_NETWORK" => "1",
        "NETWORK_ALLOWED" => "0",
        "HTTP_PROXY" => "http://127.0.0.1:9",
        "HTTPS_PROXY" => "http://127.0.0.1:9",
        "ALL_PROXY" => "http://127.0.0.1:9",
        "http_proxy" => "http://127.0.0.1:9",
        "https_proxy" => "http://127.0.0.1:9",
        "all_proxy" => "http://127.0.0.1:9",
        "NO_PROXY" => "",
        "no_proxy" => ""
      )
      env
    end

    def offline_environment_summary(env = offline_environment)
      {
        "offline" => true,
        "env_offline_flag" => env["RAILS_FORMAL_OFFLINE"],
        "disable_network" => env["DISABLE_NETWORK"],
        "network_allowed" => env["NETWORK_ALLOWED"],
        "http_proxy" => env["HTTP_PROXY"],
        "https_proxy" => env["HTTPS_PROXY"],
        "no_proxy" => env["NO_PROXY"],
        "external_connection_hook" => "Ruby socket constructor monkeypatch (OfflineGuard)",
        "inherits_bundle_gemfile" => env.key?("BUNDLE_GEMFILE"),
        "inherits_rubyopt" => env.key?("RUBYOPT")
      }
    end

    def install_offline_guard!
      OfflineGuard.attempts = 0 if OfflineGuard.attempts.nil?
      return OfflineGuard.attempts if OfflineGuard.installed?

      require "socket"
      class << TCPSocket
        def new(*)
          RailsFormal::Gap212Distribution::OfflineGuard.denied!("TCPSocket.new")
        end

        def open(*)
          RailsFormal::Gap212Distribution::OfflineGuard.denied!("TCPSocket.open")
        end
      end
      class << UDPSocket
        def new(*)
          RailsFormal::Gap212Distribution::OfflineGuard.denied!("UDPSocket.new")
        end

        def open(*)
          RailsFormal::Gap212Distribution::OfflineGuard.denied!("UDPSocket.open")
        end
      end
      if defined?(Socket)
        class << Socket
          def tcp(*)
            RailsFormal::Gap212Distribution::OfflineGuard.denied!("Socket.tcp")
          end

          def udp(*)
            RailsFormal::Gap212Distribution::OfflineGuard.denied!("Socket.udp")
          end

          def getaddrinfo(*)
            RailsFormal::Gap212Distribution::OfflineGuard.denied!("Socket.getaddrinfo")
          end
        end
      end
      if defined?(Addrinfo)
        class << Addrinfo
          def getaddrinfo(*)
            RailsFormal::Gap212Distribution::OfflineGuard.denied!("Addrinfo.getaddrinfo")
          end
        end
      end
      OfflineGuard.installed!
      OfflineGuard.attempts
    end

    def offline_guard_installed?
      OfflineGuard.installed?
    end

    def offline_guard_attempts
      OfflineGuard.attempts.to_i
    end

    # ---- Compatibility/dependency verification -------------------------------------------

    def version_gte?(actual, minimum)
      return false if actual.to_s.strip.empty? || minimum.to_s.strip.empty?

      Gem::Version.new(actual.to_s) >= Gem::Version.new(minimum.to_s)
    rescue ArgumentError
      a = actual.to_s.split(".").map(&:to_i)
      b = minimum.to_s.split(".").map(&:to_i)
      (a <=> b).to_i >= 0
    end

    def ruby_satisfies?(ruby_version, requirement)
      text = requirement.to_s.strip
      return true if text.empty?
      if (match = /\A>=\s*(\d+(?:\.\d+)*)\z/.match(text))
        version_gte?(ruby_version, match[1])
      elsif text.match?(/\A\d+(?:\.\d+)*\z/)
        Gem::Version.new(ruby_version.to_s) == Gem::Version.new(text)
      else
        false
      end
    rescue ArgumentError
      false
    end

    def detected_os(platform = RUBY_PLATFORM)
      value = platform.to_s.downcase
      if value.include?("linux")
        "linux"
      elsif value.include?("darwin") || value.include?("mac")
        "macos"
      elsif value.match?(/mingw|mswin|cygwin|win32|windows/)
        "windows"
      else
        value
      end
    end

    def detected_dependency_version(name)
      case name.to_s
      when "prism"
        begin
          require "prism"
          defined?(Prism::VERSION) ? Prism::VERSION : nil
        rescue LoadError
          nil
        end
      when "rbs"
        begin
          require "rbs"
          defined?(RBS::VERSION) ? RBS::VERSION : nil
        rescue LoadError
          nil
        end
      when "psych"
        begin
          require "psych"
          defined?(Psych::VERSION) ? Psych::VERSION : "available"
        rescue LoadError
          nil
        end
      when "git"
        begin
          stdout, _stderr, status = Open3.capture3("git", "--version")
          status.success? ? stdout.strip : nil
        rescue Errno::ENOENT
          nil
        end
      else
        nil
      end
    end

    def verify_runtime_environment(manifest, ruby_version: RUBY_VERSION,
                                   dependency_versions: nil, platform: RUBY_PLATFORM)
      compatibility = manifest.is_a?(Hash) ? manifest["compatibility"] : nil
      compatibility = {} unless compatibility.is_a?(Hash)
      reasons = []
      missing_dependencies = []
      dependency_mismatches = []

      os_name = detected_os(platform)
      supported_os = Array(compatibility["supported_os"]).map(&:to_s)
      reasons << "unsupported_os" unless supported_os.empty? || supported_os.include?(os_name)

      required_ruby = compatibility.dig("ruby", "required").to_s
      reasons << "unsupported_ruby" unless ruby_satisfies?(ruby_version, required_ruby)

      supplied = dependency_versions.is_a?(Hash) ? dependency_versions.transform_keys(&:to_s) : nil
      dependency_rows = []
      Array(compatibility["dependencies"]).each do |dependency|
        next unless dependency.is_a?(Hash)

        name = dependency["name"].to_s
        pinned = dependency["version"].to_s
        actual = if supplied
                   supplied[name]
                 else
                   detected_dependency_version(name)
                 end
        required = dependency["required"] == true
        row = {
          "name" => name, "required" => required, "pinned_version" => pinned,
          "detected_version" => actual
        }
        if required && (actual.nil? || actual.to_s.strip.empty?)
          reasons << "missing_dependency"
          missing_dependencies << name
          row["status"] = "missing"
        elsif actual && pinned.start_with?(">=") &&
              Gem::Version.new(actual.to_s) < Gem::Version.new(pinned.delete_prefix(">=").strip)
          reasons << "dependency_version_mismatch"
          dependency_mismatches << {
            "name" => name, "expected" => pinned, "actual" => actual.to_s
          }
          row["status"] = "version_mismatch"
        elsif actual && pinned.match?(/\A\d+(?:\.\d+)+\z/) && actual.to_s != pinned
          reasons << "dependency_version_mismatch"
          dependency_mismatches << {
            "name" => name, "expected" => pinned, "actual" => actual.to_s
          }
          row["status"] = "version_mismatch"
        else
          row["status"] = "ok"
        end
        dependency_rows << row
      end

      reasons = reasons.uniq
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_212_environment_verification",
        "status" => reasons.empty? ? "verified" : "rejected",
        "reason" => reasons.first,
        "reasons" => reasons,
        "platform" => platform.to_s,
        "detected_os" => os_name,
        "supported_os" => supported_os,
        "ruby_version" => ruby_version.to_s,
        "ruby_required" => required_ruby,
        "dependencies" => dependency_rows,
        "missing_dependencies" => missing_dependencies,
        "dependency_mismatches" => dependency_mismatches
      }
    end

    # ---- Tar archive helpers -------------------------------------------------------------

    def tar_split_name(name)
      return [name, ""] if name.bytesize <= 100

      154.downto(1) do |index|
        next unless name.byteslice(index, 1) == "/"

        prefix = name.byteslice(0, index)
        short = name.byteslice(index + 1, name.bytesize)
        next if short.nil? || short.empty? || short.bytesize > 100 || prefix.bytesize > 155

        return [short, prefix]
      end
      raise PackageError.new("tar_path_too_long", "tar entry name is too long: #{name}")
    end

    def tar_header(name, size, mode)
      short, prefix = tar_split_name(name)
      header = "\0".b * 512
      header[0, short.bytesize] = short.b
      header[100, 8] = format("%07o", mode).b + "\0".b
      header[108, 8] = "0000000\0".b
      header[116, 8] = "0000000\0".b
      header[124, 12] = format("%011o", size).b + "\0".b
      header[136, 12] = "00000000000\0".b
      header[148, 8] = "        ".b
      header[156, 1] = "0".b
      header[257, 6] = "ustar\0".b
      header[263, 2] = "00".b
      header[329, 8] = "0000000\0".b
      header[337, 8] = "0000000\0".b
      header[345, prefix.bytesize] = prefix.b unless prefix.empty?
      checksum = header.bytes.sum
      header[148, 8] = format("%06o", checksum).b + "\0 ".b
      header
    end

    def write_tar_archive(directory, tar_path, prefix:)
      FileUtils.mkdir_p(File.dirname(tar_path))
      entries = Dir.glob(File.join(directory, "**", "*"), File::FNM_DOTMATCH)
                   .select { |path| File.file?(path) }
                   .sort_by { |path| portable_relpath(path, directory) }
      File.open(tar_path, "wb") do |io|
        entries.each do |absolute|
          relative = portable_relpath(absolute, directory)
          arcname = "#{prefix}/#{relative}"
          bytes = File.binread(absolute)
          mode = relative.start_with?("payload/bin/") ? 0o755 : 0o644
          io.write(tar_header(arcname, bytes.bytesize, mode))
          io.write(bytes)
          padding = (512 - (bytes.bytesize % 512)) % 512
          io.write("\0".b * padding) if padding.positive?
        end
        io.write("\0".b * 1024)
      end
      tar_path
    end

    def read_tar_entries(tar_path)
      bytes = File.binread(tar_path)
      entries = {}
      offset = 0
      while offset + 512 <= bytes.bytesize
        header = bytes.byteslice(offset, 512)
        offset += 512
        break if header.bytes.all?(&:zero?)

        name = header[0, 100].to_s.sub(/\0.*/m, "")
        prefix = header[345, 155].to_s.sub(/\0.*/m, "")
        full_name = prefix.empty? ? name : "#{prefix}/#{name}"
        size_field = header[124, 12].to_s.sub(/\0.*/m, "").strip
        size = size_field.empty? ? 0 : size_field.to_i(8)
        type = header[156, 1].to_s
        if type == "0" || type == "\0" || type.empty?
          raise PackageError.new("corrupt_archive", "truncated tar entry #{full_name}") if offset + size > bytes.bytesize

          entries[full_name] = bytes.byteslice(offset, size) || "".b
        end
        offset += ((size + 511) / 512) * 512
      end
      entries
    end

    def strip_tar_prefix(entries)
      return entries if entries.key?("manifest.json")

      manifest_key = entries.keys.find { |key| key.end_with?("/manifest.json") }
      raise PackageError.new("missing_file", "tar archive does not contain manifest.json") unless manifest_key

      prefix = manifest_key.split("/")[0...-1].join("/")
      stripped = {}
      entries.each do |key, value|
        raise PackageError.new("unexpected_root", "tar entry escapes archive root: #{key}") unless key.start_with?("#{prefix}/")

        stripped[key.delete_prefix("#{prefix}/")] = value
      end
      stripped
    end

    # ---- Manifest and package verification ----------------------------------------------

    def validate_manifest_shape!(manifest)
      raise PackageError.new("invalid_manifest", "manifest must be a JSON object") unless manifest.is_a?(Hash)
      unless manifest["schema_version"] == SCHEMA_VERSION &&
             manifest["kind"] == PACKAGE_KIND &&
             manifest["issue_id"] == ISSUE_ID &&
             manifest["parent_issue_id"] == PARENT_ISSUE_ID
        raise PackageError.new("invalid_manifest", "manifest identity/schema is invalid")
      end

      package = manifest["package"]
      unless package.is_a?(Hash) && package["name"] == PACKAGE_NAME
        raise PackageError.new("invalid_manifest", "manifest package name is invalid")
      end
      version = normalize_version(package["version"])
      unless package["release_channel"] == RELEASE_CHANNELS.fetch(version)
        raise PackageError.new("invalid_manifest", "release channel does not match package version")
      end

      compatibility = manifest["compatibility"]
      unless compatibility.is_a?(Hash) &&
             Array(compatibility["supported_os"]).include?("linux") &&
             compatibility.dig("ruby", "required").is_a?(String) &&
             compatibility["dependencies"].is_a?(Array) &&
             !compatibility["dependencies"].empty? &&
             compatibility["separately_required_runtime"].is_a?(Array)
        raise PackageError.new("invalid_manifest", "manifest compatibility metadata is incomplete")
      end

      contents = manifest["contents"]
      unless contents.is_a?(Hash) &&
             contents["payload_root"] == "payload" &&
             contents["files"].is_a?(Array) && !contents["files"].empty?
        raise PackageError.new("invalid_manifest", "manifest contents metadata is incomplete")
      end
      paths = []
      contents["files"].each do |entry|
        unless entry.is_a?(Hash) && relative_path?(entry["path"]) &&
               entry["path"].start_with?("payload/") &&
               entry["bytes"].is_a?(Integer) && entry["bytes"] >= 0 &&
               entry["sha256"].to_s.match?(HASH_PATTERN)
          raise PackageError.new("invalid_manifest", "manifest payload file entry is invalid")
        end
        paths << entry["path"]
      end
      raise PackageError.new("invalid_manifest", "manifest contains duplicate payload paths") unless paths.uniq == paths
      unless contents["contents_sha256"] == digest_json(contents["files"])
        raise PackageError.new("invalid_manifest", "manifest contents_sha256 does not match payload entries")
      end

      manifest
    end

    def parse_sha256sums(text)
      sums = {}
      text.to_s.split(/\r?\n/).each do |line|
        next if line.strip.empty?
        match = /\A([0-9a-f]{64})\s{2}(.+)\z/.match(line)
        raise PackageError.new("invalid_sha256sums", "malformed SHA256SUMS line") unless match

        path = match[2]
        raise PackageError.new("invalid_sha256sums", "unsafe SHA256SUMS path") unless relative_path?(path)
        raise PackageError.new("invalid_sha256sums", "duplicate SHA256SUMS path #{path}") if sums.key?(path)

        sums[path] = match[1]
      end
      sums
    end

    def verify_package_files(files, expected_version: nil, package_format: "directory",
                             package_path: nil)
      manifest_bytes = files["manifest.json"]
      raise PackageError.new("missing_file", "package is missing manifest.json") unless manifest_bytes

      manifest = JSON.parse(manifest_bytes.dup.force_encoding("UTF-8"))
      validate_manifest_shape!(manifest)
      version = normalize_version(manifest.dig("package", "version"))
      if expected_version
        requested = normalize_version(expected_version)
        if requested != version
          raise PackageError.new(
            "package_version_mismatch",
            "expected package version #{requested}, found #{version}"
          )
        end
      end

      entries = manifest.dig("contents", "files")
      expected_payload_paths = entries.map { |entry| entry.fetch("path") }
      allowed_paths = (expected_payload_paths + %w[manifest.json SHA256SUMS]).sort
      actual_paths = files.keys.sort
      missing = allowed_paths - actual_paths
      raise PackageError.new("missing_file", "package is missing #{missing.first}") unless missing.empty?

      extra = actual_paths - allowed_paths
      raise PackageError.new("unexpected_file", "package contains unexpected file #{extra.first}") unless extra.empty?

      entries.each do |entry|
        path = entry.fetch("path")
        bytes = files.fetch(path)
        unless bytes.bytesize == entry.fetch("bytes")
          raise PackageError.new("size_mismatch", "file size mismatch for #{path}")
        end
        actual_sha = sha256_bytes(bytes)
        unless actual_sha == entry.fetch("sha256")
          raise PackageError.new(
            "digest_mismatch",
            "SHA-256 mismatch for #{path}: expected #{entry['sha256']}, got #{actual_sha}"
          )
        end
      end

      sums = parse_sha256sums(files["SHA256SUMS"].to_s)
      expected_sum_paths = (expected_payload_paths + ["manifest.json"]).sort
      unless sums.keys.sort == expected_sum_paths
        raise PackageError.new("checksum_file_mismatch", "SHA256SUMS does not cover exactly the package files")
      end
      expected_sum_paths.each do |path|
        actual_sha = sha256_bytes(files.fetch(path))
        unless sums[path] == actual_sha
          raise PackageError.new("checksum_file_mismatch", "SHA256SUMS mismatch for #{path}")
        end
      end

      compatibility_check = verify_runtime_environment(manifest)
      unless compatibility_check["status"] == "verified"
        raise PackageError.new(
          compatibility_check["reason"] || "environment_rejected",
          "runtime environment rejected: #{compatibility_check['reasons'].join(', ')}"
        )
      end

      manifest
    rescue JSON::ParserError => error
      raise PackageError.new("invalid_manifest", "manifest JSON is invalid: #{error.message}")
    end

    def verify_package_report(package_path, manifest:, package_format:, package_sha256:)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_212_distribution_verify_report",
        "status" => "verified",
        "issue_id" => ISSUE_ID,
        "work_id" => "OPS4.C1",
        "package_format" => package_format,
        "package_version" => normalize_version(manifest.dig("package", "version")),
        "release_channel" => manifest.dig("package", "release_channel"),
        "manifest_sha256" => manifest.dig("contents", "contents_sha256"),
        "package_sha256" => package_sha256,
        "file_count" => manifest.dig("contents", "file_count"),
        "total_bytes" => manifest.dig("contents", "total_bytes"),
        "required_disk_bytes" => manifest.dig("contents", "required_disk_bytes"),
        "supported_os" => manifest.dig("compatibility", "supported_os"),
        "ruby_required" => manifest.dig("compatibility", "ruby", "required"),
        "dependencies" => manifest.dig("compatibility", "dependencies"),
        "separately_required_runtime" => manifest.dig("compatibility", "separately_required_runtime"),
        "manifest" => manifest
      }
    end

    def rejected_verify(reason, detail, extra = {})
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_212_distribution_verify_report",
        "status" => "rejected",
        "issue_id" => ISSUE_ID,
        "work_id" => "OPS4.C1",
        "reason" => reason.to_s,
        "detail" => detail.to_s
      }.merge(extra)
    end

    def read_directory_package_files(path)
      files = {}
      Dir.glob(File.join(path, "**", "*"), File::FNM_DOTMATCH).each do |absolute|
        next unless File.file?(absolute)

        relative = portable_relpath(absolute, path)
        files[relative] = File.binread(absolute)
      end
      files
    end

    def verify_package(package_path, expected_version: nil)
      path = File.expand_path(package_path.to_s)
      return rejected_verify("missing_package", "package not found: #{package_path}") unless File.exist?(path)

      if File.directory?(path)
        files = read_directory_package_files(path)
        manifest = verify_package_files(files, expected_version: expected_version,
                                              package_format: "directory", package_path: path)
        package_sha = digest_json(files.transform_values { |bytes| sha256_bytes(bytes) })
        verify_package_report(path, manifest: manifest, package_format: "directory",
                                    package_sha256: package_sha)
      elsif File.file?(path) && path.downcase.end_with?(".tar")
        entries = strip_tar_prefix(read_tar_entries(path))
        manifest = verify_package_files(entries, expected_version: expected_version,
                                               package_format: "tar", package_path: path)
        verify_package_report(path, manifest: manifest, package_format: "tar",
                                    package_sha256: sha256_file(path))
      else
        rejected_verify("unsupported_package_format",
                        "package must be a self-contained directory or .tar archive")
      end
    rescue PackageError => error
      rejected_verify(error.reason, error.message)
    rescue SystemCallError, IOError => error
      rejected_verify("invalid_package", "#{error.class}: #{error.message}")
    end

    def verify_package!(package_path, expected_version: nil)
      report = verify_package(package_path, expected_version: expected_version)
      return report if report["status"] == "verified"

      raise PackageError.new(report.fetch("reason"), report.fetch("detail"))
    end

    def read_package_files(package_path)
      path = File.expand_path(package_path.to_s)
      if File.directory?(path)
        read_directory_package_files(path)
      else
        strip_tar_prefix(read_tar_entries(path))
      end
    end

    # ---- Package build -------------------------------------------------------------------

    def bundled_diagnose_script
      <<~RUBY
        #!/usr/bin/env ruby
        # frozen_string_literal: true

        $LOAD_PATH.unshift(File.expand_path("../lib", __dir__))
        require "rails_formal/offline_guard"
        require "rails_formal/gap_212_distribution"

        package_root = File.expand_path("../..", __dir__)
        manifest_path = File.join(package_root, "manifest.json")
        begin
          manifest = JSON.parse(File.read(manifest_path, encoding: "utf-8"))
        rescue StandardError => error
          warn "rails_formal_diagnose: cannot read package manifest: \#{error.class}: \#{error.message}"
          exit 2
        end
        exit RailsFormal::Gap212Distribution.bundled_cli(
          ARGV, package_manifest: manifest, package_root: package_root
        )
      RUBY
    end

    def bundled_offline_guard_source
      <<~RUBY
        # frozen_string_literal: true

        require_relative "gap_212_distribution"
        RailsFormal::Gap212Distribution.install_offline_guard!
      RUBY
    end

    def source_commit_for(root)
      stdout, _stderr, status = Open3.capture3(
        { "GIT_OPTIONAL_LOCKS" => "0" },
        "git", "--no-optional-locks", "-C", root, "rev-parse", "--verify", "HEAD"
      )
      status.success? ? stdout.strip : nil
    rescue SystemCallError
      nil
    end

    def build_package(output:, version: "1.0.0", root: REPOSITORY_ROOT, metadata: {})
      normalized = normalize_version(version)
      source_root = File.expand_path(root.to_s)
      destination = File.expand_path(output.to_s)
      raise InvalidInput, "source root does not exist: #{source_root}" unless File.directory?(source_root)
      raise InvalidInput, "output path already exists: #{destination}" if File.exist?(destination)

      source_files = {
        "lib/rails_formal/checkout_git.rb" => "payload/lib/rails_formal/checkout_git.rb",
        "lib/rails_formal/read_only_inventory.rb" => "payload/lib/rails_formal/read_only_inventory.rb",
        "lib/rails_formal/gap_212_distribution.rb" => "payload/lib/rails_formal/gap_212_distribution.rb",
        "LICENSE" => "payload/LICENSE"
      }
      FileUtils.mkdir_p(destination)
      source_files.each do |source_relative, target_relative|
        source = File.join(source_root, source_relative)
        raise InvalidInput, "source file missing: #{source_relative}" unless File.file?(source)

        target = File.join(destination, target_relative)
        FileUtils.mkdir_p(File.dirname(target))
        File.binwrite(target, File.binread(source))
      end

      guard_path = File.join(destination, "payload/lib/rails_formal/offline_guard.rb")
      File.binwrite(guard_path, bundled_offline_guard_source)

      script_path = File.join(destination, "payload/bin/rails_formal_diagnose.rb")
      FileUtils.mkdir_p(File.dirname(script_path))
      File.binwrite(script_path, bundled_diagnose_script)
      begin
        File.chmod(0o755, script_path)
      rescue SystemCallError, NotImplementedError
        nil
      end

      DOC_PATHS.each do |label, relative|
        source = File.join(source_root, relative)
        next unless File.file?(source)

        target = File.join(destination, "payload/docs", File.basename(relative))
        FileUtils.mkdir_p(File.dirname(target))
        File.binwrite(target, File.binread(source))
      end
      File.binwrite(File.join(destination, "payload/VERSION"), "#{normalized}\n")

      payload_files = Dir.glob(File.join(destination, "payload", "**", "*"), File::FNM_DOTMATCH)
                          .select { |path| File.file?(path) }
                          .map { |path| portable_relpath(path, destination) }
                          .sort
      entries = payload_files.map do |relative|
        absolute = File.join(destination, *relative.split("/"))
        bytes = File.binread(absolute)
        { "path" => relative, "bytes" => bytes.bytesize, "sha256" => sha256_bytes(bytes) }
      end
      total_bytes = entries.sum { |entry| entry.fetch("bytes") }
      contents_sha = digest_json(entries)
      built_at = (metadata["built_at"] || now_iso8601).to_s
      manifest = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => PACKAGE_KIND,
        "issue_id" => ISSUE_ID,
        "parent_issue_id" => PARENT_ISSUE_ID,
        "work_ids" => WORK_IDS.dup,
        "package" => {
          "name" => PACKAGE_NAME,
          "version" => normalized,
          "release_channel" => RELEASE_CHANNELS.fetch(normalized),
          "format" => "self_contained_directory_with_posix_tar_archive",
          "source_commit" => metadata["source_commit"] || source_commit_for(source_root),
          "built_at" => built_at,
          "license" => "MIT",
          "license_file" => "payload/LICENSE",
          "publication_included" => false
        },
        "compatibility" => {
          "supported_os" => %w[linux macos windows],
          "ruby" => {
            "required" => ">= 3.2",
            "tested_versions" => %w[3.4.13 4.0.10],
            "runtime_bundled" => false
          },
          "dependencies" => deep_copy(PINNED_DEPENDENCIES),
          "separately_required_runtime" => [
            "Ruby >= 3.2 (not bundled; use the host Ruby runtime)",
            "Prism 1.9.0 (pre-fetched gem; required for static Ruby parsing)",
            "RBS 4.1.3 (pre-fetched gem; optional, missing keeps RBS files unparsed)",
            "Psych (Ruby standard library YAML parser)",
            "Git (optional host tool; only read-only HEAD/status queries)"
          ],
          "network_required_at_runtime" => false,
          "offline_dependency_bundle" => "pre-fetched dependency versions are pinned here and checked before execution; no network fetch is attempted"
        },
        "contents" => {
          "payload_root" => "payload",
          "file_count" => entries.length,
          "total_bytes" => total_bytes,
          "required_disk_bytes" => total_bytes + 16_384,
          "contents_sha256" => contents_sha,
          "files" => entries
        },
        "bundled_entrypoints" => [
          "payload/bin/rails_formal_diagnose.rb",
          "payload/lib/rails_formal/gap_212_distribution.rb",
          "payload/lib/rails_formal/checkout_git.rb",
          "payload/lib/rails_formal/read_only_inventory.rb",
          "payload/lib/rails_formal/offline_guard.rb"
        ],
        "excluded_from_package" => [
          "development checkout", "target Rails project files", "target database",
          "Lean toolchain", ".git metadata", "upload/publish tooling"
        ],
        "limitations" => [
          "Standalone CLI distribution only; this is not a published RubyGem and performs no upload.",
          "Target Ruby code is never executed; diagnosis is the static read-only #198 inventory.",
          "OS-level network firewall isolation is not provided by the package; offline denial is enforced by sanitized environment variables and the Ruby OfflineGuard hook."
        ]
      }
      manifest_path = File.join(destination, "manifest.json")
      File.binwrite(manifest_path, "#{JSON.pretty_generate(manifest)}\n")

      sums_paths = (entries.map { |entry| entry.fetch("path") } + ["manifest.json"]).sort
      sums_text = sums_paths.map do |relative|
        absolute = File.join(destination, *relative.split("/"))
        "#{sha256_file(absolute)}  #{relative}\n"
      end.join
      File.binwrite(File.join(destination, "SHA256SUMS"), sums_text)

      tar_path = "#{destination}.tar"
      write_tar_archive(destination, tar_path, prefix: File.basename(destination))
      tar_sha = sha256_file(tar_path)
      File.binwrite("#{tar_path}.sha256", "#{tar_sha}  #{File.basename(tar_path)}\n")

      verification = verify_package(destination, expected_version: normalized)
      raise PackageError.new(verification["reason"], verification["detail"]) unless verification["status"] == "verified"

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_212_distribution_build_report",
        "status" => "built",
        "issue_id" => ISSUE_ID,
        "work_id" => "OPS4.C1",
        "package_version" => normalized,
        "release_channel" => RELEASE_CHANNELS.fetch(normalized),
        "package_directory" => destination,
        "package_tar" => tar_path,
        "package_tar_sha256" => tar_sha,
        "package_tar_sha256_file" => "#{tar_path}.sha256",
        "manifest_sha256" => sha256_file(manifest_path),
        "contents_sha256" => contents_sha,
        "file_count" => entries.length,
        "total_bytes" => total_bytes,
        "required_disk_bytes" => total_bytes + 16_384,
        "manifest" => manifest,
        "verification" => verification
      }
    end

    # ---- Installation state, upgrade, rollback, recovery ---------------------------------

    def state_path(install_root)
      File.join(File.expand_path(install_root.to_s), "state.json")
    end

    def initial_state
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_212_install_state",
        "issue_id" => ISSUE_ID,
        "current_version" => nil,
        "previous_version" => nil,
        "installed_versions" => {},
        "config" => deep_copy(DEFAULT_CONFIG),
        "evidence" => [],
        "history" => [],
        "sequence" => 0
      }
    end

    def load_state(install_root, required: false)
      path = state_path(install_root)
      if !File.file?(path)
        raise InvalidInput, "installation state not found: #{path}" if required
        return initial_state
      end
      document = JSON.parse(File.read(path, encoding: "utf-8"))
      unless document.is_a?(Hash) && document["schema_version"] == SCHEMA_VERSION &&
             document["kind"] == "rails_formal_gap_212_install_state"
        raise InvalidInput, "installation state is invalid: #{path}"
      end
      document["installed_versions"] = {} unless document["installed_versions"].is_a?(Hash)
      document["config"] = {} unless document["config"].is_a?(Hash)
      document["evidence"] = [] unless document["evidence"].is_a?(Array)
      document["history"] = [] unless document["history"].is_a?(Array)
      document["sequence"] = document["history"].length + document["evidence"].length unless document["sequence"].is_a?(Integer)
      document
    rescue JSON::ParserError => error
      raise InvalidInput, "installation state JSON is invalid: #{error.message}"
    end

    def write_state(install_root, state)
      write_json_atomic(state_path(install_root), state)
    end

    def next_sequence!(state)
      state["sequence"] = state["sequence"].to_i + 1
    end

    def materialize_package(package_path, destination)
      files = read_package_files(package_path)
      FileUtils.mkdir_p(destination)
      files.each do |relative, bytes|
        raise PackageError.new("unsafe_path", "package path escapes destination: #{relative}") unless relative_path?(relative)

        absolute = File.join(destination, *relative.split("/"))
        FileUtils.mkdir_p(File.dirname(absolute))
        File.binwrite(absolute, bytes)
        mode = relative.start_with?("payload/bin/") ? 0o755 : 0o644
        begin
          File.chmod(mode, absolute)
        rescue SystemCallError, NotImplementedError
          nil
        end
      end
      destination
    end

    def installed_version_directory(install_root, version)
      File.join(File.expand_path(install_root.to_s), "versions", normalize_version(version))
    end

    def verify_installed_version(install_root, version)
      target = installed_version_directory(install_root, version)
      return rejected_verify("missing_installed_version", "installed version not found: #{version}") unless File.directory?(target)

      verify_package(target, expected_version: version)
    end

    def invalidate_valid_evidence!(state, new_version, reason)
      count = 0
      timestamp = now_iso8601
      state["evidence"].each do |entry|
        next unless entry.is_a?(Hash) && entry["status"] == "valid"
        next if entry["version"].to_s == new_version.to_s

        entry["status"] = "invalidated"
        entry["invalidation_reason"] = reason
        entry["invalidated_at"] = timestamp
        count += 1
      end
      count
    end

    def evidence_summary(state)
      rows = Array(state["evidence"])
      {
        "total" => rows.length,
        "valid" => rows.count { |entry| entry["status"] == "valid" },
        "invalidated" => rows.count { |entry| entry["status"] == "invalidated" },
        "valid_evidence_ids" => rows.select { |entry| entry["status"] == "valid" }.map { |entry| entry["evidence_id"] }
      }
    end

    def install_package(package_path, install_root:, expected_version: nil, config: nil,
                        offline: false, action: "install")
      verification = verify_package!(package_path, expected_version: expected_version)
      version = normalize_version(verification.fetch("package_version"))
      root = File.expand_path(install_root.to_s)
      state = load_state(root)
      original_state = deep_copy(state)
      previous_current = state["current_version"]
      new_config = normalize_config(config)
      staging = File.join(root, ".staging-#{Process.pid}-#{Time.now.to_f}")
      target_dir = File.join(root, "versions", version)
      invalidated_count = 0

      begin
        materialize_package(package_path, staging)
        verify_package!(staging, expected_version: version)

        if File.exist?(target_dir)
          existing = verify_package!(target_dir, expected_version: version)
          if existing["manifest_sha256"] != verification["manifest_sha256"]
            raise PackageError.new(
              "version_already_installed",
              "version #{version} is already installed with different package contents"
            )
          end
          FileUtils.rm_rf(staging)
        else
          FileUtils.mkdir_p(File.dirname(target_dir))
          File.rename(staging, target_dir)
        end

        timestamp = now_iso8601
        state["installed_versions"][version] = {
          "version" => version,
          "release_channel" => RELEASE_CHANNELS.fetch(version),
          "path" => "versions/#{version}",
          "manifest_sha256" => verification["manifest_sha256"],
          "package_sha256" => verification["package_sha256"],
          "package_format" => verification["package_format"],
          "installed_at" => timestamp
        }
        if previous_current.nil?
          state["config"] = deep_copy(DEFAULT_CONFIG).merge(new_config)
        elsif !new_config.empty?
          state["config"] = state["config"].merge(new_config)
        end
        if previous_current && previous_current != version
          invalidated_count = invalidate_valid_evidence!(state, version, "version_changed")
          state["previous_version"] = previous_current
        end
        state["current_version"] = version
        state["history"] << {
          "sequence" => next_sequence!(state),
          "action" => action,
          "from_version" => previous_current,
          "to_version" => version,
          "status" => "installed",
          "offline" => offline == true,
          "manifest_sha256" => verification["manifest_sha256"],
          "timestamp" => timestamp
        }
        write_state(root, state)
      rescue StandardError
        FileUtils.rm_rf(staging) if File.exist?(staging)
        raise
      end

      install_verification = verify_install(install_root: root)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_212_install_report",
        "status" => "installed",
        "issue_id" => ISSUE_ID,
        "work_id" => "OPS4.C1",
        "action" => action,
        "installed_version" => version,
        "active_version" => state["current_version"],
        "previous_version" => state["previous_version"],
        "package_version" => version,
        "release_channel" => RELEASE_CHANNELS.fetch(version),
        "package_format" => verification["package_format"],
        "manifest_sha256" => verification["manifest_sha256"],
        "package_sha256" => verification["package_sha256"],
        "offline" => offline == true,
        "network_used" => false,
        "config" => state["config"],
        "config_sha256" => digest_json(state["config"]),
        "config_preserved" => previous_current ? digest_json(state["config"]) == digest_json(original_state["config"]) || !new_config.empty? : true,
        "evidence_invalidated_count" => invalidated_count,
        "evidence" => evidence_summary(state),
        "installed_versions" => state["installed_versions"].keys.sort,
        "verification" => install_verification,
        "install_root" => root
      }
    end

    def verify_install(install_root:)
      root = File.expand_path(install_root.to_s)
      begin
        state = load_state(root, required: true)
      rescue InvalidInput => error
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => "rails_formal_gap_212_install_verification",
          "status" => "rejected",
          "issue_id" => ISSUE_ID,
          "work_id" => "OPS4.C1",
          "reason" => "state_missing_or_invalid",
          "detail" => error.message
        }
      end

      versions = state["installed_versions"].keys.sort
      rows = versions.to_h do |version|
        [version, verify_installed_version(root, version)]
      end
      current = state["current_version"]
      current_valid = !current.nil? && rows[current] && rows[current]["status"] == "verified"
      all_valid = !versions.empty? && rows.values.all? { |row| row["status"] == "verified" }
      status = current_valid && all_valid ? "verified" : "rejected"
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_212_install_verification",
        "status" => status,
        "issue_id" => ISSUE_ID,
        "work_id" => "OPS4.C1",
        "reason" => status == "verified" ? "active and installed package contents match manifests and SHA-256 digests" : "installation integrity check failed",
        "active_version" => current,
        "previous_version" => state["previous_version"],
        "installed_versions" => versions,
        "version_verifications" => rows.transform_values do |row|
          row.slice("status", "reason", "package_version", "manifest_sha256", "package_sha256")
        end,
        "config" => state["config"],
        "config_sha256" => digest_json(state["config"]),
        "evidence" => evidence_summary(state),
        "history_count" => state["history"].length
      }
    end

    def upgrade_package(package_path, install_root:, expected_version: nil, config: nil, offline: false)
      root = File.expand_path(install_root.to_s)
      state = load_state(root, required: true)
      old_version = state["current_version"]
      raise InvalidInput, "no existing installed version to upgrade" if old_version.nil?

      original_state = deep_copy(state)
      begin
        report = install_package(
          package_path, install_root: root, expected_version: expected_version,
          config: config, offline: offline, action: "upgrade"
        )
        report["status"] = "upgraded"
        report["kind"] = "rails_formal_gap_212_upgrade_report"
        report["work_id"] = "OPS4.C3"
        report["from_version"] = old_version
        report["auto_recovered"] = false
        report["upgraded"] = true
        report
      rescue StandardError => error
        reason = error.is_a?(PackageError) ? error.reason : "upgrade_failed"
        detail = error.message
        current_state = original_state
        # Restore the pre-upgrade state if a partial write occurred.
        if state_path(root) != "" && File.file?(state_path(root))
          begin
            candidate_state = load_state(root, required: true)
            current_state = candidate_state if candidate_state["current_version"] == old_version
          rescue InvalidInput
            current_state = original_state
          end
        end
        current_state["current_version"] = old_version
        old_verification = verify_installed_version(root, old_version)
        preserved = old_verification["status"] == "verified"
        timestamp = now_iso8601
        current_state["history"] << {
          "sequence" => next_sequence!(current_state),
          "action" => "update_failed_recovered",
          "from_version" => old_version,
          "to_version" => old_version,
          "status" => preserved ? "recovered" : "failed_existing_damaged",
          "reason" => reason,
          "timestamp" => timestamp
        }
        write_state(root, current_state)
        final_verification = verify_install(install_root: root)
        config_preserved = digest_json(current_state["config"]) == digest_json(original_state["config"])
        {
          "schema_version" => SCHEMA_VERSION,
          "kind" => "rails_formal_gap_212_upgrade_report",
          "status" => preserved ? "recovered_after_failed_update" : "failed_existing_version_damaged",
          "issue_id" => ISSUE_ID,
          "work_id" => "OPS4.C3",
          "upgraded" => false,
          "auto_recovered" => preserved,
          "from_version" => old_version,
          "active_version" => current_state["current_version"],
          "previous_version" => current_state["previous_version"],
          "attempted_package" => File.basename(package_path.to_s),
          "error_reason" => reason,
          "error_detail" => detail,
          "existing_version_preserved" => preserved,
          "existing_version_verification" => old_verification,
          "config" => current_state["config"],
          "config_sha256" => digest_json(current_state["config"]),
          "config_preserved" => config_preserved,
          "verification" => final_verification,
          "evidence" => evidence_summary(current_state),
          "history" => current_state["history"].last(3)
        }
      end
    end

    def rollback_package(install_root:, target_version:)
      root = File.expand_path(install_root.to_s)
      target = normalize_version(target_version)
      state = load_state(root, required: true)
      current = state["current_version"]
      raise InvalidInput, "no active installed version to roll back" if current.nil?

      target_verification = verify_installed_version(root, target)
      unless target_verification["status"] == "verified"
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => "rails_formal_gap_212_rollback_report",
          "status" => "rejected",
          "issue_id" => ISSUE_ID,
          "work_id" => "OPS4.C3",
          "reason" => "target_version_invalid",
          "target_version" => target,
          "active_version" => current,
          "target_verification" => target_verification
        }
      end

      old_version = current
      invalidated_count = invalidate_valid_evidence!(state, target, "rollback_to_previous_version")
      state["previous_version"] = old_version
      state["current_version"] = target
      timestamp = now_iso8601
      state["history"] << {
        "sequence" => next_sequence!(state),
        "action" => "rollback",
        "from_version" => old_version,
        "to_version" => target,
        "status" => "rolled_back",
        "timestamp" => timestamp
      }
      write_state(root, state)
      final_verification = verify_install(install_root: root)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_212_rollback_report",
        "status" => "rolled_back",
        "issue_id" => ISSUE_ID,
        "work_id" => "OPS4.C3",
        "from_version" => old_version,
        "to_version" => target,
        "active_version" => state["current_version"],
        "previous_version" => state["previous_version"],
        "config" => state["config"],
        "config_sha256" => digest_json(state["config"]),
        "config_preserved" => true,
        "evidence_invalidated_count" => invalidated_count,
        "old_evidence_remains_invalidated" => state["evidence"].select { |e| e["status"] == "invalidated" }.all? { |e| e["invalidation_reason"] },
        "evidence" => evidence_summary(state),
        "verification" => final_verification
      }
    end

    # ---- Read-only target snapshot and diagnosis ----------------------------------------

    def parse_git_status(output)
      tokens = output.to_s.split("\0")
      entries = []
      until tokens.empty?
        token = tokens.shift
        next if token.nil? || token.empty?

        code = token[0, 2]
        path = token[3..].to_s.tr("\\", "/")
        tokens.shift if code.start_with?("R", "C") && !tokens.empty?
        entries << { "status" => code, "path" => path } unless path.empty?
      end
      entries.sort_by { |entry| [entry["path"], entry["status"]] }
    end

    def git_state(root)
      env = { "GIT_OPTIONAL_LOCKS" => "0" }
      inside_out, _inside_err, inside_status = Open3.capture3(
        env, "git", "--no-optional-locks", "-C", root, "rev-parse", "--is-inside-work-tree"
      )
      unless inside_status.success? && inside_out.strip == "true"
        state = {
          "git_repository" => false, "head" => nil, "dirty" => nil,
          "dirty_state" => "unversioned", "entry_count" => 0, "entries" => []
        }
        return state.merge("state_sha256" => digest_json(state))
      end

      head_out, _head_err, head_status = Open3.capture3(
        env, "git", "--no-optional-locks", "-C", root, "rev-parse", "--verify", "HEAD"
      )
      head = head_status.success? ? head_out.strip : nil
      status_out, status_err, status_status = Open3.capture3(
        env, "git", "--no-optional-locks", "-C", root, "status", "--porcelain=v1", "-z",
        "--untracked-files=all", "--", "."
      )
      raise InvalidInput, "cannot read git status: #{status_err.strip}" unless status_status.success?

      entries = parse_git_status(status_out)
      state = {
        "git_repository" => true,
        "head" => head,
        "dirty" => !entries.empty?,
        "dirty_state" => entries.empty? ? "clean" : "dirty",
        "entry_count" => entries.length,
        "entries" => entries
      }
      state.merge("state_sha256" => digest_json(state))
    rescue Errno::ENOENT
      state = {
        "git_repository" => false, "head" => nil, "dirty" => nil,
        "dirty_state" => "unversioned", "entry_count" => 0, "entries" => [],
        "git_tool" => "unavailable"
      }
      state.merge("state_sha256" => digest_json(state))
    end

    def snapshot_target(root)
      physical = File.realpath(File.expand_path(root.to_s))
      files = []
      walk = lambda do |directory, prefix|
        Dir.children(directory).sort.each do |name|
          next if name == ".git"

          absolute = File.join(directory, name)
          relative = prefix.empty? ? name : "#{prefix}/#{name}"
          stat = File.lstat(absolute)
          raise InvalidInput, "target contains symlink: #{relative}" if stat.symlink?
          if stat.directory?
            walk.call(absolute, relative)
          elsif stat.file?
            bytes = File.binread(absolute)
            files << {
              "path" => relative.tr("\\", "/"),
              "bytes" => bytes.bytesize,
              "sha256" => sha256_bytes(bytes)
            }
          end
        end
      end
      walk.call(physical, "")
      files.sort_by! { |entry| entry.fetch("path") }
      file_list_sha = digest_json(files.map { |entry| entry.fetch("path") })
      tree_sha = digest_json(files.map { |entry| entry.values_at("path", "bytes", "sha256") })
      database_files = files.select do |entry|
        entry.fetch("path").start_with?("db/") &&
          !entry.fetch("path").match?(/\.(?:rb|sql|yml|yaml)\z/)
      end.map { |entry| entry.slice("path", "bytes", "sha256") }
      repository_state = git_state(physical)
      {
        "root_label" => File.basename(physical),
        "file_count" => files.length,
        "file_list_sha256" => file_list_sha,
        "tree_sha256" => tree_sha,
        "files" => files,
        "database_files" => database_files,
        "database_files_sha256" => digest_json(database_files),
        "git_state" => repository_state,
        "git_state_sha256" => repository_state.fetch("state_sha256"),
        "excluded_vcs_metadata" => ".git"
      }
    end

    def inventory_comparable_verdict(inventory)
      repository = inventory["repository"] || {}
      categories = inventory.dig("inventory", "categories") || {}
      category_rows = categories.keys.sort.to_h do |category|
        entry = categories[category] || {}
        files = Array(entry["files"]).map do |file|
          [file["path"], file["status"], file["sha256"], file["bytes"]]
        end
        declarations = Array(entry["declarations"]).length
        [category, { "files" => files, "declaration_count" => declarations }]
      end
      out_of_scope = Array(inventory.dig("inventory", "out_of_scope")).map do |file|
        [file["path"], file["bytes"], file["status"]]
      end.sort
      {
        "schema_version" => 1,
        "mode" => inventory["mode"],
        "status" => inventory["status"],
        "repository" => {
          "name" => repository["name"],
          "git_repository" => repository["git_repository"],
          "commit" => repository["commit"],
          "commit_status" => repository["commit_status"],
          "dirty" => repository["dirty"],
          "dirty_state" => repository["dirty_state"],
          "dirty_entry_count" => repository["dirty_entry_count"],
          "dirty_entries" => repository["dirty_entries"]
        },
        "input_manifest_sha256" => inventory["input_manifest_sha256"],
        "denominators" => inventory["denominators"],
        "category_entries" => category_rows,
        "out_of_scope" => out_of_scope,
        "safety" => inventory["safety"]
      }
    end

    def human_explanation_for(report)
      target = report.fetch("target")
      diagnosis = report.fetch("diagnosis")
      lines = []
      lines << "RailsFormal read-only diagnosis: #{report['status']} (#{report['reason']})."
      lines << "Tool origin=#{report['tool_origin']} package_version=#{report['package_version'] || 'development'}."
      lines << "Target #{target['repository_label']}: #{target['file_count']} files, unchanged=#{target['unchanged']}, " \
               "files_sha256_unchanged=#{target['files_sha256_unchanged']}, " \
               "file_list_unchanged=#{target['file_list_unchanged']}, " \
               "git_state_unchanged=#{target['git_state_unchanged']}, " \
               "database_unchanged=#{target['database_unchanged']}."
      lines << "Inventory mode=#{diagnosis['mode']} status=#{diagnosis['status']}; " \
               "#{diagnosis.dig('denominators', 'display')}."
      lines << "No target Ruby code was executed, no database was opened or migrated, and external network access was disabled."
      lines.join("\n")
    end

    def diagnose_project(root:, repository: nil, timeout: 60, revision: nil,
                         package_version: nil, package_manifest_sha256: nil,
                         tool_origin: "development")
      raise InvalidInput, "timeout must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?

      lexical = File.expand_path(root.to_s)
      raise InvalidInput, "target checkout does not exist: #{lexical}" unless File.exist?(lexical)
      raise InvalidInput, "target checkout must be a directory: #{lexical}" unless File.directory?(lexical)
      raise InvalidInput, "target root must not be a symlink" if File.lstat(lexical).symlink?

      repository_label = repository.to_s.strip
      repository_label = File.basename(File.realpath(lexical)) if repository_label.empty?
      before = snapshot_target(lexical)
      inventory = RailsFormal::ReadOnlyInventory.scan(
        root: lexical, repository: repository_label, revision: revision, timeout: timeout
      )
      after = snapshot_target(lexical)
      unchanged = before == after
      verdict = inventory_comparable_verdict(inventory)
      verdict_digest = digest_json(verdict)
      status = unchanged ? "passed" : "failed"
      reason = unchanged ? "read_only_inventory_completed_without_target_changes" : "target_changed_during_diagnosis"
      report = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_212_distributed_diagnosis",
        "issue_id" => ISSUE_ID,
        "work_id" => "OPS4.C2",
        "status" => status,
        "reason" => reason,
        "tool_origin" => tool_origin.to_s,
        "reference_engine" => "RailsFormal::ReadOnlyInventory (Issue #198)",
        "tool_version" => MODULE_VERSION,
        "package_version" => package_version,
        "package_manifest_sha256" => package_manifest_sha256,
        "timeout_seconds" => timeout,
        "target" => {
          "repository_label" => repository_label,
          "file_count" => before.fetch("file_count"),
          "file_list_sha256_before" => before.fetch("file_list_sha256"),
          "file_list_sha256_after" => after.fetch("file_list_sha256"),
          "tree_sha256_before" => before.fetch("tree_sha256"),
          "tree_sha256_after" => after.fetch("tree_sha256"),
          "files_sha256_unchanged" => before.fetch("tree_sha256") == after.fetch("tree_sha256"),
          "file_list_unchanged" => before.fetch("file_list_sha256") == after.fetch("file_list_sha256"),
          "unchanged" => unchanged,
          "git_state_unchanged" => before.fetch("git_state_sha256") == after.fetch("git_state_sha256"),
          "git_state_before" => before.fetch("git_state"),
          "git_state_after" => after.fetch("git_state"),
          "database_unchanged" => before.fetch("database_files_sha256") == after.fetch("database_files_sha256"),
          "database_files_before" => before.fetch("database_files"),
          "database_files_after" => after.fetch("database_files"),
          "before" => before,
          "after" => after
        },
        "diagnosis" => {
          "status" => inventory.fetch("status"),
          "mode" => inventory.fetch("mode"),
          "inventory_kind" => inventory.fetch("kind"),
          "inventory_version" => inventory.dig("tool", "version"),
          "input_manifest_sha256" => inventory.fetch("input_manifest_sha256"),
          "denominators" => inventory.fetch("denominators"),
          "safety" => inventory.fetch("safety"),
          "verdict" => verdict,
          "verdict_digest" => verdict_digest,
          "inventory_sha256" => digest_json(inventory),
          "inventory" => inventory
        },
        "network" => {
          "offline_required" => true,
          "offline" => true,
          "guard_installed" => offline_guard_installed?,
          "connections_attempted" => offline_guard_attempts,
          "external_send_attempted" => false,
          "offline_environment" => offline_environment_summary
        }
      }
      report["human_explanation"] = human_explanation_for(report)
      report["limitations"] = [
        "Diagnosis is static read-only inventory from Issue #198, not a runtime proof or full application equivalence claim.",
        "Before/after verification covers every regular file outside .git plus read-only Git HEAD/status state; .git internals are excluded from the content digest.",
        "Network denial uses sanitized environment variables and a Ruby socket hook; OS-level firewall enforcement is outside the process."
      ]
      report
    end

    # ---- Subprocess execution in offline environment ------------------------------------

    def run_process(command, env:, chdir:, timeout:)
      work = Dir.mktmpdir("rf212-process")
      stdout_path = File.join(work, "stdout.log")
      stderr_path = File.join(work, "stderr.log")
      timed_out = false
      exit_status = nil
      spawn_error = nil
      pid = nil
      begin
        pid = Process.spawn(
          env, *command, chdir: chdir, in: File::NULL,
          out: stdout_path, err: stderr_path, unsetenv_others: true
        )
      rescue SystemCallError => error
        spawn_error = "#{error.class}: #{error.message}"
      end
      if pid
        deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + timeout
        loop do
          waited = Process.waitpid2(pid, Process::WNOHANG)
          if waited
            exit_status = waited[1]
            break
          end
          if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
            timed_out = true
            begin
              Process.kill("KILL", pid)
            rescue SystemCallError
              nil
            end
            begin
              Process.waitpid2(pid)
            rescue SystemCallError
              nil
            end
            break
          end
          sleep 0.02
        end
      end
      stdout = File.file?(stdout_path) ? File.binread(stdout_path) : "".b
      stderr = File.file?(stderr_path) ? File.binread(stderr_path) : "".b
      {
        "timed_out" => timed_out,
        "exit_code" => timed_out ? 124 : (exit_status ? exit_status.exitstatus : nil),
        "spawn_error" => spawn_error,
        "stdout" => stdout,
        "stderr" => stderr,
        "stdout_sha256" => sha256_bytes(stdout),
        "stderr_sha256" => sha256_bytes(stderr),
        "stdout_bytes" => stdout.bytesize,
        "stderr_bytes" => stderr.bytesize
      }
    ensure
      FileUtils.rm_rf(work) if work && File.exist?(work)
    end

    def run_package_diagnosis(script:, target_root:, timeout: 60, repository: "neutral_rails_app",
                              revision: nil, offline: true, chdir: nil)
      root = File.expand_path(target_root.to_s)
      lexical = File.expand_path(root)
      before = snapshot_target(lexical)
      work_dir = Dir.mktmpdir("rf212-diagnose-run")
      env = offline_environment(home: work_dir)
      command = [
        RbConfig.ruby, script, "--root", root,
        "--timeout", timeout.to_s, "--repository", repository.to_s, "--format", "json"
      ]
      command += ["--revision", revision.to_s] if revision && !revision.to_s.strip.empty?
      result = run_process(
        command, env: env, chdir: chdir || work_dir, timeout: timeout.to_i + 30
      )
      after = snapshot_target(lexical)
      parsed = nil
      parse_error = nil
      if result["exit_code"] == 0 && !result["stdout"].to_s.strip.empty?
        begin
          parsed = JSON.parse(result["stdout"].to_s.dup.force_encoding("UTF-8"))
        rescue JSON::ParserError => error
          parse_error = "invalid_json_output: #{error.message}"
        end
      elsif result["timed_out"]
        parse_error = "distribution_diagnosis_timeout"
      elsif result["spawn_error"]
        parse_error = "spawn_error: #{result['spawn_error']}"
      else
        parse_error = "distribution_diagnosis_exit_#{result['exit_code']}"
      end
      outer_unchanged = before == after
      status = if result["timed_out"]
                 "timeout"
               elsif result["exit_code"] != 0 || result["spawn_error"]
                 "failed"
               elsif !outer_unchanged
                 "failed"
               elsif parsed.nil? || parse_error
                 "failed"
               elsif parsed["status"] != "passed"
                 "failed"
               else
                 "passed"
               end
      reason = if status == "passed"
                 "distribution_diagnosis_passed_and_target_unchanged"
               elsif result["timed_out"]
                 "distribution_diagnosis_timeout"
               elsif !outer_unchanged
                 "target_changed_during_distribution_diagnosis"
               elsif parse_error
                 parse_error
               elsif parsed && parsed["reason"]
                 parsed["reason"].to_s
               else
                 "distribution_diagnosis_failed"
               end

      report = parsed.is_a?(Hash) ? parsed : {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_212_distributed_diagnosis",
        "issue_id" => ISSUE_ID,
        "work_id" => "OPS4.C2",
        "tool_origin" => "distribution",
        "package_version" => nil
      }
      report["status"] = status
      report["reason"] = reason
      report["human_explanation"] = human_explanation_for(report) if report["target"].is_a?(Hash) && report["diagnosis"].is_a?(Hash)
      report["runner_verification"] = {
        "exit_code" => result["exit_code"],
        "timed_out" => result["timed_out"],
        "spawn_error" => result["spawn_error"],
        "stdout_sha256" => result["stdout_sha256"],
        "stderr_sha256" => result["stderr_sha256"],
        "stdout_bytes" => result["stdout_bytes"],
        "stderr_bytes" => result["stderr_bytes"],
        "stderr_excerpt" => result["stderr"].to_s.dup.force_encoding("UTF-8").scrub[0, 500],
        "target_unchanged_outer" => outer_unchanged,
        "target_file_list_sha256_before" => before.fetch("file_list_sha256"),
        "target_file_list_sha256_after" => after.fetch("file_list_sha256"),
        "target_tree_sha256_before" => before.fetch("tree_sha256"),
        "target_tree_sha256_after" => after.fetch("tree_sha256"),
        "offline" => offline == true,
        "offline_environment" => offline_environment_summary(env),
        "network_connections_attempted" => parsed.is_a?(Hash) ? parsed.dig("network", "connections_attempted") : nil
      }
      report
    ensure
      FileUtils.rm_rf(work_dir) if work_dir && File.exist?(work_dir)
    end

    def active_package_directory(install_root)
      root = File.expand_path(install_root.to_s)
      state = load_state(root, required: true)
      version = state["current_version"]
      raise InvalidInput, "no active installed version" if version.nil?

      [File.join(root, "versions", version), version]
    end

    def record_evidence(install_root:, report:, offline: true)
      root = File.expand_path(install_root.to_s)
      state = load_state(root, required: true)
      version = state["current_version"]
      raise InvalidInput, "no active installed version for evidence" if version.nil?

      sequence = state["evidence"].map { |entry| entry["sequence"].to_i }.max.to_i + 1
      entry = {
        "evidence_id" => "gap212-evidence-#{sequence}",
        "sequence" => sequence,
        "issue_id" => ISSUE_ID,
        "version" => version,
        "release_channel" => RELEASE_CHANNELS.fetch(normalize_version(version)),
        "package_manifest_sha256" => report["package_manifest_sha256"] ||
          state.dig("installed_versions", version, "manifest_sha256"),
        "input_tree_sha256" => report.dig("target", "tree_sha256_before"),
        "input_manifest_sha256" => report.dig("diagnosis", "input_manifest_sha256"),
        "verdict_digest" => report.dig("diagnosis", "verdict_digest"),
        "target_unchanged" => report.dig("target", "unchanged") == true,
        "tool_origin" => report["tool_origin"],
        "offline" => offline == true,
        "status" => "valid",
        "created_at" => now_iso8601
      }
      state["evidence"] << entry
      state["sequence"] = next_sequence!(state)
      write_state(root, state)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_212_evidence_record_report",
        "status" => "recorded",
        "issue_id" => ISSUE_ID,
        "work_id" => "OPS4.C3",
        "evidence" => entry,
        "evidence_summary" => evidence_summary(state)
      }
    end

    # ---- #198 reference comparison and intentional-tamper detection ----------------------

    def load_document_input(input, label)
      case input
      when Hash
        deep_copy(input)
      when String
        unless File.file?(input)
          raise InvalidInput, "missing_file: #{label} not found: #{input}"
        end
        JSON.parse(File.read(input, encoding: "utf-8"))
      else
        raise InvalidInput, "#{label} must be a JSON path or object"
      end
    rescue JSON::ParserError => error
      raise InvalidInput, "invalid_json: #{label}: #{error.message}"
    end

    def extract_verdict(document)
      if document["kind"] == "rails_formal_read_only_inventory"
        verdict = inventory_comparable_verdict(document)
        {
          "verdict" => verdict,
          "verdict_digest" => digest_json(verdict),
          "stored_verdict_digest" => nil,
          "internal_errors" => [],
          "source_kind" => document["kind"],
          "report_status" => document["status"],
          "target_unchanged" => true,
          "tool_origin" => "reference_198_inventory",
          "package_version" => nil
        }
      elsif document["kind"] == "rails_formal_gap_212_distributed_diagnosis"
        diagnosis = document["diagnosis"]
        raise InvalidInput, "diagnosis report is missing diagnosis object" unless diagnosis.is_a?(Hash)

        verdict = diagnosis["verdict"]
        raise InvalidInput, "diagnosis report is missing verdict" unless verdict.is_a?(Hash)

        internal_errors = []
        if diagnosis["verdict_digest"] != digest_json(verdict)
          internal_errors << "verdict_digest_inconsistent_with_stored_verdict"
        end
        if diagnosis["inventory"].is_a?(Hash)
          recomputed = inventory_comparable_verdict(diagnosis["inventory"])
          internal_errors << "stored_verdict_differs_from_embedded_inventory" unless recomputed == verdict
        end
        {
          "verdict" => verdict,
          "verdict_digest" => digest_json(verdict),
          "stored_verdict_digest" => diagnosis["verdict_digest"],
          "internal_errors" => internal_errors,
          "source_kind" => document["kind"],
          "report_status" => document["status"],
          "target_unchanged" => document.dig("target", "unchanged"),
          "tool_origin" => document["tool_origin"],
          "package_version" => document["package_version"]
        }
      else
        raise InvalidInput, "unsupported comparison document kind: #{document['kind'].inspect}"
      end
    end

    def diff_values(reference, candidate, path, differences)
      if reference.is_a?(Hash) && candidate.is_a?(Hash)
        (reference.keys | candidate.keys).sort.each do |key|
          child_path = path.empty? ? key.to_s : "#{path}.#{key}"
          if !reference.key?(key)
            differences << { "path" => child_path, "reference" => "<missing>", "candidate" => candidate[key] }
          elsif !candidate.key?(key)
            differences << { "path" => child_path, "reference" => reference[key], "candidate" => "<missing>" }
          else
            diff_values(reference[key], candidate[key], child_path, differences)
          end
        end
      elsif reference.is_a?(Array) && candidate.is_a?(Array)
        if reference.length != candidate.length
          differences << { "path" => path, "reference" => reference.length, "candidate" => candidate.length }
        end
        [reference.length, candidate.length].min.times do |index|
          diff_values(reference[index], candidate[index], "#{path}[#{index}]", differences)
        end
      elsif reference != candidate
        differences << { "path" => path, "reference" => reference, "candidate" => candidate }
      end
      differences
    end

    def compare_diagnoses(reference, candidate)
      reference_document = load_document_input(reference, "reference")
      candidate_document = load_document_input(candidate, "candidate")
      reference_info = extract_verdict(reference_document)
      candidate_info = extract_verdict(candidate_document)

      differences = []
      diff_values(reference_info["verdict"], candidate_info["verdict"], "verdict", differences)
      candidate_info["internal_errors"].each do |error|
        differences << { "path" => "candidate_internal", "reference" => "consistent", "candidate" => error }
      end
      if candidate_document["kind"] == "rails_formal_gap_212_distributed_diagnosis"
        if candidate_document["status"] != "passed"
          differences << {
            "path" => "candidate.status", "reference" => "passed",
            "candidate" => candidate_document["status"]
          }
        end
        if candidate_info["target_unchanged"] != true
          differences << {
            "path" => "candidate.target.unchanged", "reference" => true,
            "candidate" => candidate_info["target_unchanged"]
          }
        end
      end
      if reference_document["kind"] == "rails_formal_gap_212_distributed_diagnosis" &&
         reference_document["status"] != "passed"
        differences << {
          "path" => "reference.status", "reference" => reference_document["status"],
          "candidate" => "passed"
        }
      end
      if reference_info["stored_verdict_digest"] &&
         reference_info["stored_verdict_digest"] != reference_info["verdict_digest"]
        differences << {
          "path" => "reference.verdict_digest", "reference" => reference_info["verdict_digest"],
          "candidate" => reference_info["stored_verdict_digest"]
        }
      end

      status = differences.empty? ? "matched" : "mismatched"
      explanation = if status == "matched"
                      "The distribution diagnosis verdict matches the #198 ReadOnlyInventory reference for the same target input. " \
                        "Execution metadata (tool origin, package version, package manifest digest, timestamps, and host paths) " \
                        "is excluded from the verdict comparison; verdict_digest=#{candidate_info['verdict_digest']}."
                    else
                      first = differences.first(6).map do |difference|
                        "#{difference['path']} (reference=#{difference['reference'].inspect}, candidate=#{difference['candidate'].inspect})"
                      end.join("; ")
                      "The distribution diagnosis verdict differs from the #198 reference in #{differences.length} field(s): #{first}. " \
                        "A changed target input, tampered package output, or tampered evidence is never treated as a match."
                    end
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_212_verdict_comparison",
        "issue_id" => ISSUE_ID,
        "work_id" => "OPS4.C4",
        "status" => status,
        "reason" => status == "matched" ? "verdicts_match" : "verdicts_differ",
        "explanation" => explanation,
        "reference_kind" => reference_info["source_kind"],
        "candidate_kind" => candidate_info["source_kind"],
        "reference_tool_origin" => reference_info["tool_origin"],
        "candidate_tool_origin" => candidate_info["tool_origin"],
        "candidate_package_version" => candidate_info["package_version"],
        "reference_verdict_digest" => reference_info["verdict_digest"],
        "candidate_verdict_digest" => candidate_info["verdict_digest"],
        "difference_count" => differences.length,
        "differences" => differences.first(100),
        "excluded_metadata_fields" => %w[
          tool_origin package_version package_manifest_sha256 timeout_seconds target.before target.after
          diagnosis.inventory_sha256 runner_verification
        ],
        "publication_or_upload_performed" => false
      }
    end

    # ---- Executable Japanese/English document verification ------------------------------

    def extract_doc_commands(text)
      commands = []
      inside = false
      text.each_line do |raw_line|
        line = raw_line.sub(/\r?\n\z/, "")
        if !inside && line.strip == "```rf212-commands"
          inside = true
          next
        elsif inside && line.strip == "```"
          inside = false
          next
        end
        next unless inside

        stripped = line.strip
        next if stripped.empty? || stripped.start_with?("#")

        expected_exit = 0
        if (match = /\s+#\s*expect_exit=(\d+)\s*\z/.match(stripped))
          expected_exit = match[1].to_i
          stripped = stripped[0...match.begin(0)].strip
        end
        commands << { "line" => stripped, "expected_exit" => expected_exit }
      end
      commands
    end

    def run_doc_command(entry, work_dir:, target_dir:, root:)
      work_forward = normalize_relative_path(work_dir)
      target_forward = normalize_relative_path(target_dir)
      expanded = entry.fetch("line")
                       .gsub("$WORK", work_forward)
                       .gsub("$TARGET", target_forward)
      argv = Shellwords.split(expanded)
      raise InvalidInput, "empty documented command" if argv.empty?

      argv[0] = RbConfig.ruby if argv[0] == "ruby"
      env = offline_environment(home: work_dir)
      out, err, status = Open3.capture3(env, *argv, chdir: root)
      actual_exit = status.exitstatus
      expected_exit = entry.fetch("expected_exit")
      {
        "command" => entry.fetch("line"),
        "expected_exit" => expected_exit,
        "exit_code" => actual_exit,
        "status" => actual_exit == expected_exit ? "passed" : "failed",
        "stdout_sha256" => sha256_bytes(out),
        "stderr_sha256" => sha256_bytes(err),
        "stdout_excerpt" => out.to_s[0, 300],
        "stderr_excerpt" => err.to_s[0, 500]
      }
    rescue StandardError => error
      {
        "command" => entry["line"],
        "expected_exit" => entry["expected_exit"],
        "exit_code" => nil,
        "status" => "failed",
        "error" => "#{error.class}: #{error.message}"
      }
    end

    def verify_docs(root: REPOSITORY_ROOT, target_root:, work_root: nil)
      root_path = File.expand_path(root.to_s)
      target_path = File.expand_path(target_root.to_s)
      raise InvalidInput, "target checkout does not exist: #{target_path}" unless File.directory?(target_path)
      raise InvalidInput, "target root must not be a symlink" if File.lstat(target_path).symlink?

      work_base = work_root ? File.expand_path(work_root.to_s) : Dir.mktmpdir("rf212-docs")
      FileUtils.mkdir_p(work_base)
      required_subcommands = %w[build verify install verify-install diagnose-dev diagnose upgrade rollback compare]
      required_keywords = {
        "JA" => %w[対応OS Ruby 依存 容量 同梱 ネットワーク遮断 読み取り専用 バージョンアップ ロールバック 破損 復旧 改ざん],
        "EN" => %w[Supported OS Ruby Dependencies Disk Offline Read-only Upgrade Rollback Corrupt Recovery Tamper]
      }
      documents = {}
      failures = []

      DOC_PATHS.each do |label, relative|
        doc_path = File.join(root_path, relative)
        unless File.file?(doc_path)
          documents[label] = { "path" => relative, "status" => "failed", "reason" => "missing_document" }
          failures << "#{label}: missing #{relative}"
          next
        end
        text = File.read(doc_path, encoding: "utf-8")
        entries = extract_doc_commands(text)
        missing_subcommands = required_subcommands.reject do |subcommand|
          entries.any? { |entry| entry.fetch("line").include?("gap_212_distribution.rb #{subcommand}") }
        end
        missing_keywords = Array(required_keywords[label]).reject { |keyword| text.include?(keyword) }
        doc_work = File.join(work_base, label.downcase)
        FileUtils.mkdir_p(doc_work)
        results = entries.map do |entry|
          run_doc_command(entry, work_dir: doc_work, target_dir: target_path, root: root_path)
        end
        if entries.empty?
          failures << "#{label}: no executable rf212-commands block"
        end
        missing_subcommands.each { |sub| failures << "#{label}: missing documented subcommand #{sub}" }
        missing_keywords.each { |keyword| failures << "#{label}: missing required topic #{keyword}" }
        failed_commands = results.reject { |row| row["status"] == "passed" }
        failed_commands.each do |row|
          failures << "#{label}: command failed (exit #{row['exit_code'].inspect}, expected #{row['expected_exit']}): #{row['command']}"
        end
        documents[label] = {
          "path" => relative,
          "sha256" => sha256_file(doc_path),
          "status" => if entries.empty? || !missing_subcommands.empty? || !missing_keywords.empty? || !failed_commands.empty?
                        "failed"
                      else
                        "verified"
                      end,
          "command_count" => results.length,
          "missing_subcommands" => missing_subcommands,
          "missing_keywords" => missing_keywords,
          "commands" => results
        }
      end

      status = failures.empty? ? "verified" : "rejected"
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_212_docs_verification",
        "issue_id" => ISSUE_ID,
        "work_id" => "OPS4.C3",
        "status" => status,
        "reason" => status == "verified" ? "all documented JA/EN commands executed with expected exit codes" : failures.first,
        "failures" => failures,
        "documents" => documents,
        "total_commands" => documents.values.sum { |entry| entry["command_count"].to_i },
        "executed_in_offline_environment" => true,
        "target_unchanged" => true
      }
    ensure
      FileUtils.rm_rf(work_base) if !work_root && work_base && File.exist?(work_base)
    end

    def render_text_diagnosis(report)
      lines = []
      lines << "status: #{report['status']}"
      lines << "reason: #{report['reason']}"
      lines << "tool_origin: #{report['tool_origin']} package_version: #{report['package_version'] || 'development'}"
      if report["target"].is_a?(Hash)
        target = report["target"]
        lines << "target: repository=#{target['repository_label']} files=#{target['file_count']} " \
                 "unchanged=#{target['unchanged']}"
        lines << "read_only: files_sha256_unchanged=#{target['files_sha256_unchanged']} " \
                 "file_list_unchanged=#{target['file_list_unchanged']} " \
                 "git_state_unchanged=#{target['git_state_unchanged']} " \
                 "database_unchanged=#{target['database_unchanged']}"
        lines << "tree_sha256: before=#{target['tree_sha256_before']} after=#{target['tree_sha256_after']}"
      end
      if report["diagnosis"].is_a?(Hash)
        diagnosis = report["diagnosis"]
        lines << "diagnosis: mode=#{diagnosis['mode']} status=#{diagnosis['status']} " \
                 "input_manifest_sha256=#{diagnosis['input_manifest_sha256']} " \
                 "verdict_digest=#{diagnosis['verdict_digest']}"
        lines << "denominators: #{diagnosis.dig('denominators', 'display')}"
      end
      if report["network"].is_a?(Hash)
        network = report["network"]
        lines << "network: offline=#{network['offline']} guard_installed=#{network['guard_installed']} " \
                 "connections_attempted=#{network['connections_attempted']}"
      end
      lines << "human_explanation:"
      lines << report["human_explanation"].to_s
      lines.join("\n")
    end

    # ---- Bundled CLI entrypoint and dev CLI helpers -------------------------------------

    def bundled_cli(argv, package_manifest:, package_root:)
      install_offline_guard!
      args = argv.dup
      if args.include?("-h") || args.include?("--help")
        puts "Usage: ruby payload/bin/rails_formal_diagnose.rb --root CHECKOUT [options]"
        puts "  --root PATH          External neutral Rails checkout to diagnose"
        puts "  --repository NAME    Neutral repository label"
        puts "  --timeout SECONDS    Static read-only scan timeout (default: 60)"
        puts "  --revision SHA       Require checkout HEAD to equal SHA"
        puts "  --format json|text   Output format (default: json)"
        puts "  --output PATH        Write JSON report outside the target checkout"
        return 0
      end
      options = {
        root: Dir.pwd, repository: nil, timeout: 60, revision: nil,
        format: "json", output: nil
      }
      parser = OptionParser.new do |opts|
        opts.on("--root PATH") { |value| options[:root] = value }
        opts.on("--repository NAME") { |value| options[:repository] = value }
        opts.on("--timeout SECONDS", Integer) { |value| options[:timeout] = value }
        opts.on("--revision SHA") { |value| options[:revision] = value }
        opts.on("--format NAME") { |value| options[:format] = value }
        opts.on("--output PATH") { |value| options[:output] = value }
      end
      parser.parse!(args)
      raise InvalidInput, "unexpected arguments: #{args.join(' ')}" unless args.empty?
      raise InvalidInput, "unknown format #{options[:format].inspect}" unless %w[json text].include?(options[:format])

      root = File.expand_path(options.fetch(:root))
      if options[:output]
        output = File.expand_path(options.fetch(:output))
        if inside_directory?(output, root)
          raise InvalidInput, "output path must be outside the target checkout so the target remains read-only"
        end
      end

      verification = verify_package(package_root)
      unless verification["status"] == "verified"
        puts JSON.pretty_generate(
          "schema_version" => SCHEMA_VERSION,
          "kind" => "rails_formal_gap_212_distributed_diagnosis",
          "issue_id" => ISSUE_ID,
          "status" => "failed",
          "reason" => "package_verification_failed: #{verification['reason']}",
          "detail" => verification["detail"]
        )
        return 1
      end

      manifest_path = File.join(package_root, "manifest.json")
      manifest_sha = sha256_file(manifest_path)
      report = diagnose_project(
        root: root, repository: options[:repository], timeout: options.fetch(:timeout),
        revision: options[:revision], package_version: normalize_version(package_manifest.dig("package", "version")),
        package_manifest_sha256: manifest_sha, tool_origin: "distribution"
      )
      if options[:output]
        write_json_atomic(options.fetch(:output), report)
      end
      if options.fetch(:format) == "text"
        puts render_text_diagnosis(report)
      else
        puts JSON.pretty_generate(report)
      end
      report["status"] == "passed" ? 0 : 1
    rescue OptionParser::ParseError, InvalidInput, RailsFormal::ReadOnlyInventory::InvalidInput => error
      warn "rails_formal_diagnose: #{error.message}"
      2
    rescue RailsFormal::ReadOnlyInventory::PolicyViolation => error
      warn JSON.pretty_generate(
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_212_distributed_diagnosis",
        "issue_id" => ISSUE_ID,
        "status" => "rejected",
        "mode" => "static_read_only",
        "violations" => [error.to_h]
      )
      3
    rescue Timeout::Error
      warn "rails_formal_diagnose: static diagnosis timed out"
      124
    end
  end
end
