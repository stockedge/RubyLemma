# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "rbconfig"

module RailsFormal
  module RuntimeSourceManifest
    TRACKED_PATTERNS = [
      "app/**/*.{rb,rbs,json,jsonl,yml,yaml,erb,html,js,jsx,ts,tsx,css,scss,sass,coffee,csv,xml,sql}",
      "config/**/*",
      "db/**/*.{rb,sql,json,jsonl,yml,yaml,csv,xml}",
      "lib/**/*.{rb,rbs,json,jsonl,yml,yaml,erb,html,js,jsx,ts,tsx,css,scss,sass,coffee,csv,xml,sql}",
      "rails_formal*_probes.json"
    ].freeze

    def self.application_files(root)
      tracked = %w[Gemfile Gemfile.lock] + Dir.glob(TRACKED_PATTERNS, base: root)
      tracked.uniq.sort.select { |relative| File.file?(File.join(root, relative)) }
    end

    def self.build(root, before_read: nil)
      initial_paths = application_files(root)
      manifest = initial_paths.filter_map do |relative|
        absolute = File.join(root, relative)

        File.open(absolute, "rb") do |file|
          before = file.stat
          before_read&.call(relative, absolute, file)
          bytes = file.read
          after = file.stat
          current_path = File.stat(absolute)
          stable_stats = %i[dev ino size mtime ctime].all? do |field|
            before.public_send(field) == after.public_send(field)
          end
          same_path = current_path.ino == before.ino &&
                      (Gem.win_platform? ? before.ino != 0 : current_path.dev == before.dev)
          unless stable_stats && same_path && bytes.bytesize == after.size
            raise ArgumentError, "runtime source changed while building manifest: #{relative}"
          end

          { "path" => relative, "sha256" => Digest::SHA256.hexdigest(bytes), "bytes" => bytes.bytesize }
        end
      end
      unless initial_paths == application_files(root)
        raise ArgumentError, "runtime source inventory changed while building manifest"
      end

      manifest
    end

    # Recheck an existing replay report against the current workspace. This validates
    # provenance freshness only; it does not authenticate the report or rerun probes.
    def self.verify_report(report, root:, replay_tool:, replay_library:)
      errors = []
      unless report.is_a?(Hash)
        return { "status" => "invalid", "errors" => ["replay report must be an object"],
                 "evidence_scope" => "source_and_toolchain_provenance_only" }
      end
      provenance = report["runtime_evidence_provenance"]
      unless provenance.is_a?(Hash)
        return { "status" => "invalid", "errors" => ["runtime evidence provenance is missing"],
                 "evidence_scope" => "source_and_toolchain_provenance_only" }
      end

      unless report["kind"] == "active_record_application_replay"
        errors << "replay report kind is unsupported"
      end
      unless %w[matched_on_probes incomplete].include?(report["status"])
        errors << "replay report status is malformed"
      end
      unless %w[matched_on_probes incomplete].include?(report["application_verification"])
        errors << "application verification status is malformed"
      end
      if report["application_verification"] == "matched_on_probes" && report["status"] != "matched_on_probes"
        errors << "application verification status contradicts replay status"
      end

      manifest = provenance["application_source_manifest"]
      manifest_digest = provenance["application_source_manifest_sha256"]
      unless manifest.is_a?(Array) && manifest_digest.is_a?(String) && manifest_digest.match?(/\A[0-9a-f]{64}\z/)
        errors << "application source manifest or digest is malformed"
      else
        unless Digest::SHA256.hexdigest(JSON.generate(manifest)) == manifest_digest
          errors << "application source manifest digest mismatch"
        end
        begin
          errors << "application source manifest differs from current workspace" unless manifest == build(root)
        rescue ArgumentError, SystemCallError => error
          errors << "current application source manifest unavailable: #{error.class}"
        end
      end

      report_digest = provenance["replay_report_payload_sha256"]
      if !report_digest.is_a?(String) || !report_digest.match?(/\A[0-9a-f]{64}\z/)
        errors << "replay report payload digest is missing or malformed"
      elsif report_payload_sha256(report) != report_digest
        errors << "replay report payload digest mismatch"
      end

      expected_scope = ["Gemfile", "Gemfile.lock"] + TRACKED_PATTERNS
      errors << "tracked source scope mismatch" unless provenance["tracked_source_scope"] == expected_scope
      [["replay_tool_sha256", replay_tool], ["replay_library_sha256", replay_library]].each do |key, path|
        recorded = provenance[key]
        unless recorded.is_a?(String) && recorded.match?(/\A[0-9a-f]{64}\z/) && File.file?(path) &&
            Digest::SHA256.file(path).hexdigest == recorded
          errors << "#{key} mismatch"
        end
      end

      lockfile = File.join(root, "Gemfile.lock")
      lock_present = File.file?(lockfile)
      errors << "Gemfile.lock presence mismatch" unless provenance["gemfile_lock_present"] == lock_present
      if lock_present
        lock_digest = Digest::SHA256.file(lockfile).hexdigest
        errors << "Gemfile.lock digest mismatch" unless provenance["gemfile_lock_sha256"] == lock_digest
        errors << "toolchain reproducibility status mismatch" unless provenance["toolchain_reproducibility"] == "lockfile_bound"
      else
        errors << "toolchain reproducibility status mismatch" unless provenance["toolchain_reproducibility"] == "unknown_without_lockfile"
      end

      recorded_dependencies = provenance["runtime_dependency_manifest"]
      current_dependencies = dependency_manifest(root)
      unless recorded_dependencies.is_a?(Hash) && recorded_dependencies == current_dependencies
        errors << "runtime dependency manifest differs from current bundle"
      end
      unless current_dependencies["status"] == "bound"
        errors << "runtime dependency manifest is not bound to a complete bundle"
      end

      { "status" => errors.empty? ? "provenance_verified" : "provenance_stale", "errors" => errors,
        "evidence_scope" => "source_and_toolchain_provenance_only",
        "replay_status" => report["status"], "application_verification" => report["application_verification"] }
    end

    # Digest the complete report while excluding the digest field itself. This
    # detects accidental or partial edits; it is not a signature or attestation.
    def self.report_payload_sha256(report)
      return nil unless report.is_a?(Hash)

      payload = canonicalize(report)
      provenance = payload["runtime_evidence_provenance"]
      return nil unless provenance.is_a?(Hash)

      provenance.delete("replay_report_payload_sha256")
      Digest::SHA256.hexdigest(JSON.generate(payload))
    end

    def self.canonicalize(value)
      case value
      when Hash
        value.keys.sort_by(&:to_s).to_h { |key| [key.to_s, canonicalize(value.fetch(key))] }
      when Array
        value.map { |entry| canonicalize(entry) }
      else
        value
      end
    end
    private_class_method :canonicalize

    def self.dependency_manifest(root)
      lockfile = File.join(root, "Gemfile.lock")
      return { "status" => "unknown_without_lockfile", "gems" => [] } unless File.file?(lockfile)

      bundle_root = File.realpath(root)
      script = <<~'RUBY'
        require "rails_formal/runtime_source_manifest"
        result = RailsFormal::RuntimeSourceManifest.send(:dependency_manifest_current, ENV.fetch("RAILS_FORMAL_BUNDLE_ROOT"))
        puts JSON.generate(result)
      RUBY
      library_root = File.expand_path("..", __dir__)
      stdout, _stderr, status = Open3.capture3(
        { "BUNDLE_GEMFILE" => File.join(bundle_root, "Gemfile"),
          "RAILS_FORMAL_BUNDLE_ROOT" => bundle_root },
        RbConfig.ruby, "-rbundler/setup", "-I", library_root, "-e", script
      )
      return { "status" => "unknown_dependency_manifest", "gems" => [], "error_class" => "BundlerSetupFailed" } unless status.success?

      JSON.parse(stdout)
    rescue StandardError => error
      { "status" => "unknown_dependency_manifest", "gems" => [], "error_class" => error.class.name }
    end

    def self.dependency_manifest_current(root)
      require "bundler"
      Bundler.setup
      gems = Bundler.load.specs.sort_by(&:full_name).map do |spec|
        files = tracked_files(spec.full_gem_path, ["lib/**/*", "ext/**/*", "bin/**/*"])
        entries = files.map do |relative|
          absolute = File.join(spec.full_gem_path, relative)
          File.open(absolute, "rb") do |file|
            before = file.stat
            bytes = file.read
            after = file.stat
            current_path = File.stat(absolute)
            stable_stats = %i[dev ino size mtime ctime].all? do |field|
              before.public_send(field) == after.public_send(field)
            end
            same_path = current_path.ino == before.ino &&
                        (Gem.win_platform? ? before.ino != 0 : current_path.dev == before.dev)
            unless stable_stats && same_path && bytes.bytesize == after.size
              raise ArgumentError, "runtime dependency changed while building manifest: #{spec.full_name}/#{relative}"
            end

            { "path" => relative, "sha256" => Digest::SHA256.hexdigest(bytes), "bytes" => bytes.bytesize }
          end
        end
        unless files == tracked_files(spec.full_gem_path, ["lib/**/*", "ext/**/*", "bin/**/*"])
          raise ArgumentError, "runtime dependency inventory changed while building manifest: #{spec.full_name}"
        end

        { "name" => spec.name, "version" => spec.version.to_s, "platform" => spec.platform.to_s,
          "file_count" => entries.length, "bytes" => entries.sum { |entry| entry.fetch("bytes") },
          "runtime_tree_sha256" => Digest::SHA256.hexdigest(JSON.generate(entries)) }
      end
      { "status" => gems.empty? ? "unknown_empty_bundle" : "bound", "gems" => gems }
    rescue StandardError => error
      { "status" => "unknown_dependency_manifest", "gems" => [], "error_class" => error.class.name }
    end
    private_class_method :dependency_manifest_current

    def self.tracked_files(root, patterns = TRACKED_PATTERNS)
      tracked = patterns.flat_map { |pattern| Dir.glob(pattern, base: root) }
      tracked.uniq.sort.select { |relative| File.file?(File.join(root, relative)) }
    end
  end
end
