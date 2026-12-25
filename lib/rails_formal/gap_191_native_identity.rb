# frozen_string_literal: true

require "digest"
begin
  require "digest/sha2"
rescue LoadError
  # Digest::SHA256 may be provided by a different digest implementation.
end
require "json"
require "open3"
require "rbconfig"
require "timeout"

module RailsFormal
  # Issue #191 appended GAP.191 acceptance conditions:
  # real Ruby process native-extension binary identity and TCB boundary.
  #
  # This module observes native extensions actually loaded by a real Ruby
  # process (.so/.dll/.bundle/.dylib), records their loaded path, SHA-256 digest,
  # ABI/Ruby API version, and Gem metadata, and verifies that a build/locked
  # expectation and the actually loaded binary are identical.
  #
  # Identity verification is NOT a proof of native safety. C/Rust code inside
  # the extension remains inside the explicit external TCB outside the Lean
  # kernel. Static analysis of Ruby source alone cannot establish native gem
  # safety.
  module Gap191NativeIdentity
    SCHEMA_VERSION = 1
    ISSUE_ID = 191
    WORK_IDS = %w[GAP.191.1 GAP.191.2].freeze
    LOCK_KIND = "rails_formal_gap_191_native_lock"
    OBSERVATION_KIND = "rails_formal_gap_191_native_observation"
    VERIFICATION_KIND = "rails_formal_gap_191_native_identity_verification"
    TCB_KIND = "rails_formal_gap_191_native_tcb_boundary"

    NATIVE_EXTENSIONS = %w[.so .dll .bundle .dylib].freeze
    HASH_PATTERN = /\A[0-9a-f]{64}\z/
    REQUIRED_ABI_KEYS = %w[
      ruby_version ruby_api_version ruby_engine ruby_platform arch host_os dlext
    ].freeze

    class InvalidInput < ArgumentError; end
    class MissingFile < StandardError; end

    module_function

    # ---- Generic helpers ---------------------------------------------------

    def normalize_path(path)
      text = path.to_s
      return "" if text.empty?

      File.expand_path(text).tr("\\", "/")
    rescue StandardError
      text.tr("\\", "/")
    end

    def windows_platform?
      RbConfig::CONFIG["host_os"].to_s.match?(/mswin|mingw|cygwin/i) ||
        RUBY_PLATFORM.to_s.match?(/mswin|mingw|cygwin/i)
    end

    def path_compare_key(path)
      normalized = normalize_path(path)
      windows_platform? ? normalized.downcase : normalized
    end

    def same_path?(left, right)
      path_compare_key(left) == path_compare_key(right)
    end

    def path_under?(child, parent)
      child_key = path_compare_key(child)
      parent_key = path_compare_key(parent)
      return false if child_key.empty? || parent_key.empty?

      child_key == parent_key || child_key.start_with?("#{parent_key}/")
    end

    def deep_sort(value)
      case value
      when Hash
        value.each_with_object({}) do |(key, item), accumulator|
          accumulator[key.to_s] = deep_sort(item)
        end.sort.to_h
      when Array
        value.map { |item| deep_sort(item) }
      else
        value
      end
    end

    def canonical_json(value)
      JSON.generate(deep_sort(value))
    end

    def sha256_hex(value)
      Digest::SHA256.hexdigest(value.to_s)
    end

    def sha256_file(path)
      normalized = normalize_path(path)
      return nil unless File.file?(normalized)

      Digest::SHA256.file(normalized).hexdigest
    rescue StandardError
      nil
    end

    def load_json_file(path, label = "json")
      absolute = File.expand_path(path.to_s)
      raise MissingFile, "missing_file: #{label} #{path}" unless File.file?(absolute)

      JSON.parse(File.read(absolute, encoding: "utf-8"))
    rescue JSON::ParserError => error
      raise InvalidInput, "#{label} is not valid JSON: #{error.message}"
    end

    # ---- Native binary / ABI / Gem metadata observation --------------------

    def native_extension_path?(path)
      NATIVE_EXTENSIONS.include?(File.extname(path.to_s).downcase)
    end

    def native_binary_type(extension)
      case extension.to_s.downcase
      when ".so" then "shared_library_so"
      when ".dll" then "windows_dll"
      when ".bundle" then "macho_bundle"
      when ".dylib" then "macho_dylib"
      else "unknown_native_extension"
      end
    end

    def runtime_abi
      config = RbConfig::CONFIG
      ruby_version = defined?(RUBY_VERSION) ? RUBY_VERSION.to_s : config["ruby_version"].to_s
      api_version = if defined?(RUBY_API_VERSION)
                      RUBY_API_VERSION.to_s
                    else
                      config["ruby_version"].to_s
                    end
      unless api_version.match?(/\A\d+\.\d+\.\d+\z/)
        api_version = "#{ruby_version.split('.').first(2).join('.')}.0"
      end

      {
        "ruby_version" => ruby_version,
        "ruby_api_version" => api_version,
        "ruby_engine" => defined?(RUBY_ENGINE) ? RUBY_ENGINE.to_s : "ruby",
        "ruby_patchlevel" => defined?(RUBY_PATCHLEVEL) ? RUBY_PATCHLEVEL : nil,
        "ruby_platform" => RUBY_PLATFORM.to_s,
        "arch" => config["arch"].to_s,
        "host_os" => config["host_os"].to_s,
        "host_cpu" => config["host_cpu"].to_s,
        "dlext" => config["DLEXT"].to_s,
        "soext" => config["SOEXT"].to_s,
        "enable_shared" => config["ENABLE_SHARED"].to_s,
        "cc" => config["CC"].to_s,
        "configure_args" => config["configure_args"].to_s,
        "prefix" => normalize_path(config["prefix"].to_s),
        "rubyhdrdir" => normalize_path(config["rubyhdrdir"].to_s),
        "rubyarchhdrdir" => normalize_path(config["rubyarchhdrdir"].to_s)
      }
    end

    def path_api_version_candidates(path)
      normalized = normalize_path(path)
      normalized.split("/").select { |segment| segment.match?(/\A\d+\.\d+\.\d+\z/) }
    end

    def path_api_version(path, runtime = nil)
      candidates = path_api_version_candidates(path)
      return nil if candidates.empty?

      if runtime.is_a?(Hash)
        api_version = runtime["ruby_api_version"].to_s
        ruby_version = runtime["ruby_version"].to_s
        return api_version if !api_version.empty? && candidates.include?(api_version)
        return ruby_version if !ruby_version.empty? && candidates.include?(ruby_version)
      end
      candidates.last
    end

    def logical_names_for_path(path)
      normalized = normalize_path(path)
      names = []
      Array($LOAD_PATH).each do |load_path_entry|
        base = normalize_path(load_path_entry)
        next if base.empty?
        next unless path_under?(normalized, base)

        prefix = base.end_with?("/") ? base : "#{base}/"
        next if normalized.length < prefix.length

        relative = normalized[prefix.length..].to_s
        next if relative.empty?

        extension = File.extname(relative)
        logical = extension.empty? ? relative : relative[0...-extension.length]
        names << logical unless logical.empty?
      end
      names.uniq.sort_by { |name| [-name.length, name] }
    end

    def safe_spec_value
      yield
    rescue StandardError
      nil
    end

    def classify_extension_build(extensions, metadata, full_gem_path)
      normalized_extensions = Array(extensions).map { |item| item.to_s.tr("\\", "/").downcase }
      metadata_keys = metadata.is_a?(Hash) ? metadata.keys.map(&:to_s) : []
      rust_metadata_keys = metadata_keys.select do |key|
        lowered = key.downcase
        lowered.include?("rust") || lowered.include?("cargo") || lowered.include?("rb_sys")
      end
      cargo_in_extensions = normalized_extensions.any? do |item|
        item.end_with?("cargo.toml") || item.include?("cargo") || item.include?("rust")
      end
      cargo_at_root = !full_gem_path.to_s.empty? && File.file?(File.join(full_gem_path, "Cargo.toml"))
      extconf_present = normalized_extensions.any? { |item| item.end_with?("extconf.rb") }
      rakefile_present = normalized_extensions.any? { |item| item.end_with?("rakefile") }

      kind = if cargo_in_extensions || cargo_at_root || !rust_metadata_keys.empty?
               "rust_native_extension_build_metadata_hint"
             elsif extconf_present
               "extconf_native_extension"
             elsif normalized_extensions.empty?
               "prebuilt_or_stdlib_native_extension"
             elsif rakefile_present
               "rakefile_built_native_extension"
             else
               "other_native_extension"
             end

      observations = {
        "extensions" => Array(extensions).map(&:to_s),
        "extconf_present" => extconf_present,
        "rakefile_present" => rakefile_present,
        "cargo_toml_in_extensions" => cargo_in_extensions,
        "cargo_toml_in_gem_root" => cargo_at_root,
        "rust_related_metadata_keys" => rust_metadata_keys.sort
      }
      { "kind" => kind, "observations" => observations }
    end

    def gem_metadata_for_path(path)
      return nil unless defined?(::Gem) && ::Gem.respond_to?(:loaded_specs)

      normalized_path = normalize_path(path)
      candidate_names = logical_names_for_path(normalized_path)
      specs = ::Gem.loaded_specs.values.compact
      matched = []
      specs.each do |spec|
        full_gem_path = safe_spec_value { spec.full_gem_path.to_s }.to_s
        extension_dir = safe_spec_value do
          spec.respond_to?(:extension_dir) ? spec.extension_dir.to_s : ""
        end.to_s
        require_paths = safe_spec_value do
          Array(spec.respond_to?(:full_require_paths) ? spec.full_require_paths : []).map(&:to_s)
        end || []
        score = nil
        if !full_gem_path.empty? && path_under?(path, full_gem_path)
          score = full_gem_path.length + 300
        end
        if !extension_dir.empty? && path_under?(path, extension_dir)
          score = [score.to_i, extension_dir.length + 500].max
        end
        spec_name = spec.name.to_s
        name_match = candidate_names.any? do |candidate|
          candidate == spec_name || candidate.start_with?("#{spec_name}/")
        end || File.basename(normalized_path).to_s.downcase.include?(spec_name.downcase)
        require_paths.each do |require_path|
          normalized_require_path = normalize_path(require_path)
          next if normalized_require_path.empty?
          next unless path_under?(normalized_path, normalized_require_path)
          next unless name_match

          score = [score.to_i, normalized_require_path.length + 100].max
        end
        if name_match && score.nil?
          score = 50
        end
        matched << [score, spec] if score
      end
      return nil if matched.empty?

      selected_spec = matched.max_by { |pair| [pair[0], pair[1].name.to_s.length] }.last
      full_gem_path = normalize_path(safe_spec_value { selected_spec.full_gem_path.to_s }.to_s)
      extension_dir = normalize_path(safe_spec_value do
        selected_spec.respond_to?(:extension_dir) ? selected_spec.extension_dir.to_s : ""
      end.to_s)
      extensions = safe_spec_value do
        Array(selected_spec.respond_to?(:extensions) ? selected_spec.extensions : []).map(&:to_s)
      end || []
      raw_metadata = safe_spec_value do
        if selected_spec.respond_to?(:metadata) && selected_spec.metadata.is_a?(Hash)
          selected_spec.metadata.each_with_object({}) do |(key, value), accumulator|
            accumulator[key.to_s] = value.to_s
          end
        else
          {}
        end
      end || {}
      build_classification = classify_extension_build(extensions, raw_metadata, full_gem_path)

      {
        "name" => selected_spec.name.to_s,
        "version" => selected_spec.version.to_s,
        "platform" => safe_spec_value { selected_spec.platform.to_s }.to_s,
        "full_gem_path" => full_gem_path,
        "extension_dir" => extension_dir,
        "extensions" => extensions,
        "metadata" => raw_metadata,
        "metadata_digest" => sha256_hex(canonical_json(raw_metadata)),
        "extension_build_kind" => build_classification["kind"],
        "build_system_observations" => build_classification["observations"],
        "metadata_status" => "observed_from_gem_loaded_specs_not_native_code_proof"
      }
    end

    def binary_abi(path, runtime)
      api_version_from_path = path_api_version(path, runtime)
      runtime_api_version = runtime["ruby_api_version"].to_s
      runtime_ruby_version = runtime["ruby_version"].to_s
      matches_runtime = if api_version_from_path.nil?
                          nil
                        else
                          api_version_from_path == runtime_api_version ||
                            api_version_from_path == runtime_ruby_version
                        end
      {
        "ruby_version" => runtime["ruby_version"],
        "ruby_api_version" => runtime["ruby_api_version"],
        "ruby_engine" => runtime["ruby_engine"],
        "host_os" => runtime["host_os"],
        "ruby_platform" => runtime["ruby_platform"],
        "arch" => runtime["arch"],
        "dlext" => runtime["dlext"],
        "path_version_candidates" => path_api_version_candidates(path),
        "path_api_version" => api_version_from_path,
        "path_matches_ruby_api_version" => matches_runtime
      }
    end

    def inspect_binary(path, runtime)
      normalized = normalize_path(path)
      exists = File.file?(normalized)
      extension = File.extname(normalized).downcase
      logical_names = logical_names_for_path(normalized)
      basename = File.basename(normalized)
      stem = File.basename(normalized, extension)
      {
        "path" => normalized,
        "basename" => basename,
        "extension" => extension,
        "native_binary_type" => native_binary_type(extension),
        "sha256" => exists ? sha256_file(normalized) : nil,
        "size" => exists ? File.size(normalized) : nil,
        "exists" => exists,
        "logical_names" => logical_names,
        "feature_identifier" => logical_names.first || stem,
        "candidate_init_symbol" => "Init_#{stem.gsub(/[^A-Za-z0-9_]/, '_')}",
        "gem" => gem_metadata_for_path(normalized),
        "abi" => binary_abi(normalized, runtime)
      }
    rescue StandardError
      {
        "path" => normalized.to_s,
        "basename" => File.basename(normalized.to_s),
        "extension" => File.extname(normalized.to_s).downcase,
        "native_binary_type" => native_binary_type(File.extname(normalized.to_s)),
        "sha256" => nil,
        "size" => nil,
        "exists" => false,
        "logical_names" => [],
        "feature_identifier" => nil,
        "candidate_init_symbol" => nil,
        "gem" => nil,
        "abi" => binary_abi(normalized.to_s, runtime)
      }
    end

    def native_paths(loaded_features = $LOADED_FEATURES)
      seen = {}
      Array(loaded_features).each do |feature_path|
        next if feature_path.nil?
        raw = feature_path.to_s
        next unless File.absolute_path?(raw)

        normalized = normalize_path(feature_path)
        next unless native_extension_path?(normalized)

        seen[path_compare_key(normalized)] ||= normalized
      end
      seen.values.sort
    end

    def observe_current_process(features: [])
      feature_list = Array(features).map(&:to_s).reject(&:empty?).uniq
      feature_errors = []
      feature_list.each do |feature_name|
        begin
          require feature_name
        rescue LoadError => error
          feature_errors << { "feature" => feature_name, "error" => "#{error.class}: #{error.message}" }
        rescue StandardError => error
          feature_errors << { "feature" => feature_name, "error" => "#{error.class}: #{error.message}" }
        end
      end

      runtime = runtime_abi
      entries = native_paths.map { |binary_path| inspect_binary(binary_path, runtime) }
      observation = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => OBSERVATION_KIND,
        "issue_id" => ISSUE_ID,
        "status" => feature_errors.empty? ? "observed" : "observed_with_feature_errors",
        "process" => { "pid" => Process.pid, "cwd" => normalize_path(Dir.pwd) },
        "abi" => runtime,
        "requested_features" => feature_list,
        "feature_errors" => feature_errors,
        "loaded_native_extensions" => entries,
        "scope_note" => "loaded native binary identity observation only; native code safety remains external trust outside Lean proof"
      }
      observation["tcb"] = tcb_boundary(observation: observation)
      observation
    end

    def probe_process(features: [], ruby: RbConfig.ruby, root: nil, timeout: 60)
      feature_list = Array(features).map(&:to_s).reject(&:empty?).uniq
      module_path = File.expand_path(__FILE__)
      probe_script = <<~RUBY
        require #{module_path.inspect}
        require "json"
        observation = RailsFormal::Gap191NativeIdentity.observe_current_process(features: ARGV.dup)
        STDOUT.write(JSON.generate(observation))
      RUBY
      chdir = root ? File.expand_path(root.to_s) : Dir.pwd

      run_probe = lambda do
        Open3.capture3(ruby.to_s, "-e", probe_script, *feature_list, chdir: chdir)
      end
      stdout, stderr, status = if timeout.to_f.positive?
                                 Timeout.timeout(timeout.to_f) { run_probe.call }
                               else
                                 run_probe.call
                               end

      unless status.success?
        raise InvalidInput, "probe process failed with exit #{status.exitstatus}: #{stderr}"
      end

      observation = begin
        JSON.parse(stdout)
      rescue JSON::ParserError => error
        raise InvalidInput, "probe process returned invalid JSON: #{error.message}; stderr=#{stderr}"
      end

      unless observation.is_a?(Hash) && observation["kind"] == OBSERVATION_KIND
        raise InvalidInput, "probe process did not return a gap_191 observation"
      end

      observation["probe_process"] = {
        "ruby" => ruby.to_s,
        "exit_status" => status.exitstatus,
        "timeout_seconds" => timeout
      }
      observation["probe_process"]["stderr"] = stderr.to_s unless stderr.to_s.empty?
      observation
    rescue Timeout::Error
      raise InvalidInput, "probe process timed out after #{timeout} seconds"
    end

    # ---- Lock generation / verification ------------------------------------

    def lock_from_observation(observation, pin_paths: true)
      unless observation.is_a?(Hash) && observation["kind"] == OBSERVATION_KIND
        raise InvalidInput, "observation kind must be #{OBSERVATION_KIND}"
      end
      unless observation["schema_version"] == SCHEMA_VERSION && observation["issue_id"] == ISSUE_ID
        raise InvalidInput, "observation schema_version/issue_id mismatch"
      end
      feature_errors = Array(observation["feature_errors"])
      unless feature_errors.empty?
        raise InvalidInput, "cannot lock observation with feature load errors: #{canonical_json(feature_errors)}"
      end

      observed_entries = observation["loaded_native_extensions"]
      unless observed_entries.is_a?(Array) && !observed_entries.empty?
        raise InvalidInput, "observation has no loaded native extensions"
      end

      seen_ids = {}
      entries = observed_entries.map do |entry|
        unless entry.is_a?(Hash)
          raise InvalidInput, "observation loaded_native_extensions entry must be an object"
        end
        sha256 = entry["sha256"].to_s
        unless sha256.match?(HASH_PATTERN)
          raise InvalidInput, "loaded native binary lacks readable SHA-256: #{entry['path']}"
        end
        logical_names = Array(entry["logical_names"]).map(&:to_s).reject(&:empty?)
        logical_name = logical_names.first.to_s
        basename = entry["basename"].to_s
        basename = File.basename(entry["path"].to_s) if basename.empty?
        entry_id = logical_name.empty? ? "basename:#{basename}" : logical_name
        if seen_ids.key?(entry_id)
          raise InvalidInput, "duplicate native binary lock id: #{entry_id}"
        end
        seen_ids[entry_id] = true

        gem_info = entry["gem"].is_a?(Hash) ? entry["gem"] : {}
        {
          "id" => entry_id,
          "logical_name" => logical_name,
          "basename" => basename,
          "extension" => entry["extension"].to_s,
          "native_binary_type" => entry["native_binary_type"].to_s,
          "path" => pin_paths ? entry["path"].to_s : nil,
          "expected_sha256" => sha256,
          "size" => entry["size"],
          "ruby_api_version" => entry.dig("abi", "ruby_api_version"),
          "ruby_platform" => entry.dig("abi", "ruby_platform"),
          "arch" => entry.dig("abi", "arch"),
          "dlext" => entry.dig("abi", "dlext"),
          "gem_name" => gem_info["name"].to_s,
          "gem_version" => gem_info["version"].to_s,
          "gem_platform" => gem_info["platform"].to_s,
          "gem_extensions" => Array(gem_info["extensions"]).map(&:to_s),
          "gem_metadata_digest" => gem_info["metadata_digest"].to_s,
          "gem_extension_build_kind" => gem_info["extension_build_kind"].to_s,
          "gem_build_metadata" => gem_info["build_system_observations"],
          "abi" => entry["abi"],
          "symbols" => []
        }
      end

      scope = {
        "inspection_boundary" => "loaded native extension binaries in the probed Ruby process",
        "allowed_features" => Array(observation["requested_features"]).map(&:to_s).reject(&:empty?).uniq.sort,
        "covered_native_binaries" => entries.map { |entry| entry["path"] }.compact,
        "outside_scope_status" => "invalidated_requires_reevaluation_issue_194",
        "unregistered_native_binary_policy" => "reject",
        "binary_replacement_policy" => "reject"
      }
      document = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => LOCK_KIND,
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS,
        "status" => "locked",
        "expected_abi" => observation["abi"],
        "scope" => scope,
        "entries" => entries,
        "non_claims" => {
          "native_code_proved" => false,
          "lean_proof_claimed" => false,
          "static_ruby_analysis_sufficient_for_native_safety" => false,
          "identity_only" => true
        },
        "notes" => [
          "This lock binds loaded native extension paths, SHA-256 digests, ABI/Ruby API versions, and Gem metadata.",
          "It is not a proof of C/Rust native extension safety."
        ]
      }
      document["tcb"] = tcb_boundary(observation: observation)
      document
    end

    def entry_matches_observed?(entry, observed_entry)
      entry_path = entry["path"].to_s
      observed_path = observed_entry["path"].to_s
      return true if !entry_path.empty? && same_path?(entry_path, observed_path)

      logical_name = entry["logical_name"].to_s
      observed_names = Array(observed_entry["logical_names"]).map(&:to_s)
      entry_basename = entry["basename"].to_s
      observed_basename = observed_entry["basename"].to_s

      if !logical_name.empty? && observed_names.include?(logical_name)
        return entry_basename.empty? || entry_basename == observed_basename
      end
      return false if !logical_name.empty? && !observed_names.empty?
      return false if entry_basename.empty? || entry_basename != observed_basename

      expected_gem = entry["gem_name"].to_s
      expected_gem.empty? || observed_entry.dig("gem", "name").to_s == expected_gem
    end

    def binary_contains_symbol?(path, symbol_name)
      normalized = normalize_path(path)
      return false unless File.file?(normalized)

      name = symbol_name.to_s
      return false if name.empty?

      bytes = File.binread(normalized)
      bytes.include?("#{name}\0".b)
    rescue StandardError
      false
    end

    def abi_mismatch_issues(expected_abi, observed_abi, prefix:)
      issues = []
      expected_hash = expected_abi.is_a?(Hash) ? expected_abi : {}
      observed_hash = observed_abi.is_a?(Hash) ? observed_abi : {}
      REQUIRED_ABI_KEYS.each do |key|
        expected_value = expected_hash[key].to_s
        observed_value = observed_hash[key].to_s
        if expected_value.empty?
          issues << "#{prefix}_expected_missing_#{key}"
        elsif observed_value != expected_value
          issues << "#{prefix}_mismatch_#{key}"
        end
      end
      extra_keys = expected_hash.keys.map(&:to_s).uniq - REQUIRED_ABI_KEYS
      extra_keys.each do |key|
        expected_value = expected_hash[key]
        next if expected_value.nil?

        observed_value = observed_hash[key]
        unless canonical_json(expected_value) == canonical_json(observed_value)
          issues << "#{prefix}_mismatch_#{key}"
        end
      end
      issues.uniq
    end

    def tcb_boundary(observation: nil)
      entries = observation.is_a?(Hash) ? Array(observation["loaded_native_extensions"]) : []
      regions = entries.filter_map do |entry|
        next unless entry.is_a?(Hash)

        {
          "path" => entry["path"].to_s,
          "sha256" => entry["sha256"],
          "region" => "native_extension_internal_c_or_rust_implementation",
          "status" => "unproved_outside_lean_kernel",
          "trust" => "external_tcb",
          "static_ruby_analysis_covers" => false
        }
      end
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => TCB_KIND,
        "issue_id" => ISSUE_ID,
        "status" => "external_trust_unproved_native_code",
        "inside_lean_kernel_proof" => false,
        "outside_lean_kernel_proof" => true,
        "lean_proof_claimed" => false,
        "external_trust" => true,
        "static_ruby_analysis_sufficient_for_native_gem_safety" => false,
        "static_ruby_analysis_scope" => "identifies loaded paths, SHA-256 digests, ABI and gem metadata only; does not analyze or prove C/Rust native code",
        "native_extension_internal_code" => "unproved_c_or_rust_external_tcb",
        "unproved_regions" => regions,
        "assumptions" => [
          "Native extension C/Rust implementation code is outside any Lean kernel proof and is recorded as explicit external TCB trust.",
          "Ruby runtime, dynamic loader, filesystem, digest implementation, and Gem metadata are external trusted components.",
          "Binary identity (path, SHA-256, ABI, gem version) is not a proof of memory safety, UB absence, GC/refcount correctness, GVL/GIL behavior, callback reentrancy, ownership, or exception/panic safety.",
          "Static analysis of Ruby source alone cannot establish safety of native gems; GC lifetime, aliasing, GVL, exception/panic and boundary contracts are assigned to #192/#196/#197 or independent external verification."
        ]
      }
    end

    def build_verification_report(observation:, lock:, issues:, detail_entries:)
      normalized_issues = Array(issues).compact.map(&:to_s).uniq
      verified = normalized_issues.empty?
      tcb = tcb_boundary(observation: observation.is_a?(Hash) ? observation : nil)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => VERIFICATION_KIND,
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS,
        "status" => verified ? "verified" : "rejected",
        "accepted" => verified,
        "identity_verified" => verified,
        "native_safety_proved" => false,
        "static_ruby_analysis_sufficient_for_native_safety" => false,
        "lean_proof_claimed" => false,
        "verification_scope" => "locked_binary_path_sha256_abi_gem_metadata_identity_only",
        "expected_abi" => lock.is_a?(Hash) ? lock["expected_abi"] : nil,
        "observed_abi" => observation.is_a?(Hash) ? observation["abi"] : nil,
        "entries" => detail_entries,
        "issues" => normalized_issues,
        "tcb" => tcb,
        "unproved_regions" => tcb["unproved_regions"],
        "invalidation_policy" => {
          "on_binary_replacement" => "reject_and_invalidate_identity",
          "on_digest_mismatch" => "reject_and_invalidate_identity",
          "on_tampered_observation_or_file" => "reject_and_invalidate_identity",
          "on_unregistered_native_binary" => "reject_unregistered_native_binary",
          "on_outside_inspection_boundary" => "invalidate_old_guarantee_route_to_issue_194",
          "on_abi_mismatch" => "reject_abi_mismatch",
          "on_missing_symbol_or_gem_metadata_mismatch" => "reject_identity_mismatch"
        }
      }
    end

    def verify_observation(observation:, lock:, recompute_disk_digest: true)
      unless observation.is_a?(Hash) && observation["kind"] == OBSERVATION_KIND
        return build_verification_report(
          observation: {}, lock: lock.is_a?(Hash) ? lock : {},
          issues: ["invalid_observation_kind"], detail_entries: []
        )
      end
      unless lock.is_a?(Hash) && lock["kind"] == LOCK_KIND
        return build_verification_report(
          observation: observation, lock: {},
          issues: ["invalid_lock_kind"], detail_entries: []
        )
      end

      issues = []
      issues << "observation_issue_id_mismatch" unless observation["issue_id"] == ISSUE_ID
      issues << "lock_issue_id_mismatch" unless lock["issue_id"] == ISSUE_ID
      issues << "observation_schema_version_mismatch" unless observation["schema_version"] == SCHEMA_VERSION
      issues << "lock_schema_version_mismatch" unless lock["schema_version"] == SCHEMA_VERSION

      Array(observation["feature_errors"]).each do |error_entry|
        feature_name = error_entry.is_a?(Hash) ? error_entry["feature"].to_s : error_entry.to_s
        issues << "requested_feature_load_error:#{feature_name}"
      end

      allowed_features = Array(lock.dig("scope", "allowed_features")).map(&:to_s).sort
      requested_features = Array(observation["requested_features"]).map(&:to_s).sort
      outside_features = requested_features - allowed_features
      unless outside_features.empty?
        issues << "outside_inspection_boundary_features:#{outside_features.join(',')}"
      end

      issues.concat(abi_mismatch_issues(lock["expected_abi"], observation["abi"], prefix: "runtime_abi"))

      expected_entries = lock["entries"]
      unless expected_entries.is_a?(Array) && !expected_entries.empty?
        issues << "empty_expected_binary_lock"
        expected_entries = []
      end
      seen_expected_ids = {}
      expected_entries.each_with_index do |entry, index|
        unless entry.is_a?(Hash)
          issues << "invalid_lock_entry_#{index}"
          next
        end
        entry_id = entry["id"].to_s
        issues << "lock_entry_#{index}_missing_id" if entry_id.empty?
        if seen_expected_ids.key?(entry_id)
          issues << "duplicate_lock_entry:#{entry_id}"
        end
        seen_expected_ids[entry_id] = true
        unless entry["expected_sha256"].to_s.match?(HASH_PATTERN)
          issues << "lock_entry_#{entry_id.empty? ? index : entry_id}_invalid_sha256"
        end
      end

      observed_entries = observation["loaded_native_extensions"]
      unless observed_entries.is_a?(Array) && !observed_entries.empty?
        issues << "no_loaded_native_extensions"
        observed_entries = []
      end

      matched_expected = {}
      detail_entries = []

      observed_entries.each_with_index do |observed_entry, index|
        unless observed_entry.is_a?(Hash)
          issues << "invalid_observed_entry_#{index}"
          next
        end

        observed_path = observed_entry["path"].to_s
        observed_sha = observed_entry["sha256"].to_s
        unless observed_sha.match?(HASH_PATTERN)
          issues << "observed_binary_invalid_sha256:#{observed_path}"
        end

        disk_sha = nil
        if recompute_disk_digest
          if observed_path.empty? || !File.file?(observed_path)
            issues << "loaded_binary_missing_on_disk:#{observed_path}"
          else
            disk_sha = sha256_file(observed_path)
            if disk_sha.nil?
              issues << "loaded_binary_unreadable:#{observed_path}"
            elsif disk_sha != observed_sha
              issues << "tampered_or_stale_binary_observation:#{observed_path}:observed=#{observed_sha}:disk=#{disk_sha}"
            end
          end
        end

        matches = expected_entries.select do |entry|
          entry.is_a?(Hash) && entry_matches_observed?(entry, observed_entry)
        end
        if matches.empty?
          issues << "unregistered_native_binary:#{observed_path}"
          detail_entries << {
            "status" => "unregistered",
            "path" => observed_path,
            "sha256" => observed_sha,
            "disk_sha256" => disk_sha,
            "logical_names" => Array(observed_entry["logical_names"])
          }
          next
        end
        if matches.length > 1
          issues << "ambiguous_lock_match:#{observed_path}:#{matches.map { |entry| entry['id'] }.join(',')}"
          detail_entries << {
            "status" => "ambiguous",
            "path" => observed_path,
            "sha256" => observed_sha,
            "disk_sha256" => disk_sha,
            "matched_ids" => matches.map { |entry| entry["id"] }
          }
          next
        end

        expected_entry = matches.first
        entry_id = expected_entry["id"].to_s
        if matched_expected.key?(entry_id)
          issues << "duplicate_observed_binary_for_lock_entry:#{entry_id}"
        else
          matched_expected[entry_id] = observed_entry
        end

        expected_sha = expected_entry["expected_sha256"].to_s
        if expected_sha != observed_sha
          issues << "binary_digest_mismatch:#{entry_id}:expected=#{expected_sha}:observed=#{observed_sha}"
        end
        expected_path = expected_entry["path"].to_s
        if !expected_path.empty? && !same_path?(expected_path, observed_path)
          issues << "binary_path_mismatch_replacement:#{entry_id}:expected=#{expected_path}:observed=#{observed_path}"
        end
        if !expected_entry["basename"].to_s.empty? && expected_entry["basename"].to_s != observed_entry["basename"].to_s
          issues << "basename_mismatch:#{entry_id}"
        end
        if !expected_entry["extension"].to_s.empty? &&
           expected_entry["extension"].to_s.downcase != observed_entry["extension"].to_s.downcase
          issues << "extension_mismatch:#{entry_id}"
        end

        if expected_entry["abi"].is_a?(Hash)
          issues.concat(abi_mismatch_issues(expected_entry["abi"], observed_entry["abi"], prefix: "binary_#{entry_id}_abi"))
        end
        {
          "ruby_api_version" => "ruby_api_version",
          "ruby_platform" => "ruby_platform",
          "arch" => "arch",
          "dlext" => "dlext"
        }.each do |lock_key, abi_key|
          expected_value = expected_entry[lock_key].to_s
          next if expected_value.empty?

          observed_value = observed_entry.dig("abi", abi_key).to_s
          unless expected_value == observed_value
            issues << "binary_#{entry_id}_#{abi_key}_mismatch:expected=#{expected_value}:observed=#{observed_value}"
          end
        end

        path_api_version = observed_entry.dig("abi", "path_api_version").to_s
        runtime_api_version = observation.dig("abi", "ruby_api_version").to_s
        runtime_ruby_version = observation.dig("abi", "ruby_version").to_s
        allowed_path_versions = [runtime_api_version, runtime_ruby_version].reject(&:empty?)
        if !path_api_version.empty? && !allowed_path_versions.empty? &&
           !allowed_path_versions.include?(path_api_version)
          issues << "abi_path_version_mismatch:#{entry_id}:path=#{path_api_version}:runtime=#{runtime_api_version}"
        end

        gem_observed = observed_entry["gem"].is_a?(Hash) ? observed_entry["gem"] : {}
        {
          "gem_name" => "name",
          "gem_version" => "version",
          "gem_platform" => "platform"
        }.each do |lock_key, gem_key|
          expected_value = expected_entry[lock_key].to_s
          next if expected_value.empty?

          observed_value = gem_observed[gem_key].to_s
          unless expected_value == observed_value
            issues << "gem_metadata_mismatch:#{entry_id}:#{lock_key}:expected=#{expected_value}:observed=#{observed_value}"
          end
        end
        expected_metadata_digest = expected_entry["gem_metadata_digest"].to_s
        if !expected_metadata_digest.empty? &&
           expected_metadata_digest != gem_observed["metadata_digest"].to_s
          issues << "gem_metadata_digest_mismatch:#{entry_id}"
        end
        expected_extensions = expected_entry["gem_extensions"]
        if expected_extensions.is_a?(Array) && expected_extensions != Array(gem_observed["extensions"])
          issues << "gem_extensions_mismatch:#{entry_id}"
        end

        Array(expected_entry["symbols"]).map(&:to_s).reject(&:empty?).each do |symbol_name|
          if observed_path.empty? || !File.file?(observed_path) ||
             !binary_contains_symbol?(observed_path, symbol_name)
            issues << "missing_native_symbol:#{entry_id}:#{symbol_name}"
          end
        end

        detail_entries << {
          "status" => "matched_identity_checks_with_issues_possible",
          "id" => entry_id,
          "path" => observed_path,
          "expected_path" => expected_path,
          "expected_sha256" => expected_sha,
          "observed_sha256" => observed_sha,
          "disk_sha256" => disk_sha,
          "digest_matched" => expected_sha == observed_sha,
          "path_matched" => expected_path.empty? || same_path?(expected_path, observed_path),
          "abi" => observed_entry["abi"],
          "gem" => gem_observed.empty? ? nil : {
            "name" => gem_observed["name"],
            "version" => gem_observed["version"],
            "platform" => gem_observed["platform"],
            "metadata_digest" => gem_observed["metadata_digest"],
            "extension_build_kind" => gem_observed["extension_build_kind"]
          }
        }
      end

      expected_entries.each do |entry|
        next unless entry.is_a?(Hash)

        entry_id = entry["id"].to_s
        unless matched_expected.key?(entry_id)
          issues << "missing_expected_native_binary:#{entry_id}"
        end
      end

      normalized_issues = issues.compact.map(&:to_s).uniq
      detail_entries.each do |detail|
        if detail["status"].to_s.start_with?("matched_identity_checks")
          detail["status"] = normalized_issues.empty? ? "verified" : "rejected"
        end
      end
      build_verification_report(
        observation: observation,
        lock: lock,
        issues: normalized_issues,
        detail_entries: detail_entries
      )
    end

    def verify_process(features: [], lock:, ruby: RbConfig.ruby, root: nil, timeout: 60,
                       recompute_disk_digest: true)
      unless lock.is_a?(Hash) && lock["kind"] == LOCK_KIND
        return build_verification_report(
          observation: {}, lock: lock.is_a?(Hash) ? lock : {},
          issues: ["invalid_lock_kind"], detail_entries: []
        )
      end

      observation = probe_process(features: features, ruby: ruby, root: root, timeout: timeout)
      report = verify_observation(
        observation: observation,
        lock: lock,
        recompute_disk_digest: recompute_disk_digest
      )
      report["probe_process"] = observation["probe_process"]
      report["requested_features"] = observation["requested_features"]
      report["observation"] = observation
      report["observation_sha256"] = sha256_hex(canonical_json(observation))
      report
    end
  end
end
