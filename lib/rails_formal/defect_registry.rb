# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "timeout"
require_relative "validation"
require_relative "../../tools/rails_ruby_bin"

module RailsFormal
  # Versioned registry for Rails defect artifacts. It binds provenance,
  # buggy/fixed revisions, target properties, inputs, environment, recorded
  # execution results, root cause, fixes, and promoted regressions.
  #
  # Classification is independently derived from provenance: public source
  # evidence yields real_defect, neutral artificial defects yield
  # synthetic_mutation, and incomplete/unverified provenance yields unverified.
  # Synthetic mutations are never counted as real defects.
  module DefectRegistry
    class InvalidRegistry < ArgumentError; end

    SCHEMA_NAME = "defect-registry"
    DEFAULT_REGISTRY = "rails_formal/defects/registry.json"
    ALLOWED_ORACLE_SCRIPTS = %w[
      test/rails_formal_rails_replay_oracle.rb
      tools/rails_bug_replay_oracle.rb
    ].freeze
    CLASSIFICATIONS = %w[real_defect synthetic_mutation unverified].freeze
    MINIMIZED_STATUSES = %w[prefix_minimized bounded_reduced action_minimized].freeze
    VERIFIED_FIELDS = %w[
      counterexample_id artifact buggy_revision fixed_revision target_property
      expected_result input environment execution root_cause fix regression
    ].freeze

    module_function

    def load_file(path)
      JSON.parse(File.read(path, encoding: "utf-8"))
    rescue JSON::ParserError => error
      raise InvalidRegistry, "invalid defect registry JSON: #{error.message}"
    rescue Errno::ENOENT
      raise InvalidRegistry, "defect registry file not found: #{path}"
    end

    def verify(root:, registry_path: nil, document: nil, execute: false, command_runner: nil, timeout: 120)
      root = File.expand_path(root)
      document ||= load_file(File.expand_path(registry_path || DEFAULT_REGISTRY, root))
      verify_document(root: root, document: document, execute: execute, command_runner: command_runner, timeout: timeout)
    end

    def verify_document(root:, document:, execute: false, command_runner: nil, timeout: 120)
      begin
        RailsFormal::Validation.defect_registry!(document)
      rescue ArgumentError => error
        raise InvalidRegistry, error.message
      end

      raise InvalidRegistry, "timeout must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?

      defects = document.fetch("defects")
      ids = {}
      counterexample_ids = {}
      entries = defects.map do |defect|
        validate_identity!(defect, ids, counterexample_ids)
        validate_defect!(root, document, defect, execute: execute, command_runner: command_runner, timeout: timeout)
      end

      counts = CLASSIFICATIONS.to_h do |classification|
        [classification, entries.count { |entry| entry.fetch("classification") == classification }]
      end
      passed = entries.count { |entry| entry.dig("replay", "status") == "passed" }
      replay_execution = if passed.zero?
                           "not_run"
                         elsif passed == entries.size
                           "executed"
                         else
                           "partial"
                         end
      counts["total"] = entries.length
      counts["verified"] = counts.fetch("real_defect") + counts.fetch("synthetic_mutation")

      {
        "schema_version" => 1,
        "kind" => "rails_formal_defect_registry_verification",
        "status" => "validated",
        "registry_version" => document.fetch("registry_version"),
        "registry_sha256" => Digest::SHA256.hexdigest(JSON.generate(document)),
        "counts" => counts,
        "real_defect_ids" => entries.select { |entry| entry["classification"] == "real_defect" }.map { |entry| entry.fetch("id") },
        "synthetic_mutation_ids" => entries.select { |entry| entry["classification"] == "synthetic_mutation" }.map { |entry| entry.fetch("id") },
        "unverified_ids" => entries.select { |entry| entry["classification"] == "unverified" }.map { |entry| entry.fetch("id") },
        "replay_execution" => replay_execution,
        "defects" => entries
      }
    end

    def validate_identity!(defect, ids, counterexample_ids)
      id = defect.fetch("id")
      raise InvalidRegistry, "duplicate defect id #{id}" if ids[id]
      ids[id] = true

      counterexample_id = defect["counterexample_id"]
      return unless counterexample_id

      raise InvalidRegistry, "duplicate counterexample id #{counterexample_id}" if counterexample_ids[counterexample_id]
      counterexample_ids[counterexample_id] = true
    end

    def validate_defect!(root, document, defect, execute:, command_runner:, timeout:)
      id = defect.fetch("id")
      declared = defect.fetch("classification")
      raise InvalidRegistry, "#{id}: unknown classification #{declared.inspect}" unless CLASSIFICATIONS.include?(declared)

      derived = derive_classification(defect)
      unless declared == derived
        raise InvalidRegistry, "#{id}: declared classification #{declared.inspect} disagrees with provenance-derived #{derived.inspect}"
      end

      if derived == "unverified"
        check_artifact_digest!(root, id, defect) if defect.key?("artifact")
        return {
          "id" => id,
          "classification" => derived,
          "derived_classification" => derived,
          "artifact_verified" => false,
          "verification_status" => "unverified",
          "replay" => { "status" => "not_run", "reason" => "entry is classified unverified and is not a verified defect" }
        }
      end

      missing = VERIFIED_FIELDS.reject { |key| defect.key?(key) && !defect[key].nil? }
      raise InvalidRegistry, "#{id}: verified defect is missing required fields: #{missing.join(', ')}" unless missing.empty?

      validate_provenance!(id, defect, derived)
      artifact_path, artifact_sha = validate_artifact!(root, id, defect)
      artifact = parse_and_validate_artifact!(root, id, defect, artifact_path, artifact_sha)
      validate_revisions!(root, id, defect, artifact)
      validate_property_and_results!(id, defect, artifact)
      validate_input!(id, defect, artifact)
      validate_environment!(root, id, defect)
      validate_execution_record!(id, defect, artifact)
      validate_fix!(id, defect, derived)

      execution_check = if execute
        execute_replay!(root, id, defect, artifact_path, artifact, command_runner: command_runner, timeout: timeout)
      else
        { "status" => "not_run", "reason" => "registry verifier was run without --execute" }
      end

      {
        "id" => id,
        "counterexample_id" => defect.fetch("counterexample_id"),
        "classification" => derived,
        "derived_classification" => derived,
        "target_property" => defect.fetch("target_property"),
        "artifact" => { "path" => defect.dig("artifact", "path"), "sha256" => artifact_sha, "verified" => true },
        "artifact_verified" => true,
        "verification_status" => "verified",
        "provenance_kind" => defect.dig("provenance", "kind"),
        "buggy_revision" => revision_summary(defect.fetch("buggy_revision")),
        "fixed_revision" => revision_summary(defect.fetch("fixed_revision")),
        "replay" => execution_check
      }
    end

    def derive_classification(defect)
      provenance = defect["provenance"]
      return "unverified" unless provenance.is_a?(Hash)

      case provenance["kind"]
      when "neutral_artificial"
        "synthetic_mutation"
      when "public_fix_commit"
        public_fields = %w[repository revision file lines symbol]
        return "unverified" unless public_fields.all? { |key| nonempty_string?(provenance[key]) }
        return "unverified" unless nonempty_string?(provenance["fix_commit"]) || nonempty_string?(provenance["pull_request"])

        "real_defect"
      when "public_oss_source_revision"
        public_fields = %w[repository revision file lines symbol]
        return "unverified" unless public_fields.all? { |key| nonempty_string?(provenance[key]) }

        "real_defect"
      else
        "unverified"
      end
    end

    def validate_provenance!(id, defect, classification)
      provenance = defect.fetch("provenance")
      note = provenance["notes"]
      raise InvalidRegistry, "#{id}: provenance notes must be nonempty" unless nonempty_string?(note)

      case classification
      when "synthetic_mutation"
        raise InvalidRegistry, "#{id}: synthetic mutation must use neutral_artificial provenance" unless provenance["kind"] == "neutral_artificial"
        if provenance["fix_commit"] || provenance["pull_request"]
          raise InvalidRegistry, "#{id}: synthetic mutation cannot claim a public fix commit or pull request"
        end
        if defect.dig("buggy_revision", "kind") == "public_oss_source" || defect.dig("buggy_revision", "kind") == "public_fix_commit"
          raise InvalidRegistry, "#{id}: synthetic mutation cannot claim a public buggy revision"
        end
        if defect.dig("fixed_revision", "kind") == "public_fix_commit" || defect.dig("fixed_revision", "upstream_fix_commit")
          raise InvalidRegistry, "#{id}: synthetic mutation cannot claim an upstream fixed commit"
        end
      when "real_defect"
        public_fields = %w[repository revision file lines symbol]
        unless provenance["kind"] == "public_oss_source_revision" || provenance["kind"] == "public_fix_commit"
          raise InvalidRegistry, "#{id}: real defect requires public source provenance"
        end
        missing = public_fields.reject { |key| nonempty_string?(provenance[key]) }
        raise InvalidRegistry, "#{id}: real defect provenance is missing #{missing.join(', ')}" unless missing.empty?

        buggy = defect.fetch("buggy_revision")
        unless %w[public_oss_source public_fix_commit].include?(buggy["kind"])
          raise InvalidRegistry, "#{id}: real defect requires a public buggy revision"
        end
        public_fields.each do |key|
          unless buggy[key] == provenance[key]
            raise InvalidRegistry, "#{id}: buggy revision #{key} does not match provenance"
          end
        end
        if provenance["kind"] == "public_fix_commit"
          raise InvalidRegistry, "#{id}: public_fix_commit provenance requires fix_commit or pull_request" if
            provenance["fix_commit"].to_s.strip.empty? && provenance["pull_request"].to_s.strip.empty?
          fixed = defect.fetch("fixed_revision")
          unless fixed["kind"] == "public_fix_commit" && nonempty_string?(fixed["upstream_fix_commit"])
            raise InvalidRegistry, "#{id}: public_fix_commit provenance requires a public fixed revision"
          end
          if provenance["fix_commit"] && fixed["upstream_fix_commit"] != provenance["fix_commit"]
            raise InvalidRegistry, "#{id}: fixed revision commit does not match provenance fix_commit"
          end
        else
          fixed = defect.fetch("fixed_revision")
          if fixed["upstream_fix_commit"]
            raise InvalidRegistry, "#{id}: public_oss_source_revision cannot claim an unrecorded upstream fix commit"
          end
        end
      else
        raise InvalidRegistry, "#{id}: unsupported verified classification #{classification.inspect}"
      end
    end

    def check_artifact_digest!(root, id, defect)
      artifact_ref = defect.fetch("artifact")
      artifact_abs = repository_file!(root, artifact_ref.fetch("path"), "#{id}: artifact path")
      raise InvalidRegistry, "#{id}: artifact file is missing" unless File.file?(artifact_abs)

      unless File.realpath(artifact_abs).start_with?(File.realpath(root) + "/")
        raise InvalidRegistry, "#{id}: artifact resolves outside root"
      end
      actual_sha = Digest::SHA256.file(artifact_abs).hexdigest
      expected_sha = artifact_ref.fetch("sha256")
      raise InvalidRegistry, "#{id}: artifact digest mismatch" unless actual_sha == expected_sha

      [artifact_abs, actual_sha]
    end

    def validate_artifact!(root, id, defect)
      artifact_abs, actual_sha = check_artifact_digest!(root, id, defect)
      artifact_ref = defect.fetch("artifact")
      expected_sha = artifact_ref.fetch("sha256")
      regression = defect.fetch("regression")
      raise InvalidRegistry, "#{id}: regression artifact path differs from artifact path" unless regression["artifact_path"] == artifact_ref["path"]
      raise InvalidRegistry, "#{id}: regression artifact digest differs from artifact digest" unless regression["artifact_sha256"] == expected_sha
      raise InvalidRegistry, "#{id}: regression is not promoted" unless regression["status"] == "promoted"

      [artifact_abs, actual_sha]
    end

    def parse_and_validate_artifact!(root, id, defect, artifact_path, artifact_sha)
      artifact = JSON.parse(File.read(artifact_path, encoding: "utf-8"))
      begin
        RailsFormal::Validation.artifact_schema!("counterexample", artifact)
        RailsFormal::Validation.counterexample!(artifact)
      rescue ArgumentError => error
        raise InvalidRegistry, "#{id}: artifact validation failed: #{error.message}"
      end

      raise InvalidRegistry, "#{id}: counterexample id mismatch" unless artifact["id"] == defect["counterexample_id"]
      trace_digest = Digest::SHA256.hexdigest(JSON.generate(artifact.fetch("trace")))
      raise InvalidRegistry, "#{id}: artifact trace digest is stale" unless artifact["trace_sha256"] == trace_digest
      unless artifact.dig("replay", "status") == "reproduced" && artifact.dig("replay", "trace_sha256") == trace_digest
        raise InvalidRegistry, "#{id}: artifact replay is not reproduced for the current trace"
      end
      unless artifact.dig("regression", "status") == "promoted" && artifact.dig("regression", "trace_sha256") == trace_digest
        raise InvalidRegistry, "#{id}: artifact regression is not promoted for the current trace"
      end
      if artifact.dig("regression", "reviewer").to_s.strip.empty? || artifact.dig("regression", "reason").to_s.strip.empty?
        raise InvalidRegistry, "#{id}: artifact regression reviewer/reason is missing"
      end

      regression = defect.fetch("regression")
      raise InvalidRegistry, "#{id}: regression reviewer does not match artifact" unless regression["reviewer"] == artifact.dig("regression", "reviewer")
      raise InvalidRegistry, "#{id}: regression reason does not match artifact" unless regression["reason"] == artifact.dig("regression", "reason")
      raise InvalidRegistry, "#{id}: regression trace digest does not match artifact" unless regression["trace_sha256"] == trace_digest
      if artifact.dig("regression", "at") && defect.dig("execution", "recorded_at") != artifact.dig("regression", "at")
        raise InvalidRegistry, "#{id}: execution recorded_at does not match artifact regression timestamp"
      end

      model = artifact.fetch("model")
      model_abs = repository_file!(root, model.fetch("path"), "#{id}: model path")
      raise InvalidRegistry, "#{id}: model source is missing" unless File.file?(model_abs)
      raise InvalidRegistry, "#{id}: model digest changed" unless Digest::SHA256.file(model_abs).hexdigest == model.fetch("sha256")

      minimization_status = artifact.dig("minimization", "status")
      unless MINIMIZED_STATUSES.include?(minimization_status)
        raise InvalidRegistry, "#{id}: artifact was not minimized through an accepted replay strategy"
      end

      artifact
    rescue JSON::ParserError => error
      raise InvalidRegistry, "#{id}: invalid artifact JSON: #{error.message}"
    end

    def validate_revisions!(root, id, defect, artifact)
      target = defect.fetch("target_property")
      buggy = defect.fetch("buggy_revision")
      fixed = defect.fetch("fixed_revision")

      buggy_norm, buggy_script, buggy_script_sha = validate_revision!(root, id, "buggy_revision", buggy, "buggy", target)
      fixed_norm, fixed_script, fixed_script_sha = validate_revision!(root, id, "fixed_revision", fixed, "fixed", target)

      unless buggy_script == fixed_script && buggy_script_sha == fixed_script_sha
        raise InvalidRegistry, "#{id}: buggy and fixed revisions must use the same pinned oracle script"
      end
      raise InvalidRegistry, "#{id}: buggy and fixed oracle commands must differ" if buggy_norm == fixed_norm

      artifact_buggy = artifact.dig("replay", "oracle_command")
      artifact_buggy_norm, = validate_allowlisted_oracle_command!(root, artifact_buggy, "#{id}: artifact replay oracle")
      raise InvalidRegistry, "#{id}: buggy revision command does not match artifact replay command" unless artifact_buggy_norm == buggy_norm

      artifact_buggy_sha = artifact.dig("replay", "oracle_sha256")
      unless artifact_buggy_sha == buggy_script_sha && buggy["oracle_sha256"] == buggy_script_sha
        raise InvalidRegistry, "#{id}: buggy revision oracle sha256 mismatch"
      end

      differential = artifact["differential_oracle"]
      raise InvalidRegistry, "#{id}: artifact has no differential oracle for the fixed revision" unless differential.is_a?(Hash)
      raise InvalidRegistry, "#{id}: artifact differential fixed status is not not_reproduced" unless differential["fixed_status"] == "not_reproduced"
      artifact_fixed = differential["fixed_oracle_command"]
      artifact_fixed_norm, = validate_allowlisted_oracle_command!(root, artifact_fixed, "#{id}: artifact differential oracle")
      raise InvalidRegistry, "#{id}: fixed revision command does not match artifact differential command" unless artifact_fixed_norm == fixed_norm

      unless differential["oracle_sha256"] == fixed_script_sha && fixed["oracle_sha256"] == fixed_script_sha
        raise InvalidRegistry, "#{id}: fixed revision oracle sha256 mismatch"
      end

      Array(buggy["source_paths"]).each do |path|
        repository_file!(root, path, "#{id}: buggy source path")
      end
      Array(fixed["source_paths"]).each do |path|
        repository_file!(root, path, "#{id}: fixed source path")
      end
    end

    def validate_revision!(root, id, label, revision, expected_mode, target)
      normalized, script_abs, script_sha = validate_allowlisted_oracle_command!(root, revision.fetch("oracle_command"), "#{id}: #{label} oracle")
      unless revision["oracle_mode"] == expected_mode
        raise InvalidRegistry, "#{id}: #{label} oracle_mode must be #{expected_mode}"
      end
      unless revision["oracle_sha256"] == script_sha
        raise InvalidRegistry, "#{id}: #{label} oracle digest does not match current script"
      end
      mode, bug = oracle_flags(normalized)
      raise InvalidRegistry, "#{id}: #{label} command mode mismatch" unless mode == expected_mode
      raise InvalidRegistry, "#{id}: #{label} command targets #{bug.inspect}, expected #{target.inspect}" unless bug == target

      [normalized, script_abs, script_sha]
    end

    def oracle_flags(command)
      extra = command.drop(2)
      mode = nil
      bug = nil
      index = 0
      while index < extra.length
        case extra[index]
        when "--mode" then mode = extra[index + 1]
        when "--bug" then bug = extra[index + 1]
        else raise InvalidRegistry, "unrecognized oracle flag #{extra[index].inspect}"
        end
        index += 2
      end
      [mode, bug]
    end

    def validate_allowlisted_oracle_command!(root, command, label)
      unless command.is_a?(Array) && command.length >= 2 &&
             command.all? { |item| item.is_a?(String) && !item.empty? }
        raise InvalidRegistry, "#{label} must be an argv array of nonempty strings"
      end

      interpreter = command[0]
      interpreter_name = File.basename(interpreter).sub(/\.exe\z/i, "")
      unless interpreter == "ruby" || interpreter_name == "ruby"
        raise InvalidRegistry, "#{label} interpreter must be ruby (got #{interpreter.inspect})"
      end

      script_abs = File.expand_path(command[1], root)
      root_path = File.expand_path(root).tr("\\", "/")
      script_path = script_abs.tr("\\", "/")
      root_prefix = "#{root_path}/"
      raise InvalidRegistry, "#{label} script escapes repository root" unless script_path.start_with?(root_prefix)

      relative_script = script_path.delete_prefix(root_prefix)
      unless ALLOWED_ORACLE_SCRIPTS.include?(relative_script) && File.file?(script_abs)
        raise InvalidRegistry, "#{label} script #{relative_script.inspect} is not allowlisted or is missing"
      end

      extra = command.drop(2)
      raise InvalidRegistry, "#{label} has a dangling flag" if extra.length.odd?
      index = 0
      while index < extra.length
        flag = extra[index]
        value = extra[index + 1]
        case flag
        when "--mode"
          raise InvalidRegistry, "#{label} has invalid --mode #{value.inspect}" unless %w[buggy fixed].include?(value)
        when "--bug"
          raise InvalidRegistry, "#{label} has invalid --bug #{value.inspect}" unless value.is_a?(String) && value.match?(/\Abug:[a-z0-9_]+\z/)
        else
          raise InvalidRegistry, "#{label} has unrecognized flag #{flag.inspect}"
        end
        index += 2
      end

      normalized = ["ruby", relative_script, *extra]
      [normalized, script_abs, Digest::SHA256.file(script_abs).hexdigest]
    end

    def validate_property_and_results!(id, defect, artifact)
      target = defect.fetch("target_property")
      expected = defect.fetch("expected_result")
      raise InvalidRegistry, "#{id}: artifact property does not match registry target_property" unless artifact["property"] == target
      raise InvalidRegistry, "#{id}: expected failure signature does not match target_property" unless expected["failure_signature"] == target
      raise InvalidRegistry, "#{id}: artifact replay failure signature does not match target_property" unless artifact.dig("replay", "failure_signature") == target
      unless expected["buggy_status"] == "violation" && expected["buggy_replay_status"] == "reproduced"
        raise InvalidRegistry, "#{id}: expected buggy result must be violation/reproduced"
      end
      unless expected["fixed_status"] == "not_reproduced" && artifact.dig("differential_oracle", "fixed_status") == "not_reproduced"
        raise InvalidRegistry, "#{id}: expected fixed result must be not_reproduced"
      end
      raise InvalidRegistry, "#{id}: target invariant is missing" unless nonempty_string?(expected["invariant"])
    end

    def validate_input!(id, defect, artifact)
      input = defect.fetch("input")
      trace_digest = Digest::SHA256.hexdigest(JSON.generate(artifact.fetch("trace")))
      raise InvalidRegistry, "#{id}: input trace digest does not match artifact" unless input["trace_sha256"] == trace_digest
      raise InvalidRegistry, "#{id}: input trace digest does not match regression" unless defect.dig("regression", "trace_sha256") == trace_digest
      actions = artifact.dig("trace", "actions")
      raise InvalidRegistry, "#{id}: artifact trace has no actions array" unless actions.is_a?(Array) && !actions.empty?
      unless input["action_count"] == actions.length
        raise InvalidRegistry, "#{id}: input action_count #{input['action_count']} does not match trace actions #{actions.length}"
      end
      %w[db schedule].each do |key|
        value = input[key]
        raise InvalidRegistry, "#{id}: input #{key} must be an object" unless value.is_a?(Hash)
      end
      raise InvalidRegistry, "#{id}: input db engine is missing" unless nonempty_string?(input.dig("db", "engine"))
      raise InvalidRegistry, "#{id}: input db mode is missing" unless nonempty_string?(input.dig("db", "mode"))
      raise InvalidRegistry, "#{id}: input db description is missing" unless nonempty_string?(input.dig("db", "description"))
      raise InvalidRegistry, "#{id}: input schedule kind is missing" unless nonempty_string?(input.dig("schedule", "kind"))
      raise InvalidRegistry, "#{id}: input schedule description is missing" unless nonempty_string?(input.dig("schedule", "description"))
    end

    def validate_environment!(root, id, defect)
      environment = defect.fetch("environment")
      lock = environment.fetch("lockfile")
      lock_path = repository_file!(root, lock.fetch("path"), "#{id}: lockfile path")
      raise InvalidRegistry, "#{id}: lockfile is missing" unless File.file?(lock_path)
      raise InvalidRegistry, "#{id}: lockfile digest mismatch" unless Digest::SHA256.file(lock_path).hexdigest == lock.fetch("sha256")

      content = File.read(lock_path, encoding: "utf-8")
      ruby_match = content.match(/^RUBY VERSION\s+ruby\s+(\S+)/)
      bundler_match = content.match(/^BUNDLED WITH\s+(\S+)/)
      unless ruby_match && ruby_match[1] == environment.dig("runtime", "version")
        raise InvalidRegistry, "#{id}: runtime version does not match Gemfile.lock"
      end
      unless bundler_match && bundler_match[1] == environment.dig("bundler", "version")
        raise InvalidRegistry, "#{id}: bundler version does not match Gemfile.lock"
      end

      dependencies = environment.fetch("dependencies")
      raise InvalidRegistry, "#{id}: environment dependencies must be nonempty" unless dependencies.is_a?(Array) && !dependencies.empty?
      dependencies.each do |dependency|
        name = dependency.fetch("name")
        version = dependency.fetch("version")
        pattern = /^    #{Regexp.escape(name)} \(#{Regexp.escape(version)}\)\s*$/
        raise InvalidRegistry, "#{id}: dependency #{name} #{version} is not pinned in Gemfile.lock" unless content.match?(pattern)
      end

      database = environment.fetch("database")
      input_db = defect.dig("input", "db")
      raise InvalidRegistry, "#{id}: environment database adapter does not match input db engine" unless database["adapter"] == input_db["engine"]
      raise InvalidRegistry, "#{id}: environment database mode does not match input db mode" unless database["mode"] == input_db["mode"]
    end

    def validate_execution_record!(id, defect, artifact)
      execution = defect.fetch("execution")
      raise InvalidRegistry, "#{id}: recorded buggy status must be reproduced" unless execution["recorded_buggy_status"] == "reproduced"
      raise InvalidRegistry, "#{id}: recorded fixed status must be not_reproduced" unless execution["recorded_fixed_status"] == "not_reproduced"
      raise InvalidRegistry, "#{id}: artifact buggy replay status is not reproduced" unless artifact.dig("replay", "status") == "reproduced"
      raise InvalidRegistry, "#{id}: artifact fixed differential status is not not_reproduced" unless artifact.dig("differential_oracle", "fixed_status") == "not_reproduced"
      raise InvalidRegistry, "#{id}: execution recorded_at is missing" unless nonempty_string?(execution["recorded_at"])
      raise InvalidRegistry, "#{id}: execution basis is missing" unless nonempty_string?(execution["basis"])
    end

    def validate_fix!(id, defect, classification)
      fix = defect.fetch("fix")
      raise InvalidRegistry, "#{id}: fix description is missing" unless nonempty_string?(fix["description"])
      raise InvalidRegistry, "#{id}: fix location is missing" unless nonempty_string?(fix["location"])
      provenance = defect.fetch("provenance")
      case classification
      when "synthetic_mutation"
        unless fix["kind"] == "neutral_artificial_fix" && fix["commit"].nil?
          raise InvalidRegistry, "#{id}: synthetic mutation fix must be neutral_artificial_fix without a commit"
        end
      when "real_defect"
        if provenance["kind"] == "public_fix_commit"
          unless fix["kind"] == "public_fix_commit" && nonempty_string?(fix["commit"])
            raise InvalidRegistry, "#{id}: public_fix_commit provenance requires a public_fix_commit fix"
          end
          if provenance["fix_commit"] && fix["commit"] != provenance["fix_commit"]
            raise InvalidRegistry, "#{id}: fix commit does not match provenance fix_commit"
          end
        else
          unless fix["kind"] == "constructed_differential_fix" && fix["commit"].nil?
            raise InvalidRegistry, "#{id}: public_oss_source_revision without an upstream fix commit must use constructed_differential_fix"
          end
        end
      end
    end

    def execute_replay!(root, id, defect, artifact_path, artifact, command_runner:, timeout:)
      buggy_result = run_oracle_once!(root, id, "buggy", defect.fetch("buggy_revision"), artifact_path,
                                      command_runner: command_runner, timeout: timeout)
      buggy_output = parse_oracle_output!(id, "buggy", buggy_result.fetch("stdout"))
      unless buggy_output["status"] == "violation" &&
             buggy_output.dig("replay", "status") == "reproduced" &&
             buggy_output["failure_signature"] == defect.fetch("target_property") &&
             buggy_output.dig("trace", "actions") == artifact.dig("trace", "actions")
        raise InvalidRegistry, "#{id}: buggy oracle did not reproduce the recorded violation trace"
      end

      fixed_result = run_oracle_once!(root, id, "fixed", defect.fetch("fixed_revision"), artifact_path,
                                     command_runner: command_runner, timeout: timeout)
      fixed_output = parse_oracle_output!(id, "fixed", fixed_result.fetch("stdout"))
      unless fixed_output["status"] == "not_reproduced"
        raise InvalidRegistry, "#{id}: fixed oracle did not prevent the recorded violation (got #{fixed_output['status'].inspect})"
      end

      {
        "status" => "passed",
        "buggy" => execution_summary(buggy_result, "violation"),
        "fixed" => execution_summary(fixed_result, "not_reproduced")
      }
    rescue Timeout::Error
      raise InvalidRegistry, "#{id}: oracle replay timed out after #{timeout} seconds"
    end

    def run_oracle_once!(root, id, mode, revision, artifact_path, command_runner:, timeout:)
      normalized, script_abs, = validate_allowlisted_oracle_command!(root, revision.fetch("oracle_command"), "#{id}: #{mode} revision oracle")
      rails_ruby = RailsRubyBin.resolve(root)
      command = [rails_ruby, script_abs, *normalized.drop(2), artifact_path]
      stdout, stderr, status = if command_runner
        command_runner.call(command, root, timeout)
      else
        Timeout.timeout(timeout) do
          Open3.capture3({ "RAILS_REPLAY_RUBY_BIN" => rails_ruby }, *command, chdir: root)
        end
      end
      unless status && status.success?
        detail = stderr.to_s.strip
        detail = stdout.to_s.strip if detail.empty?
        raise InvalidRegistry, "#{id}: #{mode} oracle failed with exit #{status && status.exitstatus}: #{detail}"
      end

      {
        "command" => normalized + ["<artifact.json>"],
        "exit_status" => status.exitstatus,
        "stdout" => stdout.to_s,
        "stderr" => stderr.to_s,
        "stdout_sha256" => Digest::SHA256.hexdigest(stdout.to_s),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr.to_s)
      }
    end

    def parse_oracle_output!(id, mode, stdout)
      parsed = JSON.parse(stdout.to_s)
      raise InvalidRegistry, "#{id}: #{mode} oracle output must be a JSON object" unless parsed.is_a?(Hash)

      parsed
    rescue JSON::ParserError => error
      raise InvalidRegistry, "#{id}: #{mode} oracle output is not valid JSON: #{error.message}"
    end

    def execution_summary(result, status)
      {
        "status" => status,
        "command" => result.fetch("command"),
        "exit_status" => result.fetch("exit_status"),
        "stdout_sha256" => result.fetch("stdout_sha256"),
        "stderr_sha256" => result.fetch("stderr_sha256")
      }
    end

    def revision_summary(revision)
      {
        "kind" => revision.fetch("kind"),
        "oracle_mode" => revision.fetch("oracle_mode"),
        "oracle_sha256" => revision.fetch("oracle_sha256")
      }
    end

    def repository_file!(root, path, label)
      raise InvalidRegistry, "#{label} must be a nonempty string" unless nonempty_string?(path)

      normalized = path.tr("\\", "/")
      if normalized.start_with?("/") || normalized.match?(/\A[A-Za-z]:\//) || normalized.split("/").include?("..")
        raise InvalidRegistry, "#{label} must be repository-relative"
      end
      root_path = File.expand_path(root).tr("\\", "/")
      abs_path = File.expand_path(path, root).tr("\\", "/")
      raise InvalidRegistry, "#{label} escapes repository root" unless abs_path.start_with?("#{root_path}/")

      abs_path
    end

    def nonempty_string?(value)
      value.is_a?(String) && !value.strip.empty?
    end
  end
end
