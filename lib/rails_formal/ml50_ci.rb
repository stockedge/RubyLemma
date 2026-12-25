# frozen_string_literal: true

require "digest"
require "json"
require "time"
require "open3"
require_relative "assurance"
require_relative "ml50_hosted_ci"
require_relative "stable_digest"
require_relative "ml50_inventory"

module RailsFormal
  # ML50 multilingual CI / reproducibility / supply-chain gate.
  #
  # This module models the CI contract without editing the hosted workflow. A
  # plan pins every toolchain, declares the language/direction matrix and the
  # required jobs/artifacts, and defines content-addressed cache inputs. A run
  # evidence record is accepted only when required jobs actually succeeded,
  # artifacts still match their digests, a cache hit was produced for the
  # expected key, a cold miss and a warm hit produced the same evidence, and
  # license/SBOM/secret scans are executed.
  module ML50CI
    SCHEMA_VERSION = 1
    PLAN_KIND = "rails_formal_ml50_ci_plan"
    RUN_KIND = "rails_formal_ml50_ci_run"
    CACHE_ENTRY_KIND = "rails_formal_ml50_cache_entry"
    SBOM_KIND = "rails_formal_ml50_sbom"
    SUCCESS_CONCLUSIONS = %w[success].freeze
    FAILURE_CONCLUSIONS = %w[failure cancelled timed_out skipped action_required stale unknown].freeze
    DIRECTIONS = %w[source_to_model model_to_source].freeze
    REQUIRED_CACHE_KEY_INPUTS = %w[
      namespace generator_version language direction toolchains profile source_digest contract_digest
    ].freeze
    REQUIRED_SCANS = %w[license sbom secret].freeze
    HASH_PATTERN = /\A[0-9a-f]{64}\z/
    COMMIT_PATTERN = /\A[0-9a-f]{7,40}\z/
    SECRET_PATTERNS = [
      /-----BEGIN [A-Z ]*PRIVATE KEY-----/,
      /\bAKIA[0-9A-Z]{16}\b/,
      /\bASIA[0-9A-Z]{16}\b/,
      /\bgh[pousr]_[A-Za-z0-9]{20,}\b/,
      /\bgithub_pat_[A-Za-z0-9_]{20,}\b/,
      /\bsk-[A-Za-z0-9]{20,}\b/,
      /\bxox[baprs]-[A-Za-z0-9-]{10,}\b/,
      /\bAIza[0-9A-Za-z_-]{35}\b/,
      /\beyJ[A-Za-z0-9_-]{10,}\.[A-Za-z0-9_-]{10,}\.[A-Za-z0-9_-]{10,}\b/,
      /\bBearer\s+[A-Za-z0-9._~+\/=-]{12,}\b/i,
      /\b(?:password|passwd|secret|api[_-]?key|access[_-]?token|auth[_-]?token|client[_-]?secret)\b\s*[:=]\s*["']?[A-Za-z0-9_\-]{8,}/i
    ].freeze

    class InvalidPlan < ArgumentError; end

    module_function

    def plan_file(path)
      JSON.parse(File.read(path, encoding: "utf-8"))
    end

    def run_file(path)
      JSON.parse(File.read(path, encoding: "utf-8"))
    end

    def digest_file(path)
      Digest::SHA256.file(path).hexdigest
    end

    def plan_digest(plan)
      RailsFormal::StableDigest.sha256(plan)
    end

    def canonical_json(value)
      RailsFormal::StableDigest.canonical_json(value)
    end

    # See ML50Evidence.timestamp: reproducible runs set SOURCE_DATE_EPOCH.
    def timestamp
      epoch = ENV["SOURCE_DATE_EPOCH"]
      return Time.at(Integer(epoch)).utc.iso8601 if epoch && !epoch.empty?

      Time.now.utc.iso8601
    rescue ArgumentError
      Time.now.utc.iso8601
    end

    # Structural validation. It is intentionally separate from run evaluation:
    # a plan can be reviewed before any execution evidence exists.
    def check_plan(plan)
      raise InvalidPlan, "CI plan must be an object" unless plan.is_a?(Hash)
      unless plan["schema_version"] == SCHEMA_VERSION && plan["kind"] == PLAN_KIND
        raise InvalidPlan,
              "unsupported ML50 CI plan schema #{plan['schema_version'].inspect}; expected #{SCHEMA_VERSION}"
      end
      generator = plan["generator_version"].to_s
      raise InvalidPlan, "CI plan needs generator_version" if generator.empty?

      toolchains = validate_toolchains!(plan)
      languages = validate_languages!(plan, toolchains)
      matrix = validate_matrix!(plan, languages)
      cache = validate_cache!(plan)
      jobs = validate_jobs!(plan)
      release = validate_release_gate!(plan, jobs, matrix, cache)
      policy = validate_license_policy!(plan)
      sbom = validate_sbom_policy!(plan)

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_ml50_ci_plan_report",
        "ok" => true,
        "status" => "valid",
        "plan_digest" => plan_digest(plan),
        "generator_version" => generator,
        "toolchain_count" => toolchains.length,
        "language_count" => languages.length,
        "matrix_count" => matrix.length,
        "required_matrix_count" => matrix.count { |row| row["required"] },
        "required_jobs" => release.fetch("required_jobs"),
        "scans" => release.fetch("scans").map { |item| item.fetch("id") },
        "cache" => {
          "namespace" => cache.fetch("namespace"),
          "generator_version" => cache.fetch("generator_version"),
          "key_inputs" => cache.fetch("key_inputs"),
          "invalidation_inputs" => cache.fetch("invalidation_inputs")
        },
        "license_policy" => policy,
        "sbom_policy" => sbom,
        "blockers" => []
      }
    end

    def validate_plan!(plan)
      report = check_plan(plan)
      report
    rescue InvalidPlan, KeyError, NoMethodError, TypeError, ArgumentError => error
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_ml50_ci_plan_report",
        "ok" => false,
        "status" => "invalid",
        "blockers" => [error.message]
      }
    end

    def validate_toolchains!(plan)
      toolchains = plan["toolchains"]
      raise InvalidPlan, "CI plan toolchains must be a nonempty array" unless
        toolchains.is_a?(Array) && !toolchains.empty?

      seen = {}
      toolchains.map do |entry|
        raise InvalidPlan, "toolchain entries must be objects" unless entry.is_a?(Hash)
        id = entry["id"].to_s
        raise InvalidPlan, "toolchain id is required" if id.strip.empty?
        raise InvalidPlan, "duplicate toolchain #{id}" if seen.key?(id)

        seen[id] = true
        %w[version pin_sha256].each do |field|
          value = entry[field]
          raise InvalidPlan, "toolchain #{id} needs #{field}" unless value.is_a?(String) && !value.strip.empty?
        end
        unless entry["pin_sha256"].match?(HASH_PATTERN)
          raise InvalidPlan, "toolchain #{id} pin_sha256 must be a SHA-256"
        end
        {
          "id" => id, "version" => entry["version"], "pin_sha256" => entry["pin_sha256"],
          "source" => entry["source"]
        }
      end
    end

    def validate_languages!(plan, toolchains)
      languages = plan["languages"]
      raise InvalidPlan, "CI plan languages must be a nonempty object" unless
        languages.is_a?(Hash) && !languages.empty?
      ids = toolchains.map { |entry| entry.fetch("id") }
      languages.each do |language, profile|
        raise InvalidPlan, "language profile #{language.inspect} must be an object" unless profile.is_a?(Hash)
        directions = profile["supported_directions"]
        unless directions.is_a?(Array) && !directions.empty? && (directions - DIRECTIONS).empty?
          raise InvalidPlan, "language #{language} needs valid supported_directions"
        end
        required = profile["toolchain_ids"]
        unless required.is_a?(Array) && !required.empty? && (required - ids).empty?
          raise InvalidPlan, "language #{language} references undeclared toolchains"
        end
      end
      languages
    end

    def validate_matrix!(plan, languages)
      matrix = plan["matrix"]
      raise InvalidPlan, "CI plan matrix must be a nonempty array" unless
        matrix.is_a?(Array) && !matrix.empty?
      seen = {}
      rows = matrix.map do |row|
        raise InvalidPlan, "matrix rows must be objects" unless row.is_a?(Hash)

        id = row["id"].to_s
        raise InvalidPlan, "matrix row id is required" if id.strip.empty?
        raise InvalidPlan, "duplicate matrix row #{id}" if seen.key?(id)

        seen[id] = true
        language = row["language"].to_s
        direction = row["direction"].to_s
        profile = languages[language]
        raise InvalidPlan, "matrix row #{id}: undeclared language #{language.inspect}" unless profile
        unless DIRECTIONS.include?(direction) && profile["supported_directions"].include?(direction)
          raise InvalidPlan, "matrix row #{id}: unsupported direction #{direction.inspect}"
        end
        unless row["platform"].is_a?(String) && !row["platform"].strip.empty?
          raise InvalidPlan, "matrix row #{id}: platform is required"
        end
        tools = row["toolchain_ids"]
        unless tools.is_a?(Array) && !tools.empty? &&
               (tools - profile["toolchain_ids"]).empty?
          raise InvalidPlan, "matrix row #{id}: toolchain_ids must be declared by the language profile"
        end
        unless [true, false].include?(row["required"])
          raise InvalidPlan, "matrix row #{id}: required must be true or false"
        end
        {
          "id" => id, "language" => language, "direction" => direction,
          "platform" => row["platform"], "profile" => row["profile"] || "default",
          "toolchain_ids" => tools, "required" => row["required"]
        }
      end
      languages.each do |language, profile|
        profile.fetch("supported_directions").each do |direction|
          unless rows.any? { |row| row["language"] == language && row["direction"] == direction && row["required"] }
            raise InvalidPlan, "required matrix coverage is missing for #{language}/#{direction}"
          end
        end
      end
      rows
    end

    def validate_cache!(plan)
      cache = plan["cache"]
      raise InvalidPlan, "CI plan cache must be an object" unless cache.is_a?(Hash)
      %w[namespace generator_version].each do |field|
        value = cache[field]
        raise InvalidPlan, "cache #{field} is required" unless value.is_a?(String) && !value.strip.empty?
      end
      key_inputs = cache["key_inputs"]
      unless key_inputs.is_a?(Array) && !key_inputs.empty? &&
             key_inputs.all? { |value| value.is_a?(String) && !value.strip.empty? } &&
             key_inputs.uniq.length == key_inputs.length
        raise InvalidPlan, "cache key_inputs must be a unique nonempty string array"
      end
      missing = REQUIRED_CACHE_KEY_INPUTS - key_inputs
      raise InvalidPlan, "cache key_inputs are missing #{missing.join(', ')}" unless missing.empty?

      invalidation = cache["invalidation_inputs"]
      unless invalidation.is_a?(Array) && !invalidation.empty? &&
             (invalidation - key_inputs).empty?
        raise InvalidPlan, "cache invalidation_inputs must be a subset of key_inputs"
      end
      restore = cache["restore_keys"] || []
      raise InvalidPlan, "cache restore_keys must be an array" unless restore.is_a?(Array)

      {
        "namespace" => cache["namespace"], "generator_version" => cache["generator_version"],
        "key_inputs" => key_inputs, "invalidation_inputs" => invalidation,
        "restore_keys" => restore
      }
    end

    def validate_jobs!(plan)
      jobs = plan["jobs"]
      raise InvalidPlan, "CI plan jobs must be a nonempty array" unless
        jobs.is_a?(Array) && !jobs.empty?
      seen = {}
      rows = jobs.map do |job|
        raise InvalidPlan, "job entries must be objects" unless job.is_a?(Hash)
        id = job["id"].to_s
        raise InvalidPlan, "job id is required" if id.strip.empty?
        raise InvalidPlan, "duplicate job #{id}" if seen.key?(id)

        seen[id] = true
        unless [true, false].include?(job["required"])
          raise InvalidPlan, "job #{id}: required must be true or false"
        end
        produces = job["produces"]
        unless produces.is_a?(Array) && !produces.empty? &&
               produces.all? { |path| path.is_a?(String) && !path.strip.empty? }
          raise InvalidPlan, "job #{id}: produces must be a nonempty path array"
        end
        command = job["command"]
        unless command.is_a?(Array) && !command.empty? &&
               command.all? { |part| part.is_a?(String) && !part.strip.empty? }
          raise InvalidPlan, "job #{id}: command must be a nonempty argv array"
        end
        {
          "id" => id, "required" => job["required"], "produces" => produces,
          "command" => command, "timeout_minutes" => job["timeout_minutes"],
          "matrix" => Array(job["matrix"]), "scan" => job["scan"]
        }
      end
      matrix_ids = Array(plan["matrix"]).map { |row| row["id"] }
      rows.each do |job|
        unknown = job.fetch("matrix") - matrix_ids
        raise InvalidPlan, "job #{job['id']} references unknown matrix rows: #{unknown.join(', ')}" unless
          unknown.empty?
      end
      rows
    end

    def validate_release_gate!(plan, jobs, matrix, cache)
      release = plan["release_gate"]
      raise InvalidPlan, "release_gate must be an object" unless release.is_a?(Hash)
      by_id = jobs.to_h { |job| [job.fetch("id"), job] }
      required_jobs = release["required_jobs"]
      unless required_jobs.is_a?(Array) && !required_jobs.empty? &&
             required_jobs.uniq.length == required_jobs.length
        raise InvalidPlan, "release_gate.required_jobs must be a unique nonempty array"
      end
      missing = required_jobs - by_id.keys
      raise InvalidPlan, "release_gate references undeclared jobs: #{missing.join(', ')}" unless missing.empty?
      optional = required_jobs.reject { |id| by_id.fetch(id).fetch("required") }
      raise InvalidPlan, "release_gate lists optional jobs as required: #{optional.join(', ')}" unless optional.empty?
      omitted_required = jobs.select { |job| job.fetch("required") }.map { |job| job.fetch("id") } - required_jobs
      unless omitted_required.empty?
        raise InvalidPlan, "required jobs are missing from release_gate: #{omitted_required.join(', ')}"
      end

      matrix_ids = matrix.map { |row| row.fetch("id") }
      matrix.each do |row|
        covered = required_jobs.any? do |job_id|
          by_id.fetch(job_id).fetch("matrix").include?(row.fetch("id"))
        end
        next unless row["required"] && !covered

        raise InvalidPlan, "required matrix row #{row['id']} is not covered by a required job"
      end
      unknown_matrix = required_jobs.flat_map { |job_id| by_id.fetch(job_id).fetch("matrix") } - matrix_ids
      unless unknown_matrix.empty?
        raise InvalidPlan, "release jobs reference undeclared matrix rows: #{unknown_matrix.join(', ')}"
      end

      artifacts = release["required_artifacts"] || []
      raise InvalidPlan, "release_gate.required_artifacts must be an array" unless artifacts.is_a?(Array)
      artifacts.each do |artifact|
        unless artifact.is_a?(Hash) && artifact["path"].is_a?(String) && !artifact["path"].strip.empty?
          raise InvalidPlan, "release_gate.required_artifacts entries need a path"
        end
        if artifact["sha256"] && !artifact["sha256"].to_s.match?(HASH_PATTERN)
          raise InvalidPlan, "release_gate required artifact #{artifact['path']} has an invalid SHA-256"
        end
        next if required_jobs.count { |id| by_id.fetch(id).fetch("produces").include?(artifact["path"]) } == 1

        raise InvalidPlan, "required artifact #{artifact['path']} must have one required producer"
      end

      scans = release["scans"]
      raise InvalidPlan, "release_gate.scans must be an array" unless scans.is_a?(Array)
      scan_ids = scans.map { |scan| scan.is_a?(Hash) ? scan["id"] : nil }
      missing_scans = REQUIRED_SCANS - scan_ids
      raise InvalidPlan, "release_gate.scans is missing #{missing_scans.join(', ')}" unless missing_scans.empty?
      scans.each do |scan|
        unless scan.is_a?(Hash) && scan["job"].is_a?(String) && by_id.key?(scan["job"])
          raise InvalidPlan, "scan job is not declared: #{scan.inspect}"
        end
        unless required_jobs.include?(scan["job"])
          raise InvalidPlan, "scan job #{scan['job']} must be a required release job"
        end
      end

      cache_inputs = cache.fetch("invalidation_inputs")
      %w[toolchains profile source_digest contract_digest].each do |input|
        raise InvalidPlan, "cache cannot invalidate on #{input}" unless cache_inputs.include?(input)
      end

      {
        "required_jobs" => required_jobs,
        "required_artifacts" => artifacts,
        "scans" => scans,
        "matrix_required" => matrix.select { |row| row["required"] }.map { |row| row["id"] }
      }
    end

    def validate_license_policy!(plan)
      policy = plan["license_policy"]
      raise InvalidPlan, "license_policy must be an object" unless policy.is_a?(Hash)
      allow = policy["allow"]
      deny = policy["deny"] || []
      unless allow.is_a?(Array) && !allow.empty? &&
             allow.all? { |value| value.is_a?(String) && !value.strip.empty? }
        raise InvalidPlan, "license_policy.allow must be a nonempty string array"
      end
      raise InvalidPlan, "license_policy.deny must be an array" unless deny.is_a?(Array)
      overlap = allow & deny
      raise InvalidPlan, "licenses are both allowed and denied: #{overlap.join(', ')}" unless overlap.empty?

      { "allow" => allow, "deny" => deny }
    end

    def validate_sbom_policy!(plan)
      policy = plan["sbom_policy"]
      raise InvalidPlan, "sbom_policy must be an object" unless policy.is_a?(Hash)
      format = policy["format"].to_s
      raise InvalidPlan, "sbom_policy.format is required" if format.empty?
      %w[require_license require_versions].each do |field|
        raise InvalidPlan, "sbom_policy.#{field} must be true or false" unless
          [true, false].include?(policy[field])
      end
      { "format" => format, "require_license" => policy["require_license"],
        "require_versions" => policy["require_versions"] }
    end

    def toolchain_pins(plan, ids)
      by_id = Array(plan["toolchains"]).to_h { |entry| [entry.fetch("id"), entry] }
      ids.map do |id|
        entry = by_id[id]
        raise InvalidPlan, "unknown toolchain #{id.inspect}" unless entry
        {
          "id" => entry.fetch("id"), "version" => entry.fetch("version"),
          "pin_sha256" => entry.fetch("pin_sha256"), "source" => entry["source"]
        }
      end.sort_by { |entry| entry.fetch("id") }
    end

    def matrix_row(plan, row)
      unless row.is_a?(Hash) && row["language"].is_a?(String) && row["direction"].is_a?(String)
        raise InvalidPlan, "matrix row must declare language and direction"
      end
      profile = plan.dig("languages", row["language"])
      raise InvalidPlan, "undeclared language #{row['language'].inspect}" unless profile
      unless profile["supported_directions"].include?(row["direction"])
        raise InvalidPlan, "unsupported direction #{row['direction'].inspect} for #{row['language']}"
      end
      {
        "language" => row["language"],
        "direction" => row["direction"],
        "platform" => row["platform"],
        "profile" => row["profile"] || "default",
        "toolchain_ids" => row["toolchain_ids"] || profile["toolchain_ids"]
      }
    end

    # The cache key is content-addressed. Every input named by the plan's
    # key_inputs influences the digest; a change to the toolchain pin, profile,
    # source, contract, language or direction therefore cannot reuse old
    # evidence.
    def cache_key(plan:, row:, source_digest:, contract_digest:, profile: nil)
      selected = matrix_row(plan, row)
      profile ||= selected["profile"]
      unless source_digest.to_s.match?(HASH_PATTERN) && contract_digest.to_s.match?(HASH_PATTERN)
        raise InvalidPlan, "cache key needs SHA-256 source and contract digests"
      end
      payload = {
        "namespace" => plan.dig("cache", "namespace"),
        "generator_version" => plan.dig("cache", "generator_version"),
        "language" => selected["language"],
        "direction" => selected["direction"],
        "platform" => selected["platform"],
        "profile" => profile,
        "toolchains" => toolchain_pins(plan, selected["toolchain_ids"]),
        "source_digest" => source_digest,
        "contract_digest" => contract_digest
      }
      Digest::SHA256.hexdigest(canonical_json(payload))
    end

    def cache_invalidation_report(plan:, previous_plan:, row:, previous_source_digest:,
                                  previous_contract_digest:, previous_profile: nil,
                                  current_source_digest:, current_contract_digest:,
                                  current_profile: nil)
      old_row, new_row = [previous_plan, plan].map do |version|
        next row unless row["id"]
        version.fetch("matrix").find { |item| item["id"] == row["id"] } ||
          raise(InvalidPlan, "matrix row #{row['id']} is not present in both plans")
      end
      previous_key = cache_key(
        plan: previous_plan, row: old_row, source_digest: previous_source_digest,
        contract_digest: previous_contract_digest, profile: previous_profile
      )
      current_key = cache_key(
        plan: plan, row: new_row, source_digest: current_source_digest,
        contract_digest: current_contract_digest, profile: current_profile
      )
      reasons = []
      reasons << "toolchain pins changed" unless toolchain_pins(previous_plan, selected_toolchain_ids(previous_plan, old_row)) ==
                                                    toolchain_pins(plan, selected_toolchain_ids(plan, new_row))
      reasons << "profile changed" unless (previous_profile || old_row["profile"]) == (current_profile || new_row["profile"])
      reasons << "matrix target changed" unless old_row.values_at("language", "direction", "platform") ==
                                                new_row.values_at("language", "direction", "platform")
      reasons << "source digest changed" unless previous_source_digest == current_source_digest
      reasons << "contract digest changed" unless previous_contract_digest == current_contract_digest
      reasons << "cache namespace or generator changed" unless
        previous_plan.dig("cache", "namespace") == plan.dig("cache", "namespace") &&
        previous_plan.dig("cache", "generator_version") == plan.dig("cache", "generator_version")
      {
        "status" => previous_key == current_key ? "reusable" : "invalidated",
        "previous_key" => previous_key,
        "current_key" => current_key,
        "reasons" => reasons,
        "blockers" => []
      }
    end

    def selected_toolchain_ids(plan, row)
      matrix_row(plan, row).fetch("toolchain_ids")
    end

    def cache_entry_check(plan:, entry:, row:, source_digest:, contract_digest:, profile: nil, root: nil)
      expected = cache_key(
        plan: plan, row: row, source_digest: source_digest,
        contract_digest: contract_digest, profile: profile
      )
      blockers = []
      unless entry.is_a?(Hash) && entry["kind"] == CACHE_ENTRY_KIND &&
             entry["schema_version"] == SCHEMA_VERSION
        return {
          "status" => "failed", "expected_key" => expected, "entry_key" => nil,
          "blockers" => [{ "kind" => "cache_entry_schema", "reason" => "unsupported cache entry schema" }]
        }
      end
      mode = entry["mode"].to_s
      unless %w[hit miss].include?(mode)
        blockers << { "kind" => "cache_entry_schema", "reason" => "cache mode must be hit or miss" }
      end
      if entry["key"].to_s != expected
        blockers << {
          "kind" => "cache_key_mismatch",
          "reason" => "cache entry key #{entry['key'].inspect} is not the expected #{expected}"
        }
      end
      outputs = entry["outputs"] || []
      unless outputs.is_a?(Array) && !outputs.empty?
        blockers << { "kind" => "cache_entry_schema", "reason" => "cache outputs must be a nonempty array" }
        outputs = []
      end
      outputs.each do |output|
        unless output.is_a?(Hash) && output["path"].is_a?(String) &&
               output["sha256"].to_s.match?(HASH_PATTERN)
          blockers << { "kind" => "cache_entry_schema", "reason" => "cache output needs path and SHA-256" }
          next
        end
        next unless root

        absolute = artifact_path(root, output["path"])
        unless absolute
          blockers << {
            "kind" => "cache_poisoned",
            "reason" => "cache output is missing from the checkout: #{output['path']}"
          }
          next
        end
        next if digest_file(absolute) == output["sha256"]

        blockers << {
          "kind" => "cache_poisoned",
          "reason" => "cache output digest does not match the cached manifest: #{output['path']}"
        }
      end
      {
        "status" => blockers.empty? ? (mode == "hit" ? "hit" : "miss") : "failed",
        "expected_key" => expected,
        "entry_key" => entry["key"],
        "mode" => mode,
        "outputs" => outputs,
        "blockers" => blockers
      }
    end

    def validate_run!(run, plan, root: Dir.pwd)
      raise InvalidPlan, "CI run evidence must be an object" unless run.is_a?(Hash)
      unless run["schema_version"] == SCHEMA_VERSION && run["kind"] == RUN_KIND
        raise InvalidPlan, "unsupported ML50 CI run schema"
      end
      raise InvalidPlan, "CI run needs a commit" unless run["commit"].to_s.match?(COMMIT_PATTERN)
      jobs = run["jobs"]
      raise InvalidPlan, "CI run jobs must be a nonempty array" unless
        jobs.is_a?(Array) && !jobs.empty?

      if run["matrix"]
        row = matrix_row(plan, run["matrix"])
        unless plan.fetch("matrix").any? { |item| matrix_row(plan, item) == row &&
            (!run["matrix"].key?("id") || run["matrix"]["id"] == item["id"]) }
          raise InvalidPlan, "CI run matrix row differs from the declared toolchains, platform or profile"
        end
        raise InvalidPlan, "CI run profile differs from its matrix" if run.key?("profile") && run["profile"] != row["profile"]
      end
      planned_toolchains = Array(plan["toolchains"]).to_h { |entry| [entry.fetch("id"), entry] }
      observed = run["toolchain"]
      raise InvalidPlan, "CI run toolchain must be an object" unless observed.is_a?(Hash)
      observed.each do |id, version|
        planned = planned_toolchains[id]
        raise InvalidPlan, "CI run uses undeclared toolchain #{id.inspect}" unless planned
        next if version == planned["version"]

        raise InvalidPlan, "CI run toolchain #{id} #{version.inspect} != plan #{planned['version'].inspect}"
      end
      required_tools = run["matrix"] ? row["toolchain_ids"] : planned_toolchains.keys
      missing = required_tools - observed.keys
      raise InvalidPlan, "CI run does not record toolchains: #{missing.join(', ')}" unless missing.empty?

      seen = {}
      jobs.each do |job|
        raise InvalidPlan, "CI run jobs must be objects" unless job.is_a?(Hash)
        id = job["id"].to_s
        raise InvalidPlan, "CI run job needs an id" if id.strip.empty?
        raise InvalidPlan, "duplicate CI run job #{id}" if seen.key?(id)

        seen[id] = true
        conclusion = job["conclusion"].to_s
        unless (SUCCESS_CONCLUSIONS + FAILURE_CONCLUSIONS).include?(conclusion)
          raise InvalidPlan, "CI run job #{id}: unknown conclusion #{conclusion.inspect}"
        end
        steps = job.fetch("steps", [])
        raise InvalidPlan, "CI run job #{id}: steps must be an array" unless steps.is_a?(Array)
        steps.each do |step|
          unless step.is_a?(Hash) && step["name"].is_a?(String) && !step["name"].strip.empty? &&
                 (SUCCESS_CONCLUSIONS + FAILURE_CONCLUSIONS).include?(step["conclusion"].to_s)
            raise InvalidPlan, "CI run job #{id}: invalid step #{step.inspect}"
          end
        end
        artifacts = job.fetch("artifacts", [])
        raise InvalidPlan, "CI run job #{id}: artifacts must be an array" unless artifacts.is_a?(Array)
        artifacts.each { |artifact| verify_artifact_binding!(artifact, root, "job #{id}") }
      end
      extras = run.fetch("artifacts", [])
      raise InvalidPlan, "run artifacts must be an array" unless extras.is_a?(Array)
      extras.each { |artifact| verify_artifact_binding!(artifact, root, "run") }
      validate_cache_binding!(run, plan, root)
      additional_rows(run).each do |entry|
        validate_cache_binding!(run.merge(entry).merge("profile" => entry["matrix"]["profile"]), plan, root)
      end
      true
    end

    def additional_rows(run)
      rows = run.fetch("additional_rows", [])
      raise InvalidPlan, "additional_rows must be an array" unless rows.is_a?(Array)
      seen = [run.dig("matrix", "id")]
      rows.each do |entry|
        unless entry.is_a?(Hash) && entry.keys.sort == %w[cache matrix] &&
               entry["matrix"].is_a?(Hash) && entry["matrix"]["id"].is_a?(String) &&
               !entry["matrix"]["id"].empty? && !seen.include?(entry["matrix"]["id"]) &&
               entry["cache"].is_a?(Hash) && entry["cache"]["key"].to_s.match?(HASH_PATTERN) &&
               entry["cache"]["outputs"].is_a?(Array) && entry["cache"]["outputs"].any? &&
               entry["cache"]["outputs"].all? { |o| o.is_a?(Hash) && o["path"].is_a?(String) && o["sha256"].to_s.match?(HASH_PATTERN) }
          raise InvalidPlan, "invalid or duplicate additional matrix row"
        end
        seen << entry["matrix"]["id"]
      end
      rows
    end

    def validate_cache_binding!(run, plan, root = Dir.pwd)
      cache = run["cache"]
      return true unless run.key?("cache")

      raise InvalidPlan, "CI run cache must be an object" unless cache.is_a?(Hash)
      mode = cache["mode"].to_s
      raise InvalidPlan, "CI run cache mode must be hit or miss" unless %w[hit miss].include?(mode)
      row = run["matrix"]
      raise InvalidPlan, "CI run cache needs the matrix row" unless row
      expected = cache_key(
        plan: plan, row: row,
        source_digest: run["source_digest"].to_s,
        contract_digest: run["contract_digest"].to_s,
        profile: run["profile"]
      )
      unless cache["key"].to_s == expected
        raise InvalidPlan,
              "CI run cache key #{cache['key'].inspect} is not the expected #{expected}"
      end
      outputs = cache["outputs"]
      raise InvalidPlan, "cache needs nonempty outputs" unless outputs.is_a?(Array) && !outputs.empty?
      outputs.each do |output|
        verify_artifact_binding!(output, root, "cache")
      end
      raise InvalidPlan, "duplicate cache output" unless outputs.uniq { |item| item["path"] }.size == outputs.size
      true
    end

    def artifact_path(root, relative)
      return unless relative.is_a?(String) && !relative.empty?
      return if relative.include?("\\") || relative.include?(":") || relative.include?("\0")
      base = File.realpath(root)
      path = base
      relative.split("/", -1).each do |part|
        return if ["", ".", ".."].include?(part)
        path = File.join(path, part)
        return if File.symlink?(path)
      end
      path if File.file?(path) && File.realpath(path).start_with?("#{base}/")
    rescue SystemCallError
      nil
    end

    def verify_artifact_binding!(artifact, root, label)
      unless artifact.is_a?(Hash) && artifact["path"].is_a?(String) &&
             artifact["sha256"].to_s.match?(HASH_PATTERN)
        raise InvalidPlan, "#{label}: artifact needs path and SHA-256"
      end
      return true if root.nil?

      absolute = artifact_path(root, artifact["path"])
      unless absolute
        raise InvalidPlan, "#{label}: artifact is missing: #{artifact['path']}"
      end
      return true if digest_file(absolute) == artifact["sha256"]

      raise InvalidPlan, "#{label}: artifact digest is stale or tampered: #{artifact['path']}"
    end

    # Cold/warm reproducibility. The projection intentionally excludes run IDs,
    # timestamps and cache mode; only the semantic evidence must match.
    def evidence_projection(run)
      raise InvalidPlan, "run evidence must be an object" unless run.is_a?(Hash)

      matrix = run["matrix"]
      matrix = if matrix.is_a?(Hash)
                 {
                   "language" => matrix["language"], "direction" => matrix["direction"],
                   "platform" => matrix["platform"], "profile" => matrix["profile"],
                   "toolchain_ids" => matrix["toolchain_ids"]
                 }
               end
      jobs = Array(run["jobs"]).map do |job|
        {
          "id" => job["id"],
          "conclusion" => job["conclusion"],
          "steps" => Array(job["steps"]).map { |step| step.slice("name", "conclusion", "matrix_id") },
          "artifacts" => Array(job["artifacts"]).map do |artifact|
            { "path" => artifact["path"], "sha256" => artifact["sha256"] }
          end.sort_by { |artifact| artifact["path"].to_s }
        }
      end.sort_by { |job| job["id"].to_s }
      {
        "commit" => run["commit"],
        "matrix" => matrix,
        "additional_rows" => additional_rows(run).map do |entry|
          { "matrix" => entry["matrix"], "key" => entry["cache"]["key"],
            "outputs" => entry["cache"]["outputs"].sort_by { |output| output.fetch("path") } }
        end.sort_by { |entry| entry["matrix"]["id"] },
        "toolchain" => run["toolchain"],
        # Cache identity is semantic: a cold miss and warm hit only reproduce
        # each other when they were computed from the same source/contract and
        # therefore carry the same content-addressed cache key.
        "source_digest" => run["source_digest"],
        "contract_digest" => run["contract_digest"],
        "profile" => run["profile"],
        "cache_key" => run["cache"].is_a?(Hash) ? run["cache"]["key"] : nil,
        "cache_outputs" => Array(run.dig("cache", "outputs")).map { |out| out.slice("path", "sha256") }
                                                              .sort_by { |out| out["path"].to_s },
        "jobs" => jobs,
        "artifacts" => Array(run["artifacts"]).map do |artifact|
          { "path" => artifact["path"], "sha256" => artifact["sha256"] }
        end.sort_by { |artifact| artifact["path"].to_s },
        "evidence_digest" => run["evidence_digest"]
      }
    end

    def evidence_digest(run)
      Digest::SHA256.hexdigest(canonical_json(evidence_projection(run)))
    end

    def reproducibility_report(cold:, warm:)
      [cold, warm].each do |run|
        unless run.is_a?(Hash) && run["kind"] == RUN_KIND && run["schema_version"] == SCHEMA_VERSION &&
               run["commit"].to_s.match?(COMMIT_PATTERN) && run["jobs"].is_a?(Array) && run["jobs"].any? &&
               run["cache"].is_a?(Hash) && run["cache"]["outputs"].is_a?(Array) &&
               run["cache"]["outputs"].any? && run["cache"]["key"].to_s.match?(HASH_PATTERN) &&
               %w[source_digest contract_digest].all? { |key| run[key].to_s.match?(HASH_PATTERN) }
          raise InvalidPlan, "reproduction requires complete CI run records with cache outputs"
        end
      end
      cold_digest = evidence_digest(cold)
      warm_digest = evidence_digest(warm)
      blockers = []
      if cold_digest != warm_digest
        blockers << {
          "kind" => "reproducibility_mismatch",
          "reason" => "cache-miss and cache-hit evidence digests differ (#{cold_digest[0, 12]} != #{warm_digest[0, 12]})"
        }
      end
      cold_cache = cold["cache"].is_a?(Hash) ? cold["cache"]["mode"] : nil
      warm_cache = warm["cache"].is_a?(Hash) ? warm["cache"]["mode"] : nil
      [cold, warm].zip(%w[miss hit]).each do |record, mode|
        additional_rows(record).each do |entry|
          next if entry["cache"]["mode"] == mode

          blockers << { "kind" => "cache_mode", "reason" => "#{entry['matrix']['id']} must record a cache #{mode}" }
        end
      end
      cold_key = cold["cache"].is_a?(Hash) ? cold["cache"]["key"].to_s : ""
      warm_key = warm["cache"].is_a?(Hash) ? warm["cache"]["key"].to_s : ""
      blockers << { "kind" => "cache_mode", "reason" => "cold run must be a cache miss" } unless cold_cache == "miss"
      blockers << { "kind" => "cache_mode", "reason" => "warm run must be a cache hit" } unless warm_cache == "hit"
      blockers << { "kind" => "cache_key", "reason" => "cold run must record a cache key" } if cold_key.empty?
      blockers << { "kind" => "cache_key", "reason" => "warm run must record a cache key" } if warm_key.empty?
      if !cold_key.empty? && !warm_key.empty? && cold_key != warm_key
        blockers << {
          "kind" => "reproducibility_mismatch",
          "reason" => "cache-miss and cache-hit cache keys differ (#{cold_key[0, 12]} != #{warm_key[0, 12]})"
        }
      end
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_ml50_reproducibility_report",
        "status" => blockers.empty? ? "reproduced" : "failed",
        "cold_digest" => cold_digest,
        "warm_digest" => warm_digest,
        "cold_cache_mode" => cold_cache,
        "warm_cache_mode" => warm_cache,
        "blockers" => blockers
      }
    end

    def scan_sbom(sbom:, policy:)
      blockers = []
      if sbom.is_a?(Hash) && sbom.key?("spdxVersion")
        unless sbom.eql?(ML50Inventory.spdx)
          return { "status" => "failed", "component_count" => 0, "components" => [], "license_counts" => {},
                   "blockers" => [{ "kind" => "sbom_drift", "reason" => "SPDX differs from locked inventory" }] }
        end
        sbom = { "kind" => SBOM_KIND, "schema_version" => SCHEMA_VERSION, "format" => "spdx-json",
                 "components" => ML50Inventory.components }
      end
      unless sbom.is_a?(Hash) && sbom["kind"] == SBOM_KIND && sbom["schema_version"] == SCHEMA_VERSION
        return {
          "schema_version" => SCHEMA_VERSION,
          "kind" => "rails_formal_ml50_sbom_scan",
          "status" => "failed",
          "components" => [],
          "blockers" => [{ "kind" => "sbom_schema", "reason" => "unsupported SBOM schema" }]
        }
      end
      components = sbom["components"]
      unless components.is_a?(Array) && !components.empty?
        blockers << { "kind" => "sbom_empty", "reason" => "SBOM has no components" }
        components = []
      end
      allow = Array(policy.dig("allow"))
      deny = Array(policy.dig("deny"))
      if policy["format"] && sbom["format"] != policy["format"]
        blockers << { "kind" => "sbom_format", "reason" => "SBOM format differs from the plan" }
      end
      rows = components.filter_map do |component|
        unless component.is_a?(Hash)
          blockers << { "kind" => "sbom_component", "reason" => "component must be an object" }
          next
        end
        name = component["name"].to_s
        version = component["version"].to_s
        licenses = Array(component["license"]).compact.map(&:to_s).reject(&:empty?)
        blockers << { "kind" => "sbom_component", "reason" => "component has no name" } if name.empty?
        if policy.fetch("require_versions", true) && version.empty?
          blockers << { "kind" => "sbom_version", "reason" => "component #{name} has no version" }
        end
        if licenses.empty?
          blockers << { "kind" => "sbom_license", "reason" => "component #{name} has no license" } if
            policy.fetch("require_license", true)
        else
          result = evaluate_component_licenses(licenses, allow: allow, deny: deny, component: name)
          blockers.concat(result.fetch(:blockers)) unless result.fetch(:ok)
        end
        { "name" => name, "version" => version, "license" => licenses }
      end
      license_counts = rows.flat_map { |row| row.fetch("license") }.tally
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_ml50_sbom_scan",
        "status" => blockers.empty? ? "passed" : "failed",
        "component_count" => rows.length,
        "license_counts" => license_counts,
        "components" => rows,
        "blockers" => blockers
      }
    end

    SPDX_ID = /\A[A-Za-z0-9.+_-]+\z/
    SPDX_KEYWORDS = %w[AND OR WITH].freeze

    def evaluate_component_licenses(licenses, allow:, deny:, component:)
      results = licenses.map do |expr|
        evaluate_license_expression(expr, allow: allow, deny: deny, component: component)
      end
      return { ok: true, blockers: [] } if results.any? { |res| res.fetch(:ok) }

      { ok: false, blockers: deduplicate_blockers(results.flat_map { |res| res.fetch(:blockers) }) }
    end

    def evaluate_license_expression(expr, allow:, deny:, component:)
      tokens = tokenize_spdx(expr.to_s)
      raise InvalidPlan, "empty SPDX expression" if tokens.empty?

      state = { tokens: tokens, pos: 0 }
      ast = parse_spdx_or(state)
      raise InvalidPlan, "unexpected token #{tokens[state[:pos]].inspect}" unless state[:pos] == tokens.length

      eval_spdx_ast(ast, allow: allow, deny: deny, component: component)
    rescue InvalidPlan
      {
        ok: false,
        blockers: [{
          "kind" => "license_unapproved",
          "reason" => "component #{component} has invalid SPDX license expression #{expr.inspect}"
        }]
      }
    end

    def tokenize_spdx(expr)
      expr.scan(/[()]|[^\s()]+/)
    end

    def parse_spdx_or(state)
      node = parse_spdx_and(state)
      while state[:tokens][state[:pos]] == "OR"
        state[:pos] += 1
        node = [:or, node, parse_spdx_and(state)]
      end
      node
    end

    def parse_spdx_and(state)
      node = parse_spdx_primary(state)
      while state[:tokens][state[:pos]] == "AND"
        state[:pos] += 1
        node = [:and, node, parse_spdx_primary(state)]
      end
      node
    end

    def parse_spdx_primary(state)
      token = state[:tokens][state[:pos]]
      raise InvalidPlan, "unexpected end of SPDX expression" unless token

      if token == "("
        state[:pos] += 1
        node = parse_spdx_or(state)
        raise InvalidPlan, "unclosed parenthesis" unless state[:tokens][state[:pos]] == ")"
        state[:pos] += 1
        return node
      end

      raise InvalidPlan, "invalid license token #{token.inspect}" unless
        token.match?(SPDX_ID) && !SPDX_KEYWORDS.include?(token)

      state[:pos] += 1
      if state[:tokens][state[:pos]] == "WITH"
        state[:pos] += 1
        exception = state[:tokens][state[:pos]]
        raise InvalidPlan, "invalid exception token #{exception.inspect}" unless
          exception && exception.match?(SPDX_ID) && !SPDX_KEYWORDS.include?(exception)

        state[:pos] += 1
        return [:id, "#{token} WITH #{exception}"]
      end
      [:id, token]
    end

    def eval_spdx_ast(node, allow:, deny:, component:)
      case node.first
      when :id
        license = node[1]
        if deny.include?(license)
          { ok: false, blockers: [{ "kind" => "license_denied", "reason" => "component #{component} uses denied license #{license}" }] }
        elsif allow.include?(license)
          { ok: true, blockers: [] }
        else
          { ok: false, blockers: [{ "kind" => "license_unapproved", "reason" => "component #{component} uses unapproved license #{license}" }] }
        end
      when :or
        left = eval_spdx_ast(node[1], allow: allow, deny: deny, component: component)
        right = eval_spdx_ast(node[2], allow: allow, deny: deny, component: component)
        if left[:ok] || right[:ok]
          { ok: true, blockers: [] }
        else
          { ok: false, blockers: left[:blockers] + right[:blockers] }
        end
      when :and
        left = eval_spdx_ast(node[1], allow: allow, deny: deny, component: component)
        right = eval_spdx_ast(node[2], allow: allow, deny: deny, component: component)
        if left[:ok] && right[:ok]
          { ok: true, blockers: [] }
        else
          { ok: false, blockers: left[:blockers] + right[:blockers] }
        end
      end
    end

    def scan_secrets(texts: [], paths: [], root: Dir.pwd)
      findings = []
      if Array(paths).empty? && Array(texts).empty?
        findings << { "kind" => "secret_scan_missing", "label" => "inputs", "reason" => "no scan inputs" }
      end
      Array(texts).each_with_index do |entry, index|
        label, text = entry.is_a?(Hash) ? [entry["label"] || "text-#{index}", entry["text"]] : ["text-#{index}", entry]
        if text.is_a?(String) && !text.strip.empty?
          scan_secret_text(text, label.to_s, findings)
        else
          findings << { "kind" => "secret_scan_missing", "label" => label.to_s, "reason" => "empty scan text" }
        end
      end
      Array(paths).each_with_index do |path, index|
        label = path.is_a?(Hash) ? (path["label"] || path["path"] || "file-#{index}") : path
        relative = path.is_a?(Hash) ? path["path"] : path
        absolute = artifact_path(root, relative)
        unless absolute
          findings << { "kind" => "secret_scan_missing", "label" => label.to_s,
                        "reason" => "scan file is missing: #{relative}" }
          next
        end
        scan_secret_text(File.binread(absolute).force_encoding("UTF-8").scrub,
                         label.to_s, findings)
      end
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_ml50_secret_scan",
        "status" => findings.empty? ? "passed" : "failed",
        "finding_count" => findings.length,
        "findings" => findings,
        "blockers" => findings.map do |finding|
          { "kind" => "secret_leak", "reason" => "#{finding['label']}: #{finding['pattern'] || finding['reason']}" }
        end
      }
    end

    def scan_secret_text(text, label, findings)
      string = text.to_s
      SECRET_PATTERNS.each_with_index do |pattern, index|
        next unless string.match?(pattern)

        findings << { "kind" => "secret", "label" => label, "pattern" => "secret-pattern-#{index}" }
      end
      string
    end

    # Bind the complete records, including fields excluded from cache comparison.
    def release_payload(plan:, run:, cold:, warm:, sbom:, runner_id:)
      {
        "kind" => "ml50_ci_release_v1", "runner_id" => runner_id,
        "repository" => "stockedge/lean-ruby-transpiler", "head" => run.fetch("commit"),
        "plan_sha256" => StableDigest.sha256(plan), "run_sha256" => StableDigest.sha256(run),
        "cold_sha256" => StableDigest.sha256(cold), "warm_sha256" => StableDigest.sha256(warm),
        "sbom_sha256" => StableDigest.sha256(sbom)
      }
    end

    def committed_inputs(root, commit)
      raise InvalidPlan, "full commit required" unless /\A[0-9a-f]{40}\z/.match?(commit)
      read = lambda do |*args|
        bytes, _, status = Open3.capture3("git", "--no-replace-objects", *args, chdir: root, binmode: true)
        raise InvalidPlan, "missing committed CI input #{args.last}" unless status.success? && !bytes.empty?
        bytes
      end
      tree = read.call("ls-tree", "-r", "-z", "--full-tree", commit)
      contracts = read.call("cat-file", "blob", "#{commit}:ml50/evidence_contracts.json")
      { "source_digest" => Digest::SHA256.hexdigest(tree),
        "contract_digest" => Digest::SHA256.hexdigest(contracts) }
    end

    def verify_ci_attestation!(root:, attestation:, plan:, run:, cold:, warm:, sbom:)
      raise InvalidPlan, "missing detached CI attestation" unless attestation.is_a?(Hash)
      raise InvalidPlan, "release root must be a Git checkout" unless File.exist?(File.join(root, ".git"))
      head, status = Open3.capture2("git", "rev-parse", "HEAD", chdir: root)
      head = head.strip
      unless status.success? && head.match?(/\A[0-9a-f]{40}\z/) && [cold, warm].all? { |r| r.fetch("commit") == run.fetch("commit") }
        raise InvalidPlan, "CI records must match the full Git HEAD"
      end
      policy, checked_plan = %w[rails_formal/assurance/trusted_runners.json ml50/ci_plan.json].map do |path|
        bytes, _, result = Open3.capture3("git", "cat-file", "blob", "#{head}:#{path}", chdir: root, binmode: true)
        raise InvalidPlan, "missing committed #{path}" unless result.success?
        JSON.parse(bytes)
      end
      raise InvalidPlan, "CI plan differs from committed plan" unless checked_plan.eql?(plan)
      id = attestation.fetch("runner_id")
      runners = policy.fetch("runners").select { |runner| runner.fetch("id") == id }
      unless id.is_a?(String) && !id.empty? && runners.size == 1 &&
             runners.first["allowed_evidence_kinds"].is_a?(Array) && runners.first["allowed_evidence_kinds"].include?("run")
        raise InvalidPlan, "CI attestor lacks run authority"
      end
      hosted = policy.fetch("hosted_ci")
      payload = release_payload(plan: plan, run: run, cold: cold, warm: warm, sbom: sbom, runner_id: id)
      ids = [run, cold, warm].map { |r| r.fetch("run_id").to_s }
      unless hosted["provider"] == "github_actions" && hosted["repository"] == payload["repository"] &&
             hosted["allowed_run_ids"].is_a?(Array) &&
             ids.all? { |value| value.match?(/\A[1-9]\d*\z/) && hosted["allowed_run_ids"].include?(value) }
        raise InvalidPlan, "unapproved hosted CI run"
      end
      raise InvalidPlan, "stale CI attestation" unless attestation.fetch("payload").eql?(payload)
      Assurance.verify_attestation_signature!(runners.first, attestation, { "number" => 93 }, "ML50 CI")
      unless run["commit"] == head || ML50HostedCI.approval_only?(root, head, run["commit"], policy, ids)
        raise InvalidPlan, "CI records must match the full Git HEAD or its approval-only parent"
      end
      committed_inputs(root, run.fetch("commit")).each do |field, digest|
        unless [run, cold, warm].all? { |record| record.fetch(field) == digest }
          raise InvalidPlan, "#{field} differs from committed CI inputs"
        end
      end
      ML50HostedCI.verify!([run, cold, warm], hosted.fetch("repository"))
      id
    end

    # All rows in a bundle share its signed job list, toolchain inventory,
    # source and contract digests. Only the matrix row and its cache vary.
    def release_rows!(record, plan, root)
      base = record.except("additional_rows")
      rows = [base]
      additional_rows(record).each do |entry|
        rows << base.merge(entry).merge("profile" => entry.fetch("matrix").fetch("profile", "default"))
      end
      indexed = {}
      rows.each do |row|
        id = row.fetch("matrix").fetch("id")
        raise InvalidPlan, "duplicate release row #{id}" if indexed.key?(id)
        validate_run!(row, plan, root: root)
        jobs = plan.fetch("jobs").select { |job| Array(job["matrix"]).include?(id) }
        raise InvalidPlan, "no producer for #{id}" if jobs.empty?
        outputs = row.fetch("cache").fetch("outputs")
        jobs.each do |producer|
          job = row.fetch("jobs").find { |item| item["id"] == producer["id"] }
          raise InvalidPlan, "missing producer for #{id}" unless job && job["conclusion"] == "success"
          steps = job.fetch("steps")
          selected = steps.select { |step| step["matrix_id"] == id && step["conclusion"] == "success" }
          unless selected.any? && selected.all? { |step| steps.count { |s| s["name"] == step["name"] } == 1 }
            raise InvalidPlan, "missing or ambiguous successful step for #{id}"
          end
          bound = outputs.any? do |output|
            producer.fetch("produces").include?(output["path"]) &&
              job.fetch("artifacts").any? { |a| a.values_at("path", "sha256") == output.values_at("path", "sha256") }
          end
          raise InvalidPlan, "cache output not bound to #{producer['id']} for #{id}" unless bound
        end
        indexed[id] = row
      end
      required = plan.fetch("matrix").select { |row| row["required"] }.map { |row| row.fetch("id") }
      missing = required - indexed.keys
      raise InvalidPlan, "missing required release rows: #{missing.join(', ')}" unless missing.empty?
      indexed
    end

    def release_matrix!(plan:, run:, cold:, warm:, root:)
      release, misses, hits = [run, cold, warm].map { |record| release_rows!(record, plan, root) }
      unless [misses, hits].all? { |rows| rows.keys.sort == release.keys.sort }
        raise InvalidPlan, "release, cold and warm matrix coverage differs"
      end
      release.to_h do |id, row|
        proof = reproducibility_report(cold: misses.fetch(id), warm: hits.fetch(id))
        unless proof["status"] == "reproduced" && evidence_digest(row) == evidence_digest(hits.fetch(id))
          raise InvalidPlan, "unreproduced release row #{id}"
        end
        [id, evidence_digest(row)]
      end
    end

    def release_gate(plan:, run:, root: Dir.pwd, cold: nil, warm: nil, sbom: nil, attestation: nil, **options)
      records = { plan: plan, run: run, root: root, cold: cold, warm: warm, sbom: sbom }
      report = check_run(**records, **options)
      report["authenticated"] = false
      return report unless report["ok"]

      begin
        report["matrix_evidence"] = release_matrix!(plan: plan, run: run, cold: cold, warm: warm, root: root)
      rescue InvalidPlan, KeyError, ArgumentError, TypeError, NoMethodError => e
        report["blockers"] << { "kind" => "matrix_coverage", "reason" => e.message }
        return report.merge("status" => "failed", "ok" => false)
      end

      begin
        report["runner_id"] = verify_ci_attestation!(**records, attestation: attestation)
        report["authenticated"] = true
      rescue InvalidPlan, Assurance::InvalidAssurance, KeyError, ArgumentError, TypeError,
             NoMethodError, JSON::ParserError, SystemCallError, OpenSSL::OpenSSLError => e
        report["blockers"] << { "kind" => "ci_attestation", "reason" => e.message }
        report["status"] = "failed"
        report["ok"] = false
      end
      report
    end

    # Structural and local reproducibility checks alone cannot authorize release.
    def check_run(plan:, run:, root: Dir.pwd, cold: nil, warm: nil, sbom: nil,
                     license_policy: nil, secret_texts: [], secret_paths: [])
      plan_report = validate_plan!(plan)
      unless plan_report["ok"]
        return failed_gate(plan_report.fetch("blockers"), plan_report)
      end

      blockers = []
      begin
        validate_run!(run, plan, root: root)
      rescue InvalidPlan, KeyError, NoMethodError, TypeError, ArgumentError => error
        blockers << { "kind" => "run_schema", "reason" => error.message }
        return failed_gate(blockers, plan_report)
      end

      release = plan.fetch("release_gate")
      producers = plan.fetch("jobs").to_h { |job| [job.fetch("id"), job.fetch("produces", [])] }
      jobs = Array(run["jobs"]).to_h { |job| [job.fetch("id"), job] }
      release.fetch("required_jobs").each do |job_id|
        job = jobs[job_id]
        unless job
          blockers << { "kind" => "required_job_missing", "reason" => "required job #{job_id} did not run" }
          next
        end
        unless job["conclusion"] == "success"
          blockers << {
            "kind" => "required_job_failed",
            "reason" => "required job #{job_id} concluded #{job['conclusion'].inspect}"
          }
        end
        if Array(job["steps"]).empty?
          blockers << { "kind" => "required_step_missing", "reason" => "required job #{job_id} recorded no steps" }
        end
        paths = Array(job["artifacts"]).map { |entry| entry["path"] }
        unless paths.sort == producers.fetch(job_id).sort
          blockers << { "kind" => "artifact_producer", "reason" => "job #{job_id} outputs differ from its plan" }
        end
        Array(job["steps"]).each do |step|
          next if step["conclusion"] == "success"

          blockers << {
            "kind" => "required_step_failed",
            "reason" => "required job #{job_id} step #{step['name']} concluded #{step['conclusion'].inspect}"
          }
        end
      end

      artifacts = collect_artifacts(run)
      release.fetch("required_artifacts").each do |required|
        found = artifacts.find { |artifact| artifact["path"] == required["path"] }
        unless found
          blockers << { "kind" => "required_artifact_missing", "reason" => "required artifact #{required['path']} is absent" }
          next
        end
        if required["sha256"] && found["sha256"] != required["sha256"]
          blockers << { "kind" => "artifact_tampered", "reason" => "artifact #{required['path']} digest does not match the release pin" }
        end
        absolute = artifact_path(root, required["path"])
        unless absolute
          blockers << { "kind" => "required_artifact_missing", "reason" => "artifact file is missing: #{required['path']}" }
          next
        end
        if digest_file(absolute) != found["sha256"]
          blockers << { "kind" => "artifact_tampered", "reason" => "artifact file digest is stale: #{required['path']}" }
        end
      end

      scans = release.fetch("scans")
      scans.each do |scan|
        job = jobs[scan["job"]]
        unless job && job["conclusion"] == "success"
          blockers << {
            "kind" => "scan_job_failed",
            "reason" => "required #{scan['id']} scan job #{scan['job']} did not pass"
          }
        end
      end

      policy = plan.fetch("license_policy")
      if license_policy && license_policy != policy
        blockers << { "kind" => "policy_mismatch", "reason" => "license policy differs from release plan" }
      end
      sbom_policy = plan.fetch("sbom_policy").merge(
        "allow" => policy.fetch("allow", []), "deny" => policy.fetch("deny", [])
      )
      sbom_report = sbom ? scan_sbom(sbom: sbom, policy: sbom_policy) : {
        "status" => "missing", "component_count" => 0, "license_counts" => {},
        "components" => [], "blockers" => [{ "kind" => "sbom_missing", "reason" => "SBOM evidence is required" }]
      }
      blockers.concat(sbom_report.fetch("blockers"))
      if release["require_locked_inventory"] && (!sbom.is_a?(Hash) || sbom["spdxVersion"] != "SPDX-2.3")
        blockers << { "kind" => "sbom_incomplete", "reason" => "locked SPDX inventory is required" }
      end
      if sbom.is_a?(Hash) && sbom["scope"] == "toolchain"
        blockers << { "kind" => "sbom_incomplete", "reason" => "toolchain seed omits application dependencies" }
      end
      sbom_job = scans.find { |entry| entry["id"] == "sbom" }.fetch("job")
      bound = producers.fetch(sbom_job).any? do |path|
        file = artifact_path(root, path)
        file && sbom && JSON.parse(File.binread(file)) == sbom
      rescue JSON::ParserError
        false
      end
      blockers << { "kind" => "sbom_unbound", "reason" => "SBOM differs from the producing job artifact" } unless bound
      paths = artifacts.map { |item| item.fetch("path") } + run.fetch("cache", {}).fetch("outputs", []).map { |item| item["path"] }
      paths.concat(additional_rows(run).flat_map { |entry| entry["cache"]["outputs"].map { |item| item.fetch("path") } })
      secret_report = scan_secrets(texts: secret_texts, paths: (paths + Array(secret_paths)).uniq, root: root)
      blockers.concat(secret_report.fetch("blockers"))

      cache_report = evaluate_run_cache(run, plan, root)
      blockers.concat(cache_report.fetch("blockers"))
      reproduction_required = release.fetch("required_jobs").include?("reproducibility")
      if cold && warm
        [cold, warm].each_with_index do |candidate, index|
          validate_run!(candidate, plan, root: root)
          next if evidence_digest(candidate) == evidence_digest(run)

          blockers << { "kind" => "reproduction_unbound",
                        "reason" => "#{index.zero? ? 'cold' : 'warm'} evidence differs from the release run" }
        rescue InvalidPlan, KeyError, NoMethodError, TypeError, ArgumentError => error
          blockers << { "kind" => "reproduction_schema", "reason" => error.message }
          return failed_gate(blockers, plan_report)
        end
      end

      reproduction = if cold && warm
                       reproducibility_report(cold: cold, warm: warm)
                     elsif reproduction_required
                       {
                         "status" => "missing",
                         "blockers" => [{
                           "kind" => "reproducibility_missing",
                           "reason" => "cold and warm run evidence are required by the plan"
                         }]
                       }
                     else
                       { "status" => "not_checked", "blockers" => [] }
                     end
      blockers.concat(reproduction.fetch("blockers"))

      blockers = deduplicate_blockers(blockers)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_ml50_release_gate",
        "generated_at" => timestamp,
        "plan_digest" => plan_report.fetch("plan_digest"),
        "run_id" => run["run_id"],
        "commit" => run["commit"],
        "ok" => blockers.empty?,
        "status" => blockers.empty? ? "passed" : "failed",
        "plan" => plan_report,
        "cache" => cache_report,
        "reproducibility" => reproduction,
        "sbom" => sbom_report,
        "secret_scan" => secret_report,
        "required_jobs" => release.fetch("required_jobs"),
        "blockers" => blockers
      }
    end

    private_class_method :check_run

    def evaluate_run_cache(run, plan, root)
      cache = run["cache"]
      unless cache.is_a?(Hash)
        return {
          "status" => "not_recorded",
          "mode" => nil, "key" => nil, "expected_key" => nil,
          "blockers" => [{ "kind" => "cache_missing", "reason" => "CI run does not record cache mode/key/outputs" }]
        }
      end
      expected = cache_key(
        plan: plan, row: run["matrix"],
        source_digest: run["source_digest"], contract_digest: run["contract_digest"],
        profile: run["profile"]
      )
      blockers = []
      if cache["key"] != expected
        blockers << {
          "kind" => "cache_poisoned",
          "reason" => "cache key #{cache['key'].inspect} does not match the content-addressed key #{expected}"
        }
      end
      Array(cache["outputs"]).each do |output|
        next unless output.is_a?(Hash) && output["path"].is_a?(String)
        absolute = File.expand_path(output["path"], root)
        unless absolute.start_with?("#{File.expand_path(root)}/") && File.file?(absolute)
          blockers << { "kind" => "cache_poisoned", "reason" => "cache output is missing: #{output['path']}" }
          next
        end
        if digest_file(absolute) != output["sha256"]
          blockers << { "kind" => "cache_poisoned", "reason" => "cache output is modified: #{output['path']}" }
        end
      end
      {
        "status" => blockers.empty? ? (cache["mode"] == "hit" ? "hit" : "miss") : "failed",
        "mode" => cache["mode"], "key" => cache["key"], "expected_key" => expected,
        "blockers" => blockers
      }
    end

    def collect_artifacts(run)
      artifacts = Array(run["artifacts"]).dup
      Array(run["jobs"]).each { |job| artifacts.concat(Array(job["artifacts"])) }
      artifacts.select { |artifact| artifact.is_a?(Hash) }
    end

    def failed_gate(blockers, plan_report)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_ml50_release_gate",
        "generated_at" => timestamp,
        "ok" => false,
        "status" => "failed",
        "plan" => plan_report,
        "blockers" => blockers
      }
    end

    def deduplicate_blockers(blockers)
      seen = {}
      blockers.select do |blocker|
        key = [blocker["kind"], blocker["reason"]]
        next false if seen[key]

        seen[key] = true
      end
    end

    def render_markdown(report)
      lines = [
        "# ML50 CI release gate",
        "",
        "- **Status**: `#{report['status']}`",
        "- **Plan digest**: `#{report['plan_digest']}`",
        "- **Commit**: `#{report['commit']}`",
        "- **Cache**: `#{report.dig('cache', 'status')}`",
        "- **Reproducibility**: `#{report.dig('reproducibility', 'status')}`",
        "- **SBOM**: `#{report.dig('sbom', 'status')}`",
        "- **Secret scan**: `#{report.dig('secret_scan', 'status')}`",
        "",
        "## Blockers",
        ""
      ]
      blockers = Array(report["blockers"])
      lines.concat(blockers.empty? ? ["None recorded."] : blockers.map { |blocker| "- `#{blocker['kind']}`: #{blocker['reason']}" })
      lines << ""
      lines.join("\n")
    end
  end
end
