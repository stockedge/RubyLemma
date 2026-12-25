# frozen_string_literal: true

require "digest"
require "json"
require_relative "native_contract"

module RailsFormal
  # Gem / native dependency contract audit. The Lean side proves
  # assume-guarantee composition; this tool records whether each opaque
  # dependency is registered, how its effect frame is bounded, and what
  # language-specific verification evidence exists.
  #
  # The audit deliberately separates three questions that used to collapse into
  # one "registered" flag:
  #   1. Is every declared contract dependency present in Gemfile.lock, with the
  #      same version and the same native-call surface?
  #   2. Is every gem in the lockfile either reviewed by a contract or
  #      explicitly declared unsupported? Unreviewed gems fail the audit closed.
  #   3. Does native evidence come from a real tool run, or is it a synthetic
  #      fixture that must not be promoted to a proof?
  #
  # A real (executed, non-synthetic) C/Rust proof must carry a tool_run record
  # that binds the verifier argv, exit status, captured output digest,
  # certificate digest, tool version, language, source digest, FFI-boundary
  # digest, and trust classification. The Lean kernel still does not replay
  # CBMC/Kani/Verus certificates; the tool_run record is external trust data
  # that the registry checks structurally and by file digest.
  module DependencyRegistry
    class InvalidRegistry < ArgumentError; end
    LANGUAGES = %w[ruby c rust unknown].freeze
    FRAMES = %w[pure_return_only may_raise may_mutate_state unknown_effects].freeze
    CONTRACT_STATUSES = %w[none assumed tested proved].freeze
    NATIVE_TOOLS = %w[cbmc frama-c kani verus cargo-miri other].freeze
    NATIVE_STATUSES = %w[proved tested unknown unsupported].freeze
    # A C verifier certificate must not be accepted for a Rust Gem (and vice
    # versa). "other" is allowed only for Ruby or explicitly unknown
    # dependencies, where no language-specific formal verifier is claimed.
    TOOLS_BY_LANGUAGE = {
      "c" => %w[cbmc frama-c],
      "rust" => %w[kani verus cargo-miri],
      "ruby" => %w[other],
      "unknown" => %w[other]
    }.freeze
    TRUST_KINDS = %w[kernel_checked external_tool_not_kernel_checked fixture_only].freeze
    MEMORY_OWNERSHIPS = %w[caller callee none shared].freeze
    FFI_REQUIRED_KEYS = %w[argument_types return_type error_channel memory_ownership side_effects callbacks symbols].freeze
    EXPECTED_RETURN_TYPES = { "bool" => %w[bool], "int_range" => %w[int], "enum" => %w[enum str] }.freeze
    EFFECT_CONTRACT_KEYS = %w[normal exceptions side_effects nondeterminism callbacks thread_safety].freeze

    module_function

    def index_dependencies(rows, kind)
      raise InvalidRegistry, "#{kind} dependencies must be an array" unless rows.is_a?(Array)

      rows.each_with_object({}) do |row, index|
        id = row["id"] if row.is_a?(Hash)
        raise InvalidRegistry, "#{kind} dependency needs an id" unless id.is_a?(String) && !id.strip.empty?
        raise InvalidRegistry, "duplicate #{kind} dependency id #{id}" if index.key?(id)

        index[id] = row
      end
    end

    def audit(contract:, lockfile:, native_registry: nil, root: Dir.pwd, target_commit: nil, trust_store: nil)
      dependencies = contract.fetch("dependencies")
      raise InvalidRegistry, "dependencies must be a nonempty array" unless dependencies.is_a?(Array) && !dependencies.empty?

      absolute_lockfile = File.expand_path(lockfile, root)
      entries = parse_lockfile_entries(absolute_lockfile)
      # Platform-specific lockfiles may contain multiple builds of a gem.
      # Without an explicit selection, no single build can represent them all.
      candidates = entries.group_by { |entry| entry.fetch("gem") }
      entries_by_name = candidates.transform_values { |rows| rows.first if rows.one? }
      contract_by_id = index_dependencies(dependencies, "contract")
      native = native_registry ? native_registry.fetch("dependencies", []) : []
      native_by_id = index_dependencies(native, "native")
      orphaned = native_by_id.keys - contract_by_id.keys
      raise InvalidRegistry, "native dependencies without contracts: #{orphaned.join(', ')}" unless orphaned.empty?
      contract_target = contract["target_commit"].to_s
      native_target = native_registry.is_a?(Hash) ? native_registry["target_commit"].to_s : ""
      expected_target_commit = (target_commit || (contract_target.empty? ? native_target : contract_target)).to_s
      target_commit_issue = if !contract_target.empty? && !native_target.empty? && contract_target != native_target
        "native registry target_commit #{native_target.inspect} differs from the contract target_commit #{contract_target.inspect}"
      end
      trust_store_report = if trust_store.is_a?(Hash)
        trust_store
      else
        RailsFormal::NativeContract.load_trust_store(root: root, path: trust_store)
      end
      reused_attestation_ids = attestation_reuse_ids(native, root)
      report = dependencies.map do |dependency|
        id = dependency.fetch("id")
        validate_dependency!(dependency)
        language = dependency.fetch("language")
        frame = dependency.fetch("effect_frame")
        status = dependency.dig("contract", "status")
        issues = []
        lockfile_entry = entries_by_name[dependency.fetch("gem")]
        if !lockfile_entry && candidates.key?(dependency.fetch("gem"))
          issues << "ambiguous lockfile builds for #{dependency['gem']}: #{candidates.fetch(dependency['gem']).map { |e| e.values_at('version', 'source') }.inspect}"
        elsif !lockfile_entry
          issues << "gem #{dependency['gem']} is not present in #{lockfile}"
        else
          declared_version = dependency["version"]
          if declared_version && lockfile_entry.fetch("version") != declared_version
            issues << "gem #{dependency['gem']} lockfile version #{lockfile_entry.fetch('version')} differs from the contract version #{declared_version}"
          end
          if declared_version.nil?
            issues << "gem #{dependency['gem']} contract does not pin a lockfile version"
          end
        end
        issues.concat(check_operation_surface(dependency, root))
        effect_check = validate_effect_contract(dependency, frame, status)
        issues.concat(effect_check.fetch("issues"))
        evidence_check = validate_contract_evidence(dependency, status, root)
        issues.concat(evidence_check.fetch("issues"))
        issues << "C/Rust dependency has no native verification entry" if %w[c rust].include?(language) && !native_by_id.key?(id)
        native_entry = native_by_id[id]
        native_check = native_entry ? validate_native(
          native_entry, dependency, entries_by_name, root,
          expected_target_commit: expected_target_commit,
          trust_store: trust_store_report,
          reused_attestation_ids: reused_attestation_ids,
          target_commit_issue: target_commit_issue,
          verifier_support: verifier_support(native_registry)
        ) : nil
        issues.concat(native_check.fetch("issues")) if native_check
        warnings = Array(native_check&.fetch("warnings", [])) + effect_check.fetch("warnings")
        native_calls = Array(dependency["native_calls"])
        unless native_calls.empty?
          declared_operations = Array(native_entry && native_entry["operations"]) +
                                [native_entry && native_entry["operation"], dependency["operation"]]
          missing_calls = native_calls - declared_operations.compact
          issues << "native calls are not covered by the native contract: #{missing_calls.join(', ')}" unless missing_calls.empty?
        end
        issues << "effectful dependency claims a proved return-only contract" if
          frame != "pure_return_only" && status == "proved"
        issues << "unknown dependency language/effects must stay assumed or unsupported" if
          (language == "unknown" || frame == "unknown_effects") && %w[tested proved].include?(status)
        {
          "id" => id,
          "gem" => dependency.fetch("gem"),
          "version" => dependency["version"],
          "lockfile_version" => lockfile_entry&.fetch("version"),
          "lockfile_source" => lockfile_entry&.fetch("source"),
          "operation" => dependency.fetch("operation"),
          "native_calls" => native_calls,
          "language" => language,
          "effect_frame" => frame,
          "effect_contract" => effect_check.fetch("contract"),
          "contract_status" => status,
          "contract_evidence" => evidence_check,
          "assurance_cap" => assurance_cap(frame, status, native_check, issues: issues),
          "native_verification" => native_check,
          "issues" => issues,
          "warnings" => warnings,
          "status" => issues.empty? ? "registered" : "incomplete"
        }
      end
      lockfile_audit = lockfile_coverage(contract, entries, lockfile, absolute_lockfile)
      external_report = audit_external_apis(contract, root)
      binding_report = binding(contract, absolute_lockfile, native_registry, root)
      revalidation = revalidation(contract, native_registry, entries_by_name, binding_report, external_report)
      stale = %w[stale version_changed evidence_changed].include?(revalidation.fetch("status"))
      if stale
        report.each do |item|
          next unless item.fetch("assurance_cap") == "S4"

          item["assurance_cap"] = "S3"
          item["status"] = "incomplete"
          item.fetch("issues") << "registry revalidation required: #{revalidation.fetch('status')}"
        end
      end
      reviewed = report.all? { |item| item.fetch("status") == "registered" } &&
                 external_report.fetch("apis").all? { |item| item.fetch("status") == "registered" } && !stale
      overall = reviewed && lockfile_audit.fetch("status") == "complete" ? "registered" : "incomplete"
      {
        "schema_version" => 3,
        "kind" => "rails_formal_dependency_registry",
        "dependencies" => report,
        "external_apis" => external_report,
        "lockfile" => lockfile_audit,
        "binding" => binding_report,
        "revalidation" => revalidation,
        "target_commit" => expected_target_commit.empty? ? nil : expected_target_commit,
        "trust_store" => {
          "path" => trust_store_report["path"],
          "sha256" => trust_store_report["sha256"],
          "key_ids" => Array(trust_store_report["keys"]).map { |key| key["key_id"] },
          "issues" => Array(trust_store_report["issues"])
        },
        "verifier_support" => verifier_support(native_registry),
        "status" => overall,
        "limitations" => [
          "A registered contract is not a proof that the real Gem satisfies it.",
          "C/Rust certificates are external trust records; the Lean kernel does not inspect CBMC/Kani/Verus/Frama-C proofs.",
          "S4 requires a verified signed native_tool_run_attestation, a structured certificate that maps every contract proof obligation, a target-commit source/harness binding, and no failure evidence in the captured output.",
          "The signature attests integrity and runner/key scope; it is not a Lean-kernel proof and the registry does not independently replay the verifier proof.",
          "Unknown effects and native internals remain outside the abstraction.",
          "A synthetic certificate (synthetic=true) is fixture evidence only and caps assurance at S2.",
          "Effect contracts describe the declared boundary; the registry does not observe the real Gem's exceptions, callbacks, or nondeterminism."
        ]
      }
    end

    def verifier_support(native_registry)
      support = native_registry.is_a?(Hash) ? native_registry["verifier_support"] : nil
      return {} unless support.is_a?(Hash)

      support
    end

    # Reusing one signed attestation for two dependencies (or two runs) is not
    # a second proof. The validator rejects every duplicated run.
    def attestation_reuse_ids(native, root)
      seen = Hash.new { |hash, key| hash[key] = [] }
      Array(native).each do |entry|
        reference = entry.dig("verification", "attestation")
        next unless reference.is_a?(Hash) && reference["path"]

        absolute = File.expand_path(reference["path"], root)
        next unless File.file?(absolute)

        document = JSON.parse(File.read(absolute, encoding: "utf-8"))
        key = [document["attestation_id"], document["run_id"], File.expand_path(reference["path"], root)].compact.join("|")
        seen[key] << entry["id"] unless key.empty?
      rescue JSON::ParserError
        next
      end
      seen.select { |_, ids| ids.uniq.length > 1 }.values.flatten.uniq
    end

    # External HTTP/gRPC APIs have no Gemfile.lock entry. They are audited for
    # the same effect-frame, evidence, and conservative-unknown rules, and
    # their declared version participates in revalidation.
    def audit_external_apis(contract, root)
      apis = contract["external_apis"]
      return { "apis" => [], "status" => "complete", "note" => "no external APIs declared" } if apis.nil?
      raise InvalidRegistry, "external_apis must be an array" unless apis.is_a?(Array)

      reports = apis.map do |api|
        validate_external_api!(api)
        language = api.fetch("language", "unknown")
        frame = api.fetch("effect_frame")
        status = api.dig("contract", "status")
        issues = []
        issues << "external API endpoint must be http(s) or grpc" unless api.fetch("endpoint").to_s.match?(%r{\A(?:https?://|grpc://)\S+\z})
        effect_check = validate_effect_contract(api, frame, status)
        issues.concat(effect_check.fetch("issues"))
        evidence_check = validate_contract_evidence(api, status, root)
        issues.concat(evidence_check.fetch("issues"))
        issues << "unknown external API effects cannot be tested or proved" if frame == "unknown_effects" && %w[tested proved].include?(status)
        issues << "external API cannot claim kernel/native proof without a language-specific verifier" if status == "proved" && language == "unknown"
        {
          "id" => api.fetch("id"),
          "name" => api.fetch("name"),
          "version" => api.fetch("version"),
          "endpoint" => api.fetch("endpoint"),
          "language" => language,
          "effect_frame" => frame,
          "effect_contract" => effect_check.fetch("contract"),
          "contract_status" => status,
          "contract_evidence" => evidence_check,
          "issues" => issues,
          "warnings" => effect_check.fetch("warnings"),
          "status" => issues.empty? ? "registered" : "incomplete"
        }
      end
      { "apis" => reports, "status" => reports.all? { _1.fetch("status") == "registered" } ? "complete" : "incomplete",
        "note" => "External API versions are declared contract data; they are not resolvable from Gemfile.lock." }
    end

    def validate_external_api!(api)
      %w[id name version endpoint effect_frame contract].each do |key|
        raise InvalidRegistry, "external API is missing #{key}" unless api.key?(key)
      end
      raise InvalidRegistry, "external API id must be nonempty" if api["id"].to_s.strip.empty?
      raise InvalidRegistry, "external API name must be nonempty" if api["name"].to_s.strip.empty?
      raise InvalidRegistry, "external API version must be nonempty" if api["version"].to_s.strip.empty?
      raise InvalidRegistry, "unknown effect frame #{api['effect_frame'].inspect}" unless FRAMES.include?(api["effect_frame"])
      language = api.fetch("language", "unknown")
      raise InvalidRegistry, "unknown language #{language.inspect}" unless LANGUAGES.include?(language)
      raise InvalidRegistry, "unknown contract status" unless CONTRACT_STATUSES.include?(api.dig("contract", "status"))
    end

    def lockfile_coverage(contract, entries, lockfile, absolute_lockfile)
      declared_unsupported = contract["declared_unsupported"]
      unless declared_unsupported.nil? || declared_unsupported.is_a?(Array)
        raise InvalidRegistry, "declared_unsupported must be an array"
      end

      declared = Array(declared_unsupported).to_h do |item|
        unless item.is_a?(Hash)
          raise InvalidRegistry, "declared unsupported entries must be objects"
        end

        gem = item["gem"].to_s
        reason = item["reason"].to_s
        raise InvalidRegistry, "declared unsupported gem needs a name" if gem.strip.empty?
        raise InvalidRegistry, "declared unsupported gem #{gem} needs a reason" if reason.strip.empty?

        [gem, reason]
      end
      registered = contract.fetch("dependencies").map { |item| item.fetch("gem") }.uniq
      builds = entries.group_by { |entry| entry.fetch("gem") }
      names = builds.keys
      ambiguous = registered.select { |name| builds.fetch(name, []).length > 1 }
      known = registered + declared.keys
      unknown = names - known
      missing_declarations = declared.keys - names
      {
        "path" => lockfile,
        "sha256" => File.file?(absolute_lockfile) ? Digest::SHA256.file(absolute_lockfile).hexdigest : nil,
        "gem_count" => names.length,
        "gems" => builds.transform_values { |rows| rows.first.fetch("version") if rows.one? },
        "ambiguous_registered_gems" => ambiguous,
        "entries" => entries,
        "registered_dependencies" => registered,
        "declared_unsupported" => declared,
        "unregistered_gems" => unknown,
        "missing_declared_gems" => missing_declarations,
        "status" => unknown.empty? && missing_declarations.empty? && ambiguous.empty? ? "complete" : "incomplete",
        "coverage" => names.empty? ? "no_gems" : {
          "registered" => (names & registered).length,
          "declared_unsupported" => (names & declared.keys).length,
          "unreviewed" => unknown.length,
          "total" => names.length
        },
        "note" => "A gem outside the reviewed contract is never silently treated as proved; it must be declared unsupported with a reason."
      }
    end

    def binding(contract, lockfile, native_registry, root)
      # The expected binding is metadata about the binding itself, so it is
      # excluded from the digest it pins. Otherwise a caller could never record
      # the digest without changing the contract it is supposed to bind.
      contract_digest = Digest::SHA256.hexdigest(JSON.generate(contract.reject { |key, _| key == "revalidation" }))
      lockfile_digest = File.file?(File.expand_path(lockfile, root)) ? Digest::SHA256.file(File.expand_path(lockfile, root)).hexdigest : nil
      if native_registry
        payload = native_registry.dup
        if payload["revalidation"].is_a?(Hash)
          metadata = payload.fetch("revalidation").except("expected_binding_sha256")
          if metadata.empty?
            payload.delete("revalidation")
          else
            payload["revalidation"] = metadata
          end
        end
        native_digest = Digest::SHA256.hexdigest(JSON.generate(payload))
      end
      digest = Digest::SHA256.hexdigest(JSON.generate(
        "contract" => contract_digest, "lockfile" => lockfile_digest, "native" => native_digest
      ))
      pins = [contract.dig("revalidation", "expected_binding_sha256"),
              native_registry&.dig("revalidation", "expected_binding_sha256")].compact.uniq
      raise InvalidRegistry, "conflicting registry binding pins" if pins.length > 1

      expected = pins.first
      status = if expected.to_s.empty?
        "not_pinned"
      elsif expected == digest
        "pinned"
      else
        "stale"
      end
      {
        "contract_sha256" => contract_digest,
        "lockfile_sha256" => lockfile_digest,
        "native_registry_sha256" => native_digest,
        "binding_sha256" => digest,
        "expected_binding_sha256" => expected,
        "status" => status
      }
    end

    # Revalidation is separate from the binding: the binding answers "do the
    # artifacts still hash to what was pinned?", while revalidation answers
    # "did the dependency set or lockfile change since the contract was
    # reviewed?". A stale pin is not a proof failure, but it must block the
    # registry from being reported as registered.
    def revalidation(contract, native_registry, entries_by_name, binding_report, external_report = { "apis" => [] })
      expected = contract["revalidation"] || {}
      native_expected = native_registry.is_a?(Hash) ? (native_registry["revalidation"] || {}) : {}
      expected_versions = [expected, native_expected].each_with_object({}) do |metadata, merged|
        versions = metadata.fetch("expected_versions", {})
        raise InvalidRegistry, "expected_versions must be an object" unless versions.is_a?(Hash)

        merged.merge!(versions) do |name, left, right|
          raise InvalidRegistry, "conflicting version pins for #{name}" unless left == right

          left
        end
      end
      lock_pins = [expected["expected_lockfile_sha256"], native_expected["expected_lockfile_sha256"]].compact.uniq
      raise InvalidRegistry, "conflicting lockfile pins" if lock_pins.length > 1

      expected_lockfile = lock_pins.first
      current_versions = entries_by_name.transform_values { |entry| entry&.fetch("version") }
      api_versions = {}
      api_ids = {}
      Array(external_report["apis"]).each do |api|
        name = api.fetch("name")
        version = api.fetch("version")
        id = api.fetch("id")
        raise InvalidRegistry, "duplicate external API id #{id}" if api_ids.key?(id)
        raise InvalidRegistry, "external API shadows locked Gem #{name}" if entries_by_name.key?(name)
        if api_versions.key?(name) && api_versions[name] != version
          raise InvalidRegistry, "conflicting external API versions for #{name}"
        end
        api_ids[id] = true
        api_versions[name] = version
      end
      current_versions.merge!(api_versions)
      changed = expected_versions.sort.filter_map do |gem, version|
        unless version.is_a?(String) && !version.strip.empty? && current_versions[gem] == version
          "#{gem}: expected #{version}, lockfile #{current_versions[gem].inspect}"
        end
      end
      # Unlike Gems, remote versions are never covered by the lockfile digest.
      api_versions.each_key do |name|
        changed << "#{name}: missing external API version pin" unless expected_versions.key?(name)
      end
      lockfile_changed = !expected_lockfile.to_s.empty? && expected_lockfile != binding_report["lockfile_sha256"]
      status = if expected.empty? && native_expected.empty? && api_versions.empty?
        "not_pinned"
      elsif binding_report.fetch("status") == "stale"
        "stale"
      elsif lockfile_changed
        "version_changed"
      elsif !changed.empty?
        "version_changed"
      else
        "pinned"
      end
      actions =
        case status
        when "stale" then ["rerun the dependency audit and review the changed contract/native artifacts"]
        when "version_changed" then ["re-run contract tests for updated Gem and API versions", "review expected_versions", "re-bind expected_binding_sha256"]
        else []
        end
      {
        "status" => status,
        "expected_lockfile_sha256" => expected_lockfile,
        "actual_lockfile_sha256" => binding_report["lockfile_sha256"],
        "expected_versions" => expected_versions,
        "current_versions" => current_versions,
        "changed_versions" => changed,
        "checked_at" => expected["checked_at"] || native_expected["checked_at"],
        "required_actions" => actions,
        "note" => "Dependency updates are detected from version pins and artifact digests; they are not assumed to preserve the contract."
      }
    end

    # #20 effect frame: normal, exception, side-effect, nondeterminism, and
    # callback behavior must be declared explicitly. A frame is a claim, so the
    # declared parts have to agree with it.
    def validate_effect_contract(dependency, frame, status)
      contract = dependency["effect_contract"]
      issues = []
      warnings = []
      unless contract.is_a?(Hash)
        issues << "effect_contract is required to describe normal/exception/effects/nondeterminism/callback behavior" unless status == "none"
        return { "contract" => nil, "issues" => issues, "warnings" => warnings }
      end
      missing = EFFECT_CONTRACT_KEYS - contract.keys
      issues << "effect_contract is missing #{missing.join(', ')}" unless missing.empty?
      exceptions = Array(contract["exceptions"])
      side_effects = Array(contract["side_effects"])
      callbacks = Array(contract["callbacks"])
      nondeterminism = contract["nondeterminism"]
      unless nondeterminism.is_a?(Hash) && [true, false].include?(nondeterminism["present"])
        issues << "effect_contract.nondeterminism must declare present: true|false"
      end
      sources = Array(nondeterminism.is_a?(Hash) ? nondeterminism["sources"] : [])
      issues << "effect_contract.nondeterminism.sources must be an array of strings" unless sources.all? { |source| source.is_a?(String) && !source.strip.empty? }
      issues << "nondeterministic effects need a declared source" if nondeterminism.is_a?(Hash) && nondeterminism["present"] == true && sources.empty?

      case frame
      when "pure_return_only"
        issues << "pure_return_only cannot declare exceptions" unless exceptions.empty?
        issues << "pure_return_only cannot declare side effects" unless side_effects.empty?
        issues << "pure_return_only cannot declare callbacks" unless callbacks.empty?
        issues << "pure_return_only cannot be nondeterministic" if nondeterminism.is_a?(Hash) && nondeterminism["present"] == true
      when "may_raise"
        issues << "may_raise needs at least one declared exception" if exceptions.empty?
      when "may_mutate_state"
        issues << "may_mutate_state needs a declared side effect or callback" if side_effects.empty? && callbacks.empty?
      when "unknown_effects"
        warnings << "unknown_effects is a conservative boundary; it cannot be reported as proved"
      end
      {
        "contract" => contract,
        "issues" => issues,
        "warnings" => warnings
      }
    end

    # #20 contract testing: a `tested`/`proved` status needs an actual evidence
    # record. Contract tests that are listed are checked for existence and
    # digest; a failed test cannot support a tested claim.
    def validate_contract_evidence(dependency, status, root)
      contract = dependency.fetch("contract")
      tests = contract["contract_tests"]
      issues = []
      results = []
      if !tests.nil? && !tests.is_a?(Array)
        issues << "contract_tests must be an array"
        tests = []
      end
      Array(tests).each_with_index do |test, index|
        unless test.is_a?(Hash)
          issues << "contract_tests[#{index}] must be an object"
          next
        end
        id = test["id"].to_s
        path = test["path"].to_s
        issues << "contract test #{index} needs an id" if id.empty?
        issues << "contract test #{id} needs a path" if path.empty?
        result = test["status"].to_s
        issues << "contract test #{id} has unknown status #{result.inspect}" unless %w[passed failed skipped].include?(result)
        issues << "contract test #{id} did not pass" unless result == "passed"
        digest = test["sha256"].to_s
        if path.empty?
          next
        end
        absolute = File.expand_path(path, root)
        exists = File.file?(absolute)
        issues << "contract test #{id} artifact is missing: #{path}" unless exists
        unless digest.match?(/\A[0-9a-f]{64}\z/)
          issues << "contract test #{id} needs a SHA-256 digest"
        end
        actual = exists ? Digest::SHA256.file(absolute).hexdigest : nil
        issues << "contract test #{id} digest is stale" if actual && digest != actual
        results << { "id" => id, "status" => result, "path" => path, "exists" => exists, "sha256" => actual }
      end
      refs = Array(contract["evidence_refs"])
      issues << "contract status #{status} needs evidence_refs or contract_tests" if %w[tested proved].include?(status) && refs.empty? && Array(tests).empty?
      {
        "status" => issues.empty? ? "valid" : "invalid",
        "tests" => results,
        "evidence_refs" => refs,
        "proof_ref" => contract["proof_ref"],
        "proof_status" => contract["proof_ref"].to_s.empty? ? "not_recorded" : "recorded",
        "issues" => issues
      }
    end

    def validate_dependency!(dependency)
      %w[id gem operation language return_domain effect_frame contract].each do |key|
        raise InvalidRegistry, "dependency is missing #{key}" unless dependency.key?(key)
      end
      raise InvalidRegistry, "unknown language #{dependency['language'].inspect}" unless LANGUAGES.include?(dependency["language"])
      raise InvalidRegistry, "unknown effect frame #{dependency['effect_frame'].inspect}" unless FRAMES.include?(dependency["effect_frame"])
      raise InvalidRegistry, "unknown contract status" unless CONTRACT_STATUSES.include?(dependency.dig("contract", "status"))

      version = dependency["version"]
      unless version.nil? || (version.is_a?(String) && !version.strip.empty?)
        raise InvalidRegistry, "version must be a nonempty string"
      end
      native_calls = dependency["native_calls"]
      unless native_calls.nil? || (native_calls.is_a?(Array) && native_calls.all? { |call| call.is_a?(String) && !call.strip.empty? })
        raise InvalidRegistry, "native_calls must be an array of nonempty strings"
      end
      source_paths = dependency["source_paths"]
      unless source_paths.nil? || (source_paths.is_a?(Array) && source_paths.all? { |path| path.is_a?(String) && !path.strip.empty? })
        raise InvalidRegistry, "source_paths must be an array of nonempty strings"
      end
    end

    def check_operation_surface(dependency, root)
      paths = Array(dependency["source_paths"])
      return [] if paths.empty?

      root_absolute = File.expand_path(root)
      missing = paths.reject do |path|
        absolute = File.expand_path(path, root_absolute)
        absolute.start_with?("#{root_absolute}/") && File.file?(absolute)
      end
      return missing.map { |path| "declared dependency source is missing: #{path}" } unless missing.empty?

      text = paths.map { |path| File.read(File.expand_path(path, root_absolute), encoding: "utf-8") }.join("\n")
      return [] if text.include?(dependency.fetch("operation"))

      ["declared operation #{dependency['operation']} is not present in the listed source paths"]
    end

    def validate_native(entry, dependency, entries_by_name, root, expected_target_commit: nil, trust_store: nil, reused_attestation_ids: [], target_commit_issue: nil, verifier_support: {})
      issues = []
      issues << target_commit_issue if target_commit_issue
      %w[gem gem_version platform operation source ffi_contract].each do |key|
        issues << "native entry is missing #{key}" unless entry[key].is_a?(Hash) || (entry[key].is_a?(String) && !entry[key].strip.empty?)
      end
      issues << "native gem does not match the contract" if entry["gem"] && entry["gem"] != dependency["gem"]
      issues << "native operation does not match the contract" if entry["operation"] && entry["operation"] != dependency["operation"]
      issues << "native language does not match the contract" if entry["language"] && entry["language"] != dependency["language"]
      locked_entry = entries_by_name[entry["gem"].to_s]
      locked_version = locked_entry&.fetch("version")
      if locked_version.nil?
        issues << "native gem is not present in the lockfile"
      elsif entry["gem_version"] && entry["gem_version"] != locked_version
        issues << "native gem_version #{entry['gem_version'].inspect} does not match lockfile #{locked_version.inspect}"
      end
      issues.concat(validate_native_artifact(entry["source"], "source", root))
      ffi_artifact = entry["ffi_contract"].is_a?(Hash) && entry["ffi_contract"]["path"] ? entry["ffi_contract"] : nil
      issues.concat(validate_native_artifact(ffi_artifact, "ffi_contract", root)) if ffi_artifact

      ffi_check = validate_ffi_boundary(entry, dependency)
      issues.concat(ffi_check.fetch("issues"))
      declared_boundary = ffi_check["declared_boundary"]
      source_digest = entry["source"].is_a?(Hash) ? entry["source"]["sha256"] : nil
      verification = entry["verification"]
      unless verification.is_a?(Hash)
        return { "status" => "missing", "ffi_boundary" => ffi_check.fetch("boundary"), "issues" => issues + ["native verification block is missing"] }
      end
      tool = verification["tool"]
      issues << "unknown native verification tool #{tool.inspect}" unless NATIVE_TOOLS.include?(tool)
      support = verifier_support.is_a?(Hash) ? verifier_support[tool] : nil
      if support.is_a?(Hash) && support["status"] == "unsupported"
        issues << "native verifier #{tool} is classified unsupported: #{support['reason']}"
      end
      allowed_tools = TOOLS_BY_LANGUAGE.fetch(dependency.fetch("language"), [])
      unless allowed_tools.include?(tool)
        issues << "native verification tool #{tool.inspect} is not a declared verifier for #{dependency['language']}"
      end
      issues << "native verification needs a version" unless verification["version"].to_s.strip != ""
      issues << "native verification needs a result" unless verification["result"].to_s.strip != ""
      execution_kind = verification["execution_kind"]
      issues << "native execution_kind must be synthetic or executed" unless %w[synthetic executed].include?(execution_kind)
      status = verification["status"]
      issues << "unknown native verification status #{status.inspect}" unless NATIVE_STATUSES.include?(status)
      declared_synthetic = verification["synthetic"]
      synthetic = declared_synthetic == true || execution_kind == "synthetic"
      if declared_synthetic == false && execution_kind == "synthetic"
        issues << "native synthetic flag is false but execution_kind is synthetic"
      elsif declared_synthetic == true && execution_kind == "executed"
        issues << "native synthetic flag is true but execution_kind is executed"
      end
      warnings = []
      warnings << "synthetic native evidence is not a real Gem proof" if synthetic
      trust = verification["trust"]
      trust_kind = trust.is_a?(Hash) ? trust["kind"] : trust
      if trust && !TRUST_KINDS.include?(trust_kind)
        issues << "native trust kind #{trust_kind.inspect} is not one of #{TRUST_KINDS.join(', ')}"
      end
      if trust_kind == "kernel_checked" && (synthetic || execution_kind != "executed")
        issues << "kernel_checked trust requires executed, non-synthetic evidence"
      elsif trust_kind == "kernel_checked"
        issues << "native tool evidence cannot claim kernel_checked trust; the Lean kernel does not replay #{tool}"
      end
      certificate = verification["certificate"]
      certificate_check = nil
      tool_run_check = nil
      real_execution = !synthetic && execution_kind == "executed"
      if %w[proved tested].include?(status)
        if !certificate.is_a?(Hash) || certificate["path"].to_s.empty?
          issues << "native #{status} status needs a certificate/artifact path"
        else
          absolute = File.expand_path(certificate["path"], root)
          exists = File.file?(absolute)
          actual = exists ? Digest::SHA256.file(absolute).hexdigest : nil
          issues << "native certificate is missing: #{certificate['path']}" unless exists
          unless certificate["sha256"].to_s.match?(/\A[0-9a-f]{64}\z/)
            issues << "native certificate needs a SHA-256 digest"
          end
          issues << "native certificate digest is stale" if certificate["sha256"] && certificate["sha256"] != actual
          if exists && certificate["kind"] != RailsFormal::NativeContract::CERTIFICATE_KIND && certificate_failed?(absolute)
            issues << "native certificate reports a failed verification"
          end
          certificate_check = { "path" => certificate["path"], "exists" => exists, "sha256" => actual, "kind" => certificate["kind"] }
          if real_execution && (status == "proved" || verification["tool_run"])
            tool_run_check = validate_tool_run(
              verification["tool_run"],
              tool: tool,
              certificate_sha: actual,
              dependency: dependency,
              verification: verification,
              ffi_boundary: declared_boundary,
              source_sha256: source_digest,
              certificate_path: absolute,
              root: root,
              required: status == "proved"
            )
            issues.concat(tool_run_check.fetch("issues"))
          end
        end
      end
      evidence_check = RailsFormal::NativeContract.validate(
        entry: entry,
        dependency: dependency,
        root: root,
        expected_target_commit: expected_target_commit,
        trust_store: trust_store || {},
        ffi_boundary: declared_boundary,
        source_sha256: source_digest,
        lockfile_version: locked_version,
        certificate_path: certificate.is_a?(Hash) ? File.expand_path(certificate["path"].to_s, root) : nil,
        certificate_sha: certificate.is_a?(Hash) && File.file?(File.expand_path(certificate["path"].to_s, root)) ?
          Digest::SHA256.file(File.expand_path(certificate["path"].to_s, root)).hexdigest : nil,
        reused_attestation_ids: reused_attestation_ids
      )
      issues.concat(evidence_check.fetch("issues"))
      warnings.concat(evidence_check.fetch("warnings"))
      result = {
        "status" => status,
        "tool" => tool,
        "version" => verification["version"],
        "result" => verification["result"],
        "execution_kind" => execution_kind,
        "synthetic" => synthetic,
        "real_execution" => real_execution,
        "certificate" => certificate_check,
        "tool_run" => tool_run_check,
        "attestation" => evidence_check["attestation"],
        "certificate_binding" => evidence_check["certificate_binding"],
        "proof_binding" => evidence_check["proof_binding"],
        "target_binding" => evidence_check["target_binding"],
        "external_evidence_valid" => evidence_check["status"] == "valid",
        "trust_boundary" => evidence_check["trust_boundary"] || (trust_kind == "kernel_checked" ? "kernel_claimed" : nil),
        "ffi_boundary" => ffi_check.fetch("boundary"),
        "ffi_boundary_sha256" => declared_boundary ? ffi_boundary_digest(declared_boundary) : nil,
        "trust" => trust || "external_tool_not_kernel_checked",
        "issues" => issues,
        "warnings" => warnings
      }
      if status == "proved" && verification["result"].to_s.downcase.match?(/\b(fail|failed|violation|counterexample)\b/)
        result["issues"] = issues + ["native verifier result #{verification['result'].inspect} does not support proved"]
      end
      result
    end

    # #21 FFI boundary: types, values, errors, ownership, and side effects have
    # to be explicit for a C/Rust call. A file hash alone only says which
    # document was reviewed, not what the boundary permits.
    def validate_ffi_boundary(entry, dependency)
      boundary = entry["ffi_boundary"]
      if boundary.nil? && entry["ffi_contract"].is_a?(Hash) && (FFI_REQUIRED_KEYS - entry["ffi_contract"].keys).empty?
        boundary = entry["ffi_contract"]
      end
      issues = []
      return { "boundary" => nil, "issues" => issues } unless %w[c rust].include?(dependency.fetch("language"))

      unless boundary.is_a?(Hash)
        return { "boundary" => nil, "issues" => ["FFI boundary declaration is required for #{dependency['language']} dependencies"] }
      end
      missing = FFI_REQUIRED_KEYS - boundary.keys
      issues << "FFI boundary is missing #{missing.join(', ')}" unless missing.empty?
      arguments = Array(boundary["argument_types"])
      unless arguments.all? { |item| item.is_a?(Hash) && item["name"].is_a?(String) && item["type"].is_a?(String) }
        issues << "FFI boundary argument_types must be objects with name and type"
      end
      expected_types = EXPECTED_RETURN_TYPES.fetch(dependency.fetch("return_domain"), [])
      unless expected_types.include?(boundary["return_type"].to_s)
        issues << "FFI return_type #{boundary['return_type'].inspect} does not match return_domain #{dependency['return_domain'].inspect}"
      end
      issues << "FFI boundary needs an error_channel" if boundary["error_channel"].to_s.strip.empty?
      unless MEMORY_OWNERSHIPS.include?(boundary["memory_ownership"].to_s)
        issues << "FFI memory_ownership #{boundary['memory_ownership'].inspect} is not one of #{MEMORY_OWNERSHIPS.join(', ')}"
      end
      %w[side_effects callbacks symbols].each do |key|
        value = boundary[key]
        issues << "FFI boundary #{key} must be an array" unless value.is_a?(Array)
      end
      symbols = Array(boundary["symbols"])
      missing_calls = Array(dependency["native_calls"]) - symbols
      issues << "FFI boundary symbols do not cover native calls: #{missing_calls.join(', ')}" unless missing_calls.empty?
      {
        "boundary" => {
          "argument_types" => arguments,
          "return_type" => boundary["return_type"],
          "error_channel" => boundary["error_channel"],
          "memory_ownership" => boundary["memory_ownership"],
          "side_effects" => Array(boundary["side_effects"]),
          "callbacks" => Array(boundary["callbacks"]),
          "symbols" => symbols,
          "thread_safety" => boundary["thread_safety"]
        },
        # Bind tool runs to the boundary exactly as declared, not to the
        # normalized display copy above.
        "declared_boundary" => boundary,
        "issues" => issues
      }
    end

    # Canonical JSON is used to bind a verifier run to the declared FFI
    # boundary. The registry must hash the same boundary representation that a
    # certificate producer hashes, independent of object key order.
    def canonicalize(value)
      RailsFormal::NativeContract.canonicalize(value)
    end

    def ffi_boundary_digest(boundary)
      RailsFormal::NativeContract.ffi_boundary_digest(boundary)
    end

    # Structured certificates are inspectable: when the certificate is a
    # `native_tool_run_certificate` JSON document, its tool/argv/exit/digest/
    # trust fields must agree with the registry record. Plain-text legacy
    # certificates are only digest-bound and failure-scanned.
    def structured_tool_run_certificate(path)
      return nil unless File.file?(path) && File.size(path) < 1_000_000

      document = JSON.parse(File.read(path, encoding: "utf-8", invalid: :replace, undef: :replace))
      document.is_a?(Hash) && document["kind"] == "native_tool_run_certificate" ? document : nil
    rescue JSON::ParserError
      nil
    end

    def validate_tool_run_certificate(path, tool_run:, tool:, boundary_digest:, source_sha256:)
      document = structured_tool_run_certificate(path)
      return { "status" => "not_structured", "issues" => [] } unless document

      issues = []
      tool_run_trust_kind = tool_run["trust"].is_a?(Hash) ? tool_run["trust"]["kind"] : tool_run["trust"]
      issues << "native tool_run certificate tool #{document['tool'].inspect} does not match tool #{tool.inspect}" unless document["tool"] == tool
      unless document["tool_version"] == tool_run["tool_version"]
        issues << "native tool_run certificate tool_version #{document['tool_version'].inspect} does not match #{tool_run['tool_version'].inspect}"
      end
      unless document["language"] == tool_run["language"]
        issues << "native tool_run certificate language #{document['language'].inspect} does not match #{tool_run['language'].inspect}"
      end
      issues << "native tool_run certificate command differs from the recorded argv" unless document["command"] == tool_run["command"]
      unless document["exit_status"] == tool_run["exit_status"]
        issues << "native tool_run certificate exit_status #{document['exit_status'].inspect} does not match #{tool_run['exit_status'].inspect}"
      end

      certificate_output = document["output"].is_a?(Hash) ? document["output"] : {}
      issues << "native tool_run certificate output digest differs from the recorded output digest" unless certificate_output["sha256"] == tool_run["output_sha256"]

      certificate_source = document["source"].is_a?(Hash) ? document["source"] : {}
      issues << "native tool_run certificate source digest differs from the native source artifact" unless certificate_source["sha256"] == source_sha256

      unless document["ffi_boundary_sha256"] == boundary_digest
        issues << "native tool_run certificate FFI boundary digest differs from the declared boundary"
      end

      certificate_trust = document["trust"].is_a?(Hash) ? document["trust"] : {}
      unless certificate_trust["kind"] == tool_run_trust_kind
        issues << "native tool_run certificate trust kind differs from the recorded trust"
      end
      {
        "status" => issues.empty? ? "consistent" : "inconsistent",
        "tool" => document["tool"],
        "tool_version" => document["tool_version"],
        "language" => document["language"],
        "command" => document["command"],
        "exit_status" => document["exit_status"],
        "output_sha256" => certificate_output["sha256"],
        "source_sha256" => certificate_source["sha256"],
        "ffi_boundary_sha256" => document["ffi_boundary_sha256"],
        "trust" => certificate_trust,
        "issues" => issues
      }
    end

    # A real tool run must be self-describing: exact verifier argv, exit
    # status, captured output digest, certificate digest, tool version,
    # language, source digest, FFI-boundary digest, and an external trust
    # record. A failed or synthetic run never satisfies this gate.
    def validate_tool_run(tool_run, tool:, certificate_sha:, dependency:, verification:, ffi_boundary:, source_sha256:, certificate_path:, root:, required:)
      issues = []
      unless tool_run.is_a?(Hash)
        issues << "native proved status needs a recorded tool_run" if required
        return { "status" => "missing", "issues" => issues }
      end
      command = tool_run["command"]
      unless command.is_a?(Array) && command.all? { |arg| arg.is_a?(String) && !arg.strip.empty? } && !command.empty?
        issues << "native tool_run needs a command argv"
        return { "status" => "malformed", "issues" => issues }
      end
      executable = File.basename(command.first).sub(/\.exe\z/i, "")
      accepted_executables = tool == "kani" ? %w[kani kani-driver] : [tool]
      issues << "native tool_run executable #{executable.inspect} does not match tool #{tool.inspect}" unless accepted_executables.include?(executable)

      exit_status = tool_run["exit_status"]
      issues << "native tool_run exited #{exit_status.inspect}" unless exit_status == 0

      tool_version = tool_run["tool_version"].to_s
      issues << "native tool_run needs a tool_version" if tool_version.empty?
      verification_version = verification["version"].to_s
      if !tool_version.empty? && !verification_version.empty? && tool_version != verification_version
        issues << "native tool_run tool_version #{tool_version.inspect} does not match verification version #{verification_version.inspect}"
      end

      language = tool_run["language"].to_s
      issues << "native tool_run needs a language" if language.empty?
      if !language.empty? && language != dependency["language"]
        issues << "native tool_run language #{language.inspect} does not match dependency language #{dependency['language'].inspect}"
      end

      output_sha = tool_run["output_sha256"].to_s
      issues << "native tool_run needs an output SHA-256" unless output_sha.match?(/\A[0-9a-f]{64}\z/)

      captured_at = tool_run["captured_at"].to_s
      issues << "native tool_run needs captured_at" if captured_at.empty?

      source_echo = tool_run["source_sha256"].to_s
      if source_echo.empty?
        issues << "native tool_run needs a source_sha256"
      elsif !source_echo.match?(/\A[0-9a-f]{64}\z/)
        issues << "native tool_run source_sha256 must be a SHA-256"
      elsif source_sha256 && source_echo != source_sha256
        issues << "native tool_run source digest differs from the native source artifact"
      end

      boundary_digest = ffi_boundary ? ffi_boundary_digest(ffi_boundary) : nil
      boundary_echo = tool_run["ffi_boundary_sha256"].to_s
      if %w[c rust].include?(dependency["language"])
        if boundary_echo.empty?
          issues << "native tool_run needs an ffi_boundary_sha256"
        elsif !boundary_echo.match?(/\A[0-9a-f]{64}\z/)
          issues << "native tool_run ffi_boundary_sha256 must be a SHA-256"
        elsif boundary_digest && boundary_echo != boundary_digest
          issues << "native tool_run FFI boundary digest differs from the declared boundary"
        end
      end

      certificate_echo = tool_run["certificate_sha256"].to_s
      if certificate_echo.empty?
        issues << "native tool_run needs a certificate_sha256"
      elsif !certificate_echo.match?(/\A[0-9a-f]{64}\z/)
        issues << "native tool_run certificate_sha256 must be a SHA-256"
      elsif certificate_sha && certificate_echo != certificate_sha
        issues << "native tool_run certificate digest differs from the certificate digest"
      end

      output_path = tool_run["output_path"].to_s
      output_check = nil
      if output_path.empty?
        # Backwards-compatible compact form: the certificate is the captured
        # output. The digest equality is required; it must not be loosened.
        if certificate_sha && !output_sha.empty? && output_sha != certificate_sha
          issues << "native tool_run output digest differs from the certificate digest"
        end
      else
        absolute = File.expand_path(output_path, root)
        exists = File.file?(absolute)
        actual = exists ? Digest::SHA256.file(absolute).hexdigest : nil
        issues << "native tool_run output is missing: #{output_path}" unless exists
        if actual && output_sha.match?(/\A[0-9a-f]{64}\z/) && output_sha != actual
          issues << "native tool_run output digest is stale"
        end
        output_check = { "path" => output_path, "exists" => exists, "sha256" => actual }
      end

      trust = tool_run["trust"]
      trust_kind = trust.is_a?(Hash) ? trust["kind"] : trust
      if trust.nil?
        issues << "native tool_run needs an external trust record"
      elsif !TRUST_KINDS.include?(trust_kind)
        issues << "native tool_run trust kind #{trust_kind.inspect} is not one of #{TRUST_KINDS.join(', ')}"
      elsif trust_kind != "external_tool_not_kernel_checked"
        issues << "native tool_run must record external_tool_not_kernel_checked trust"
      end
      declared_trust_kind = verification["trust"].is_a?(Hash) ? verification["trust"]["kind"] : verification["trust"]
      if declared_trust_kind && trust_kind && declared_trust_kind != trust_kind
        issues << "native tool_run trust kind differs from the verification trust record"
      end

      certificate_consistency = validate_tool_run_certificate(
        certificate_path,
        tool_run: tool_run,
        tool: tool,
        boundary_digest: boundary_digest,
        source_sha256: source_sha256
      )
      issues.concat(certificate_consistency.fetch("issues"))

      {
        "status" => issues.empty? ? "valid" : "invalid",
        "command" => command,
        "exit_status" => exit_status,
        "tool_version" => tool_version,
        "language" => language,
        "output_path" => output_path.empty? ? nil : output_path,
        "output" => output_check,
        "output_sha256" => output_sha,
        "certificate_sha256" => certificate_echo,
        "source_sha256" => source_echo,
        "ffi_boundary_sha256" => boundary_echo,
        "certificate" => certificate_consistency,
        "trust" => trust,
        "captured_at" => captured_at,
        "issues" => issues
      }
    end

    def certificate_failed?(path)
      return false unless File.file?(path) && File.size(path) < 1_000_000

      text = File.read(path, encoding: "utf-8", invalid: :replace, undef: :replace)
      text.match?(/\b(result\s*:\s*)?(FAILED|FAILURE|VIOLATION|COUNTEREXAMPLE)\b/i) ||
        text.match?(/^\s*(FAILED|FAILURE|VIOLATION|COUNTEREXAMPLE)\s*$/i)
    end

    def validate_native_artifact(artifact, label, root)
      return ["native #{label} must be an object with path and sha256"] unless artifact.is_a?(Hash)

      path = artifact["path"].to_s
      digest = artifact["sha256"].to_s
      return ["native #{label} needs a path"] if path.empty?
      return ["native #{label} needs a SHA-256 digest"] unless digest.match?(/\A[0-9a-f]{64}\z/)

      absolute = File.expand_path(path, root)
      return ["native #{label} is missing: #{path}"] unless absolute.start_with?("#{File.expand_path(root)}/") && File.file?(absolute)

      actual = Digest::SHA256.file(absolute).hexdigest
      return ["native #{label} digest is stale: #{path}"] unless actual == digest

      []
    end

    def assurance_cap(frame, status, native_check, issues: [])
      return "S2" unless frame == "pure_return_only"
      return "S2" if native_check && native_check["synthetic"]

      case status
      when "proved"
        real_run = issues.empty? && native_check && native_check["status"] == "proved" &&
                   native_check["execution_kind"] == "executed" &&
                   native_check["real_execution"] == true &&
                   native_check["external_evidence_valid"] == true &&
                   native_check.dig("tool_run", "status") == "valid" &&
                   native_check.dig("attestation", "signature_status") == "verified" &&
                   native_check.dig("certificate_binding", "status") == "valid" &&
                   native_check.dig("proof_binding", "status") == "valid" &&
                   native_check["trust_boundary"] == "external_tool_not_kernel_checked" &&
                   Array(native_check["issues"]).empty?
        real_run ? "S4" : "S3"
      when "tested", "assumed"
        "S3"
      else
        "S2"
      end
    end

    # Backwards-compatible helper: gem names and locked versions only.
    def parse_lockfile(path)
      parse_lockfile_entries(path).group_by { |entry| entry.fetch("gem") }.transform_values do |rows|
        raise InvalidRegistry, "ambiguous lockfile builds for #{rows.first.fetch('gem')}" unless rows.one?

        rows.first.fetch("version")
      end
    end

    # Parses GEM/GIT/PATH sections into exact versions and sources. The nested
    # dependency list is retained so a later change can compare the edge set
    # rather than only the gem names.
    def parse_lockfile_entries(path)
      entries = []
      source = nil
      section = nil
      current = nil
      File.foreach(path, encoding: "utf-8") do |line|
        line = line.chomp
        if line == "GEM" || line == "GIT" || line == "PATH"
          section = line
          source = line
          current = nil
        elsif line.start_with?("  remote:")
          source = "#{section}:#{line.strip.delete_prefix('remote: ')}" if section == "GEM"
        elsif line.start_with?("  revision:")
          source = "GIT:#{line.strip.delete_prefix('revision: ')}" if section == "GIT"
        elsif line == "  specs:"
          current = nil
        elsif (match = line.match(/\A    ([A-Za-z0-9_.-]+) \(([^)]+)\)(?:!)?\z/))
          current = { "gem" => match[1], "version" => match[2], "source" => source, "dependencies" => [] }
          entries << current
        elsif (match = line.match(/\A      ([A-Za-z0-9_.-]+)(?: \(([^)]+)\))?(!)?\z/)) && current
          current.fetch("dependencies") << { "gem" => match[1], "requirement" => match[2], "pinned_to_source" => !match[3].nil? }
        end
      end
      entries
    end
  end
end
