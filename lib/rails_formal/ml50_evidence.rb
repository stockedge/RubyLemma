# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "time"
require_relative "stable_digest"
require_relative "assurance"
require_relative "assurance_sync"
require_relative "ml50_kernel"
require_relative "ml50_execution"

module RailsFormal
  # ML50 cross-language evidence ledger.
  #
  # A criterion is not a label. It is a binding between a stable criterion ID,
  # an independently approved contract, a language and direction, the exact
  # source inputs and produced artifacts, the toolchain pins, the trusted
  # computing base, explicit assumptions, and execution evidence. The report
  # derives proof/test/assumption/unknown status and an assurance level from
  # those bindings; a ledger cannot promote itself by declaring a level.
  #
  # The module deliberately does not write into rails_formal/assurance. It is a
  # foundation API for the multilingual ledger; the parent integration binds
  # the checked-in catalog and the assurance evidence.
  module ML50Evidence
    SCHEMA_VERSION = 1
    CONTRACT_SCHEMA_VERSION = 1
    SNAPSHOT_SCHEMA_VERSION = 1
    LEDGER_KIND = "rails_formal_ml50_evidence_ledger"
    CONTRACT_KIND = "rails_formal_ml50_criterion_contracts"
    SNAPSHOT_KIND = "rails_formal_ml50_github_condition_snapshot"

    STATUSES = %w[proved tested assumed unknown].freeze
    SUCCESS_STATUSES = %w[proved tested].freeze
    LEVELS = %w[L0_unknown L1_executed L2_model_checked L3_proved L4_kernel_proved].freeze
    DIRECTIONS = %w[source_to_model model_to_source].freeze
    DIRECTION_SEGMENTS = { "S2M" => "source_to_model", "M2S" => "model_to_source" }.freeze

    EVIDENCE_KINDS = %w[proof test model_check native_differential replay artifact document unknown].freeze
    EXECUTION_KINDS = %w[test model_check native_differential replay].freeze
    ASSUMPTION_DISPOSITIONS = %w[reviewed open unsupported].freeze
    UNSUCCESSFUL_RESULT = /\b(failed|failure|skipped|unknown|synthetic|not_run|timeout|external|unverified)\b/i
    NONZERO_SKIP = /\b[1-9]\d*\s+skips?\b/i
    CRITERION_ID = /\AML50\.([A-Z0-9_]+)\.(S2M|M2S)\.[A-Z0-9_]+\z/
    HASH_PATTERN = /\A[0-9a-f]{64}\z/
    COMMIT_PATTERN = /\A[0-9a-f]{7,40}\z/
    TEXT_EXTENSIONS = %w[
      .rb .py .go .ts .tsx .js .lean .json .md .yml .yaml .lock .txt .qnt .toml .rbs .sh .c .h .rs
    ].freeze

    class InvalidEvidence < ArgumentError; end

    Context = Struct.new(:root, :ledger, :contracts, :head, :git, :file_cache, keyword_init: true)

    module_function

    def ledger_file(path)
      JSON.parse(File.read(path, encoding: "utf-8"))
    end

    def contracts_file(path)
      JSON.parse(File.read(path, encoding: "utf-8"))
    end

    def snapshot_file(path)
      JSON.parse(File.read(path, encoding: "utf-8"))
    end

    def digest_file(path)
      digest_bytes(path, File.binread(path))
    end

    def digest_bytes(path, data)
      if TEXT_EXTENSIONS.include?(File.extname(path.to_s).downcase)
        data = data.gsub("\r\n", "\n")
      end
      Digest::SHA256.hexdigest(data)
    end

    # CI reproducibility requires stable report metadata. A hosted run sets
    # SOURCE_DATE_EPOCH from the commit timestamp; local runs fall back to the
    # wall clock only when the caller did not request reproducibility.
    def timestamp
      epoch = ENV["SOURCE_DATE_EPOCH"]
      return Time.at(Integer(epoch)).utc.iso8601 if epoch && !epoch.empty?

      Time.now.utc.iso8601
    rescue ArgumentError
      Time.now.utc.iso8601
    end

    def proposition_sha256(text)
      Digest::SHA256.hexdigest(text.to_s.gsub("\r\n", "\n").strip)
    end

    def canonical_contract_sha256(contract)
      RailsFormal::StableDigest.sha256(contract)
    end

    def canonical_json(value)
      RailsFormal::StableDigest.canonical_json(value)
    end

    def check(ledger:, contracts:, root: Dir.pwd, head: nil, git: true)
      raise InvalidEvidence, "ledger must be an object" unless ledger.is_a?(Hash)
      raise InvalidEvidence, "contracts must be an object" unless contracts.is_a?(Hash)

      validate_ledger_shape!(ledger)
      validate_contracts!(contracts)
      validate_languages!(ledger, contracts)

      resolved_head = resolve_head(ledger, root, head, git)
      context = Context.new(
        root: File.expand_path(root), ledger: ledger, contracts: contracts,
        head: resolved_head, git: git, file_cache: {}
      )

      criteria = ledger.fetch("criteria")
      seen = {}
      blockers = []
      rows = criteria.map do |criterion|
        begin
          id = criterion["id"].to_s
          raise InvalidEvidence, "duplicate criterion #{id.inspect}" if seen.key?(id)

          seen[id] = true
          row = validate_criterion!(criterion, context, retain_incomplete: true)
          blockers.concat(row.fetch("blockers"))
          row
        rescue InvalidEvidence => error
          blockers << error.message
          fallback_criterion_row(criterion)
        end
      end

      (contracts.fetch("criteria").keys - seen.keys).each do |missing|
        blockers << "missing contracted criterion #{missing}"
      end
      summary = summarize(rows)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_ml50_evidence_report",
        "generated_at" => timestamp,
        "head" => resolved_head,
        "ok" => blockers.empty?,
        "status" => blockers.empty? ? "verified" : "failed",
        "criterion_count" => criteria.length,
        "status_counts" => summary.fetch("status_counts"),
        "level_counts" => summary.fetch("level_counts"),
        "languages" => summary.fetch("languages"),
        "criteria" => rows,
        "blockers" => blockers,
        "limitations" => [
          "Structural checks alone do not authenticate evidence. The release gate verifies detached signatures.",
          "A tested status is execution evidence for the listed inputs; it is not a proof over all inputs.",
          "An assumed status is a declared unproven dependency, not a success.",
          "An unknown status is not counted as success and cannot close a criterion.",
          "The TCB and assumptions are declared boundaries; the ledger does not prove their soundness."
        ]
      }
    end

    def validate!(**kwargs)
      report = check(**kwargs)
      blockers = report.fetch("blockers")
      raise InvalidEvidence, blockers.join("\n") unless blockers.empty?

      report
    end

    # A release gate treats any criterion that is not proved/tested as
    # incomplete. Assumptions and unknowns remain visible but never close a
    # language/direction slice.
    def condition_snapshot(source, now: Time.now.utc)
      AssuranceSync.validate_snapshot!(source, now: now, expected_repository_id: "R_kgDOWFSSGA",
                                        max_age_hours: AssuranceSync::DEFAULT_MAX_AGE_HOURS)
      records = source.fetch("issues").select do |record|
        (85..160).cover?(record["number"]) || record["title"].to_s.match?(/\bML50\b/i)
      end
      missing = (85..160).to_a - records.map { |record| record["number"] }
      raise InvalidEvidence, "missing ML50 issues: #{missing.join(', ')}" unless missing.empty?

      projected = {
        "schema_version" => SNAPSHOT_SCHEMA_VERSION, "kind" => SNAPSHOT_KIND,
        "repository" => source.fetch("repository"), "captured_at" => source.fetch("captured_at"),
        "issues" => records.sort_by { |record| record.fetch("number") }.map do |record|
          number = record.fetch("number")
          requirements = AssuranceSync.requirement_set(number, record.fetch("body"))
          { "number" => number, "revision" => record.fetch("revision"),
            "body_sha256" => requirements.fetch("body_sha256"),
            "conditions" => requirements.fetch("criteria").map { |c| c.slice("id", "normalized_sha256") } }
        end
      }
      validate_snapshot!(projected)
      projected
    rescue AssuranceSync::InvalidSnapshot, KeyError => e
      raise InvalidEvidence, "invalid GitHub issue snapshot: #{e.message}"
    end

    def gate(ledger:, contracts:, root: Dir.pwd, head: nil, git: true,
             changed_paths: [], snapshot: nil, allow_incomplete: false, live_snapshot: nil)
      report = check(ledger: ledger, contracts: contracts, root: root, head: head, git: git)
      blockers = Array(report.fetch("blockers")).dup

      blockers << "incomplete review cannot satisfy the release gate" if allow_incomplete
      blockers << "the release gate requires Git verification" unless git
      blockers << "the release gate requires a GitHub condition snapshot" unless snapshot
      if live_snapshot && snapshot
        current = condition_snapshot(live_snapshot)
        unless current["issues"] == snapshot["issues"] && current["repository"] == snapshot["repository"]
          blockers << "signed GitHub conditions differ from current issues"
        end
      else
        blockers << "the release gate requires current GitHub issues"
      end
      blockers << "GitHub tracking must be required for release" unless ledger.dig("github_tracking", "required") == true
      report.fetch("criteria").each do |criterion|
        next if SUCCESS_STATUSES.include?(criterion["status"]) && !criterion["conditional"]

        blockers << "criterion #{criterion['id']}: #{criterion['status']} cannot satisfy the release gate"
      end

      invalidation = invalidate(
        ledger: ledger, changed_paths: changed_paths,
        head: report["head"], contract_path: ledger["contracts_path"]
      )
      blockers.concat(Array(invalidation.fetch("blockers")).map { |item| item.fetch("reason") })

      sync = if snapshot
               begin
                 synchronize(ledger: ledger, snapshot: snapshot, contracts: contracts)
               rescue InvalidEvidence => error
                 empty_sync_report.merge(
                   "status" => "stale",
                   "blockers" => [error.message]
                 )
               end
             else
               empty_sync_report
             end
      blockers.concat(Array(sync.fetch("blockers")))

      if git
        begin
          path = "ml50/ci_plan.json"
          verify_blob!(root, path, report.fetch("head"), report.fetch("head"))
          plan = JSON.parse(File.binread(resolve_inside(root, path)))
          blockers.concat(release_toolchain_blockers(ledger, plan))
        rescue InvalidEvidence, JSON::ParserError, KeyError => error
          blockers << error.message
        end
      end

      if git && report["ok"]
        begin
          verify_release!(root, ledger, contracts, snapshot, report["head"])
        rescue InvalidEvidence => error
          blockers << error.message
        end
      end
      blockers.uniq!
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_ml50_evidence_gate",
        "generated_at" => timestamp,
        "head" => report["head"],
        "ok" => blockers.empty?,
        "status" => blockers.empty? ? "passed" : "failed",
        "evidence" => report,
        "invalidation" => invalidation,
        "github_sync" => sync,
        "blockers" => blockers
      }
    end

    def release_toolchain_blockers(ledger, plan)
      pins = plan.fetch("toolchains").to_h { |tool| [tool.fetch("id"), tool] }
      ledger.fetch("criteria").flat_map do |row|
        unless row["toolchains"].is_a?(Array) && row["toolchains"].all?(Hash)
          next ["criterion #{row['id']}: invalid CI toolchains"]
        end

        required = plan.fetch("languages").fetch(row.fetch("language")).fetch("toolchain_ids")
        observed = row["toolchains"].map { |tool| tool["id"] }
        issues = (required - observed).map { |id| "criterion #{row['id']}: missing CI toolchain #{id}" }
        row["toolchains"].each do |tool|
          pin = pins[tool["id"]]
          unless pin && %w[version pin_sha256].all? { |field| tool[field] == pin.fetch(field) }
            issues << "criterion #{row['id']}: CI pin mismatch for #{tool['id']}"
          end
        end
        issues
      end
    end

    def validate_ledger_shape!(ledger)
      unless ledger["schema_version"] == SCHEMA_VERSION && ledger["kind"] == LEDGER_KIND
        raise InvalidEvidence,
              "unsupported ML50 ledger schema #{ledger['schema_version'].inspect}; expected #{SCHEMA_VERSION}"
      end
      raise InvalidEvidence, "ledger criteria must be a nonempty array" unless
        ledger["criteria"].is_a?(Array) && !ledger["criteria"].empty? && ledger["criteria"].all?(Hash)
      raise InvalidEvidence, "ledger toolchains must be an object" unless ledger["toolchains"].is_a?(Hash)
      raise InvalidEvidence, "ledger languages must be an object" unless ledger["languages"].is_a?(Hash)
      ledger["global_dependencies"] = Array(ledger["global_dependencies"])
      unless ledger["global_dependencies"].all? { |path| path.is_a?(String) && !path.strip.empty? }
        raise InvalidEvidence, "ledger global_dependencies must be an array of paths"
      end
      true
    end

    def validate_contracts!(contracts)
      unless contracts["schema_version"] == CONTRACT_SCHEMA_VERSION &&
             contracts["kind"] == CONTRACT_KIND
        raise InvalidEvidence,
              "unsupported ML50 criterion contract schema #{contracts['schema_version'].inspect}"
      end
      criteria = contracts["criteria"]
      raise InvalidEvidence, "criterion contracts must be a nonempty object" unless
        criteria.is_a?(Hash) && !criteria.empty?
      raise InvalidEvidence, "criterion contracts must declare languages" unless
        contracts["languages"].is_a?(Hash) && !contracts["languages"].empty?

      criteria.each do |id, contract|
        validate_contract!(id, contract)
        unless contracts.fetch("languages").key?(contract.fetch("language"))
          raise InvalidEvidence,
                "criterion contract #{id}: undeclared language #{contract['language'].inspect}"
        end
      end
      true
    end

    def validate_contract!(id, contract)
      raise InvalidEvidence, "criterion contract #{id.inspect} has an invalid ID" unless id.to_s.match?(CRITERION_ID)
      raise InvalidEvidence, "criterion contract #{id} must be an object" unless contract.is_a?(Hash)

      %w[language direction property proposition approved_by approval].each do |field|
        value = contract[field]
        raise InvalidEvidence, "criterion contract #{id}: #{field} must be a nonempty string" unless
          value.is_a?(String) && !value.strip.empty?
      end
      raise InvalidEvidence, "criterion contract #{id}: unknown direction #{contract['direction'].inspect}" unless
        DIRECTIONS.include?(contract["direction"])
      unless contract["proposition_sha256"].to_s.match?(HASH_PATTERN)
        raise InvalidEvidence, "criterion contract #{id}: proposition_sha256 must be a SHA-256"
      end
      unless contract["proposition_sha256"] == proposition_sha256(contract["proposition"])
        raise InvalidEvidence, "criterion contract #{id}: proposition_sha256 is stale"
      end

      required = contract["required_evidence"]
      unless required.is_a?(Array) && (required - EVIDENCE_KINDS).empty?
        raise InvalidEvidence, "criterion contract #{id}: invalid required_evidence #{required.inspect}"
      end
      unless required.uniq.length == required.length
        raise InvalidEvidence, "criterion contract #{id}: required_evidence has duplicates"
      end

      required_inputs = contract["required_inputs"]
      unless required_inputs.is_a?(Array) && !required_inputs.empty? &&
             required_inputs.all? { |path| path.is_a?(String) && !path.strip.empty? }
        raise InvalidEvidence, "criterion contract #{id}: required_inputs must be a nonempty path array"
      end

      required_tcb = contract["required_tcb"]
      unless required_tcb.is_a?(Array) &&
             required_tcb.all? { |entry| entry.is_a?(String) && !entry.strip.empty? }
        raise InvalidEvidence, "criterion contract #{id}: required_tcb must be an array of IDs"
      end

      unless [true, false].include?(contract["allow_conditional"])
        raise InvalidEvidence, "criterion contract #{id}: allow_conditional must be true or false"
      end

      theorems = contract["expected_theorems"] || []
      unless theorems.is_a?(Array)
        raise InvalidEvidence, "criterion contract #{id}: expected_theorems must be an array"
      end
      theorems.each do |theorem|
        unless theorem.is_a?(Hash) && theorem["name"].is_a?(String) && !theorem["name"].strip.empty? &&
               theorem["proposition_sha256"].to_s.match?(HASH_PATTERN) &&
               theorem["axioms"].is_a?(Array) && theorem["axioms"].all?(String)
          raise InvalidEvidence, "criterion contract #{id}: invalid expected_theorem #{theorem.inspect}"
        end
        if theorem.key?("lean_module") || theorem.key?("lean_type_sha256")
          unless theorem["lean_module"].is_a?(String) && ML50Kernel::IDENTIFIER.match?(theorem["lean_module"]) &&
                 theorem["lean_type_sha256"].is_a?(String) && HASH_PATTERN.match?(theorem["lean_type_sha256"])
            raise InvalidEvidence, "criterion contract #{id}: invalid Lean module/type binding"
          end
        end
      end
      if required.include?("proof") && theorems.empty?
        raise InvalidEvidence, "criterion contract #{id}: proof evidence needs expected_theorems"
      end
      true
    end

    def validate_languages!(ledger, contracts)
      ledger.fetch("languages").each do |language, profile|
        unless profile.is_a?(Hash) && profile["supported_directions"].is_a?(Array) &&
               !profile["supported_directions"].empty?
          raise InvalidEvidence, "ledger language #{language.inspect} needs supported_directions"
        end
        unknown = profile["supported_directions"] - DIRECTIONS
        raise InvalidEvidence, "ledger language #{language}: unknown directions #{unknown.join(', ')}" unless
          unknown.empty?
      end

      contracts.fetch("languages").each do |language, profile|
        unless profile.is_a?(Hash) && profile["supported_directions"].is_a?(Array) &&
               !profile["supported_directions"].empty?
          raise InvalidEvidence, "language profile #{language.inspect} needs supported_directions"
        end
        unknown = profile["supported_directions"] - DIRECTIONS
        raise InvalidEvidence, "language profile #{language}: unknown directions #{unknown.join(', ')}" unless
          unknown.empty?
      end

      contracts.fetch("criteria").each do |id, contract|
        direction = contract.fetch("direction")
        profile = contracts.fetch("languages").fetch(contract.fetch("language"))
        unless profile.fetch("supported_directions").include?(direction)
          raise InvalidEvidence, "criterion contract #{id}: #{contract['language']} does not support #{direction}"
        end
      end

      ledger.fetch("criteria").each do |criterion|
        next unless criterion.is_a?(Hash) && criterion["language"].is_a?(String)

        language = criterion["language"]
        profile = ledger.fetch("languages")[language]
        raise InvalidEvidence, "ledger does not declare language #{language.inspect}" unless profile
        directions = profile["supported_directions"]
        unless directions.is_a?(Array) && directions.include?(criterion["direction"])
          raise InvalidEvidence,
                "ledger language #{language} does not support direction #{criterion['direction'].inspect}"
        end
      end
      true
    end

    def validate_criterion!(criterion, context, retain_incomplete: false)
      raise InvalidEvidence, "criterion must be an object" unless criterion.is_a?(Hash)
      id = criterion["id"].to_s
      match = id.match(CRITERION_ID)
      raise InvalidEvidence, "criterion #{id.inspect} has an invalid stable ID" unless match

      contract = context.contracts.fetch("criteria")[id]
      raise InvalidEvidence, "criterion #{id}: no independently approved contract" unless contract

      language = criterion["language"].to_s
      direction = criterion["direction"].to_s
      property = criterion["property"].to_s
      raise InvalidEvidence, "criterion #{id}: language must be a nonempty string" if language.empty?
      raise InvalidEvidence, "criterion #{id}: unknown direction #{direction.inspect}" unless DIRECTIONS.include?(direction)
      raise InvalidEvidence, "criterion #{id}: property must be a nonempty string" if property.empty?

      unless match[1].downcase == language.downcase.gsub(/[^a-z0-9]/, "_")
        raise InvalidEvidence, "criterion #{id}: stable ID language segment does not match language #{language.inspect}"
      end
      unless DIRECTION_SEGMENTS.fetch(match[2]) == direction
        raise InvalidEvidence, "criterion #{id}: stable ID direction segment does not match direction #{direction.inspect}"
      end

      unless contract["language"] == language
        raise InvalidEvidence, "criterion #{id}: contract language #{contract['language'].inspect} != criterion language #{language.inspect}"
      end
      unless contract["direction"] == direction
        raise InvalidEvidence, "criterion #{id}: contract direction #{contract['direction'].inspect} != criterion direction #{direction.inspect}"
      end
      unless contract["property"] == property
        raise InvalidEvidence, "criterion #{id}: contract property #{contract['property'].inspect} != criterion property #{property.inspect}"
      end
      unless criterion["contract_sha256"] == canonical_contract_sha256(contract)
        raise InvalidEvidence, "criterion #{id}: contract digest is stale or the contract changed without re-binding"
      end

      commit = criterion["commit"].to_s
      raise InvalidEvidence, "criterion #{id}: commit is required" unless commit.match?(COMMIT_PATTERN)
      verify_commit!(id, commit, context)

      toolchains = validate_toolchains!(id, criterion, context)
      tcb = validate_tcb!(id, criterion, contract)
      assumptions = validate_assumptions!(id, criterion)

      inputs = validate_artifacts!(id, criterion, kind: "input", required: true, context: context)
      if context.git
        paths = inputs.map { |input| input.fetch("path") } + Array(context.ledger["global_dependencies"])
        paths.uniq.each do |path|
          context.file_cache[[:blob, commit, path]] ||= verify_blob!(context.root, path, commit, context.head)
        end
      end
      missing_inputs = Array(contract["required_inputs"]) - inputs.map { |entry| entry.fetch("path") }
      unless missing_inputs.empty?
        raise InvalidEvidence, "criterion #{id}: missing required input(s) #{missing_inputs.join(', ')}"
      end

      artifacts = validate_artifacts!(id, criterion, kind: "artifact", required: false, context: context)

      evidence = criterion["evidence"]
      raise InvalidEvidence, "criterion #{id}: evidence must be an array" unless evidence.is_a?(Array)
      if evidence.empty? && assumptions.empty?
        raise InvalidEvidence, "criterion #{id}: evidence must be nonempty unless assumptions are declared"
      end

      evidence_rows = evidence.each_with_index.map do |item, index|
        validate_evidence_item!(id, item, index, context, contract, {
          language: language, direction: direction, property: property, commit: commit,
          toolchains: toolchains, tcb: tcb, inputs: inputs, artifacts: artifacts
        })
      end

      evidence_ids = evidence_rows.map { |row| row["id"] }
      duplicates = evidence_ids.tally.select { |_value, count| count > 1 }.keys
      raise InvalidEvidence, "criterion #{id}: duplicate evidence ids #{duplicates.join(', ')}" unless duplicates.empty?

      kinds = evidence_rows.map { |row| row.fetch("kind") }.uniq
      missing = Array(contract["required_evidence"]) - kinds
      blockers = []
      unless missing.empty?
        reason = "criterion #{id}: missing required #{missing.join('/')} evidence"
        raise InvalidEvidence, reason unless retain_incomplete
        blockers << reason
      end

      status = missing.empty? ? derive_status(kinds, assumptions) : "unknown"
      status = "unknown" if evidence_rows.any? { |row| EXECUTION_KINDS.include?(row["kind"]) && !row["replayed"] }
      status = "unknown" if evidence_rows.any? { |row| row["kind"] == "proof" && row["kernel_verified"] != true }
      level = derive_level(status, evidence_rows, assumptions)
      if criterion.key?("declared_status") && criterion["declared_status"] != status
        raise InvalidEvidence,
              "criterion #{id}: self-declared status #{criterion['declared_status'].inspect} != derived #{status}"
      end
      if criterion.key?("declared_level")
        unless LEVELS.include?(criterion["declared_level"])
          raise InvalidEvidence, "criterion #{id}: unknown declared level #{criterion['declared_level'].inspect}"
        end
        unless criterion["declared_level"] == level
          raise InvalidEvidence,
                "criterion #{id}: self-declared level #{criterion['declared_level']} != derived #{level}"
        end
      end

      if kinds.include?("proof") && !assumptions.empty? && contract["allow_conditional"] != true
        raise InvalidEvidence, "criterion #{id}: conditional proof is not permitted by the contract"
      end

      {
        "id" => id,
        "language" => language,
        "direction" => direction,
        "property" => property,
        "status" => status,
        "level" => level,
        "conditional" => !assumptions.empty?,
        "contract_sha256" => criterion["contract_sha256"],
        "commit" => commit,
        "toolchains" => toolchains.values,
        "tcb" => tcb,
        "assumptions" => assumptions,
        "input_count" => inputs.length,
        "artifact_count" => artifacts.length,
        "components" => component_counts(evidence_rows),
        "evidence" => evidence_rows,
        "blockers" => blockers
      }
    end

    def validate_toolchains!(id, criterion, context)
      entries = criterion["toolchains"]
      raise InvalidEvidence, "criterion #{id}: toolchains must be a nonempty array" unless
        entries.is_a?(Array) && !entries.empty?

      declared = context.ledger.fetch("toolchains")
      entries.to_h do |entry|
        unless entry.is_a?(Hash)
          raise InvalidEvidence, "criterion #{id}: toolchain entries must be objects"
        end
        entry_id = entry["id"].to_s
        raise InvalidEvidence, "criterion #{id}: toolchain id is required" if entry_id.empty?
        known = declared[entry_id]
        raise InvalidEvidence, "criterion #{id}: undeclared toolchain #{entry_id.inspect}" unless known
        %w[version pin_sha256].each do |field|
          unless entry[field].is_a?(String) && !entry[field].strip.empty?
            raise InvalidEvidence, "criterion #{id}: toolchain #{entry_id} needs #{field}"
          end
        end
        unless entry["pin_sha256"].match?(HASH_PATTERN)
          raise InvalidEvidence, "criterion #{id}: toolchain #{entry_id} pin_sha256 must be a SHA-256"
        end
        %w[version pin_sha256].each do |field|
          unless entry[field] == known[field]
            raise InvalidEvidence,
                  "criterion #{id}: toolchain #{entry_id} #{field} does not match the ledger pin"
          end
        end

        [entry_id, {
          "id" => entry_id,
          "version" => entry["version"],
          "pin_sha256" => entry["pin_sha256"],
          "profile" => entry["profile"] || known["profile"]
        }]
      end
    end

    def validate_tcb!(id, criterion, contract)
      tcb = criterion["tcb"]
      raise InvalidEvidence, "criterion #{id}: tcb must be a nonempty array" unless
        tcb.is_a?(Array) && !tcb.empty?

      rows = tcb.map do |entry|
        unless entry.is_a?(Hash) && entry["id"].is_a?(String) && !entry["id"].strip.empty? &&
               entry["version"].is_a?(String) && !entry["version"].strip.empty?
          raise InvalidEvidence, "criterion #{id}: invalid TCB entry #{entry.inspect}"
        end
        [true, false, nil].include?(entry["kernel_checked"]) ||
          raise(InvalidEvidence, "criterion #{id}: TCB #{entry['id']} kernel_checked must be true/false")
        {
          "id" => entry["id"], "version" => entry["version"],
          "role" => entry["role"].to_s, "kernel_checked" => entry["kernel_checked"]
        }
      end
      toolchains = Array(criterion["toolchains"]).to_h { |entry| [entry["id"], entry] }
      rows.each do |entry|
        pinned = toolchains[entry["id"]]
        next unless pinned && pinned["version"] != entry["version"]

        raise InvalidEvidence,
              "criterion #{id}: TCB #{entry['id']} version #{entry['version'].inspect} does not match the toolchain pin"
      end
      ids = rows.map { |row| row.fetch("id") }
      duplicates = ids.tally.select { |_value, count| count > 1 }.keys
      raise InvalidEvidence, "criterion #{id}: duplicate TCB ids #{duplicates.join(', ')}" unless duplicates.empty?

      missing = Array(contract["required_tcb"]) - ids
      raise InvalidEvidence, "criterion #{id}: missing required TCB #{missing.join(', ')}" unless missing.empty?
      rows
    end

    def validate_assumptions!(id, criterion)
      assumptions = criterion["assumptions"] || []
      raise InvalidEvidence, "criterion #{id}: assumptions must be an array" unless assumptions.is_a?(Array)

      assumptions.map do |assumption|
        unless assumption.is_a?(Hash)
          raise InvalidEvidence, "criterion #{id}: assumptions must be objects"
        end
        %w[id text provenance disposition].each do |field|
          value = assumption[field]
          raise InvalidEvidence, "criterion #{id}: assumption is missing #{field}" unless
            value.is_a?(String) && !value.strip.empty?
        end
        unless ASSUMPTION_DISPOSITIONS.include?(assumption["disposition"])
          raise InvalidEvidence,
                "criterion #{id}: assumption #{assumption['id']} has unknown disposition #{assumption['disposition'].inspect}"
        end
        {
          "id" => assumption["id"],
          "text" => assumption["text"],
          "provenance" => assumption["provenance"],
          "disposition" => assumption["disposition"]
        }
      end
    end

    def validate_artifacts!(id, criterion, kind:, required:, context:)
      field = kind == "input" ? "inputs" : "artifacts"
      entries = criterion[field] || []
      raise InvalidEvidence, "criterion #{id}: #{field} must be an array" unless entries.is_a?(Array)
      if required && entries.empty?
        raise InvalidEvidence, "criterion #{id}: #{field} must be nonempty"
      end

      entries.map do |entry|
        unless entry.is_a?(Hash)
          raise InvalidEvidence, "criterion #{id}: #{field} entries must be objects"
        end
        path = entry["path"].to_s
        digest = entry["sha256"].to_s
        raise InvalidEvidence, "criterion #{id}: #{kind} path is required" if path.strip.empty?
        raise InvalidEvidence, "criterion #{id}: #{kind} #{path} needs a SHA-256" unless digest.match?(HASH_PATTERN)

        absolute = resolve_inside(context.root, path)
        raise InvalidEvidence, "criterion #{id}: #{kind} is missing: #{path}" unless File.file?(absolute)
        current = context.file_cache[absolute] ||= digest_file(absolute)
        raise InvalidEvidence, "criterion #{id}: #{kind} digest is stale: #{path}" unless current == digest

        {
          "path" => path, "sha256" => digest,
          "kind" => entry["kind"] || kind,
          "role" => entry["role"]
        }
      end
    end

    def validate_evidence_item!(criterion_id, item, index, context, contract, binding)
      raise InvalidEvidence, "criterion #{criterion_id}: evidence #{index} must be an object" unless item.is_a?(Hash)
      kind = item["kind"].to_s
      raise InvalidEvidence, "criterion #{criterion_id}: unknown evidence kind #{kind.inspect}" unless
        EVIDENCE_KINDS.include?(kind)
      id = item["id"].to_s
      raise InvalidEvidence, "criterion #{criterion_id}: evidence #{index} needs an id" if id.strip.empty?

      %w[language direction property].each do |field|
        expected = binding.fetch(field.to_sym)
        actual = item[field].to_s
        unless actual == expected
          raise InvalidEvidence,
                "criterion #{criterion_id}: evidence #{id} #{field} #{actual.inspect} != criterion #{expected.inspect}"
        end
      end
      unless item["commit"].to_s == binding.fetch(:commit)
        raise InvalidEvidence, "criterion #{criterion_id}: evidence #{id} commit does not match the criterion binding"
      end

      evidence_toolchains = item["toolchains"] || []
      raise InvalidEvidence, "criterion #{criterion_id}: evidence #{id} toolchains must be an array" unless
        evidence_toolchains.is_a?(Array)
      unknown_toolchains = evidence_toolchains - binding.fetch(:toolchains).keys
      unless unknown_toolchains.empty?
        raise InvalidEvidence,
              "criterion #{criterion_id}: evidence #{id} uses toolchains outside the criterion binding: #{unknown_toolchains.join(', ')}"
      end

      reference_input!(criterion_id, id, item["input"], binding.fetch(:inputs)) if item["input"]
      Array(item["artifacts"]).each do |artifact|
        reference_artifact!(criterion_id, id, artifact, binding.fetch(:artifacts))
      end

      row = {
        "id" => id, "kind" => kind,
        "language" => item["language"], "direction" => item["direction"],
        "property" => item["property"], "commit" => item["commit"],
        "result" => item["result"].to_s
      }

      case kind
      when "proof"
        if item.key?("result") && !["proved", "passed"].include?(item["result"])
          raise InvalidEvidence,
                "criterion #{criterion_id}: proof evidence #{id} reports #{item['result'].inspect}, not a proof"
        end
        row.merge!(validate_proof!(criterion_id, id, item, contract, binding, context))
      when *EXECUTION_KINDS
        row.merge!(validate_execution!(criterion_id, id, item, kind, binding, context))
      when "unknown"
        reason = item["reason"].to_s
        raise InvalidEvidence, "criterion #{criterion_id}: unknown evidence #{id} needs a reason" if reason.strip.empty?
        raise InvalidEvidence, "criterion #{criterion_id}: unknown evidence #{id} cannot claim a passed result" if
          item["result"].to_s == "passed"

        row["reason"] = reason
        row["result"] = "unknown"
      when "document", "artifact"
        path = item["path"].to_s
        digest = item["sha256"].to_s
        raise InvalidEvidence, "criterion #{criterion_id}: #{kind} evidence #{id} needs path and SHA-256" unless
          !path.strip.empty? && digest.match?(HASH_PATTERN)
        reference_artifact!(criterion_id, id, { "path" => path, "sha256" => digest }, binding.fetch(:artifacts))
        row["path"] = path
        row["sha256"] = digest
      end

      unless row["result"].to_s.match?(UNSUCCESSFUL_RESULT)
        # proof/test results are validated by their own branch; artifact and
        # document results are informational and must not be empty.
      end
      if (["proof"] + EXECUTION_KINDS).include?(kind) && row["result"].to_s.match?(UNSUCCESSFUL_RESULT)
        raise InvalidEvidence, "criterion #{criterion_id}: evidence #{id} reports unsuccessful result #{row['result'].inspect}"
      end
      row
    end

    def validate_proof!(criterion_id, id, item, contract, binding, context)
      theorem = item["theorem"]
      raise InvalidEvidence, "criterion #{criterion_id}: proof evidence #{id} needs a theorem object" unless
        theorem.is_a?(Hash)
      %w[name proposition_sha256 verifier artifact axioms].each do |field|
        raise InvalidEvidence, "criterion #{criterion_id}: proof evidence #{id} needs theorem.#{field}" unless
          theorem.key?(field)
      end
      unless theorem["verifier_version"].is_a?(String) && !theorem["verifier_version"].strip.empty?
        raise InvalidEvidence,
              "criterion #{criterion_id}: proof evidence #{id} needs theorem.verifier_version"
      end
      expected = Array(contract["expected_theorems"]).find { |entry| entry["name"] == theorem["name"] }
      unless expected
        raise InvalidEvidence,
              "criterion #{criterion_id}: theorem #{theorem['name'].inspect} is unrelated to the contracted proposition"
      end
      unless theorem["proposition_sha256"] == expected["proposition_sha256"] &&
             theorem["proposition_sha256"] == contract["proposition_sha256"]
        raise InvalidEvidence,
              "criterion #{criterion_id}: theorem proposition does not match the contracted proposition"
      end
      unless Array(theorem["axioms"]).sort == Array(expected["axioms"]).sort
        raise InvalidEvidence, "criterion #{criterion_id}: theorem axioms do not match the contracted closure"
      end
      unless theorem["axioms"].is_a?(Array)
        raise InvalidEvidence, "criterion #{criterion_id}: theorem axioms must be an array"
      end
      unless theorem["kernel_verified"] == true
        raise InvalidEvidence,
              "criterion #{criterion_id}: proof evidence #{id} is not kernel-verified and cannot claim a proof"
      end

      verifier = theorem["verifier"].to_s
      raise InvalidEvidence, "criterion #{criterion_id}: proof #{id} has no verifier" if verifier.empty?
      kernel = Array(binding.fetch(:tcb)).find { |row| row["id"] == verifier }
      unless kernel && kernel["kernel_checked"] == true
        raise InvalidEvidence,
              "criterion #{criterion_id}: verifier #{verifier.inspect} is not a kernel-checked TCB component"
      end
      unless kernel["version"] == theorem["verifier_version"]
        raise InvalidEvidence,
              "criterion #{criterion_id}: proof verifier version #{theorem['verifier_version'].inspect} " \
              "does not match the TCB pin #{kernel['version'].inspect}"
      end
      unless binding.fetch(:toolchains).key?(verifier)
        raise InvalidEvidence,
              "criterion #{criterion_id}: proof verifier #{verifier.inspect} is not a criterion toolchain"
      end

      artifact = theorem["artifact"]
      raise InvalidEvidence, "criterion #{criterion_id}: proof #{id} needs theorem.artifact" unless
        artifact.is_a?(Hash)
      reference_artifact!(criterion_id, id, artifact, binding.fetch(:artifacts))
      begin
        document = JSON.parse(File.binread(resolve_inside(context.root, artifact.fetch("path"))))
      rescue JSON::ParserError
        raise InvalidEvidence, "criterion #{criterion_id}: invalid proof artifact JSON"
      end
      expected_fields = theorem.slice("name", "proposition_sha256", "verifier", "verifier_version", "axioms", "kernel_verified")
      unless document.is_a?(Hash) && document["criterion"] == criterion_id &&
             document["language"] == binding.fetch(:language) &&
             document["commit"] == binding.fetch(:commit) && document["theorem"] == expected_fields
        raise InvalidEvidence, "criterion #{criterion_id}: proof artifact does not match the bound theorem"
      end

      audit = nil
      if context.git
        raise InvalidEvidence, "criterion #{criterion_id}: missing independent Lean module/type binding" unless
          expected["lean_module"] && HASH_PATTERN.match?(expected["lean_type_sha256"].to_s)
        path = "ml50/evidence_contracts.json"
        unless verifier == "lean4" && File.identical?(context.root, ML50Kernel::ROOT) &&
               context.ledger["contracts_path"] == path && contracts_file(File.join(context.root, path)) == context.contracts
          raise InvalidEvidence, "criterion #{criterion_id}: proof needs the project Lean kernel and reviewed contracts"
        end
        verify_blob!(context.root, path, binding.fetch(:commit), context.head)
        unless ML50Kernel.run("git", "status", "--porcelain", "--untracked-files=normal", "--",
                              "formal", "lakefile.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain").empty?
          raise InvalidEvidence, "criterion #{criterion_id}: uncommitted Lean dependencies"
        end
        audit = ML50Kernel.verify!(expected, theorem.fetch("verifier_version"))
      end

      {
        "theorem" => theorem["name"],
        "proposition_sha256" => theorem["proposition_sha256"],
        "verifier" => verifier,
        "verifier_version" => theorem["verifier_version"],
        "axioms" => Array(theorem["axioms"]),
        "artifact" => artifact,
        "kernel_verified" => !audit.nil?,
        "kernel_audit" => audit,
        "result" => audit ? "proved" : "metadata_only"
      }
    rescue ML50Kernel::Failure => e
      raise InvalidEvidence, "criterion #{criterion_id}: kernel replay failed: #{e.message}"
    end

    def validate_execution!(criterion_id, id, item, kind, binding, context)
      execution = item["execution"]
      raise InvalidEvidence, "criterion #{criterion_id}: #{kind} evidence #{id} needs execution evidence" unless
        execution.is_a?(Hash)

      command = execution["command"]
      valid_command = (command.is_a?(String) && !command.strip.empty?) ||
                      (command.is_a?(Array) && !command.empty? &&
                       command.all? { |part| part.is_a?(String) && !part.strip.empty? })
      raise InvalidEvidence, "criterion #{criterion_id}: #{kind} evidence #{id} needs a command" unless valid_command
      unless execution["exit_code"].eql?(0) && execution["result"] == "passed" && item["result"] == "passed"
        raise InvalidEvidence,
              "criterion #{criterion_id}: #{kind} evidence #{id} did not pass (exit=#{execution['exit_code'].inspect}, result=#{execution['result'].inspect})"
      end
      %w[tests failures errors skips].each do |field|
        value = execution[field]
        raise InvalidEvidence, "criterion #{criterion_id}: #{kind} evidence #{id} needs #{field}" unless
          value.is_a?(Integer) && value >= 0
      end
      raise InvalidEvidence, "criterion #{criterion_id}: #{kind} evidence #{id} executed no tests" unless
        execution["tests"].positive?
      if execution["failures"].positive? || execution["errors"].positive? || execution["skips"].positive?
        raise InvalidEvidence,
              "criterion #{criterion_id}: #{kind} evidence #{id} has failures/errors/skips " \
              "(#{execution['failures']}/#{execution['errors']}/#{execution['skips']})"
      end

      input = execution["input"].to_s
      input_row = reference_input!(criterion_id, id, input, binding.fetch(:inputs))
      raise InvalidEvidence, "criterion #{criterion_id}: #{kind} evidence #{id} input is not in the criterion binding" unless
        input_row
      if execution["input_sha256"] != input_row["sha256"] || (item["input"] && item["input"] != input)
        raise InvalidEvidence, "criterion #{criterion_id}: #{kind} evidence #{id} input digest is stale"
      end

      log_path = execution["log"].to_s
      log_sha = execution["log_sha256"].to_s
      raise InvalidEvidence, "criterion #{criterion_id}: #{kind} evidence #{id} needs a log path" if log_path.strip.empty?
      raise InvalidEvidence, "criterion #{criterion_id}: #{kind} evidence #{id} log needs a SHA-256" unless
        log_sha.match?(HASH_PATTERN)
      reference_artifact!(criterion_id, id, { "path" => log_path, "sha256" => log_sha },
                          binding.fetch(:artifacts))

      absolute = resolve_inside(context.root, log_path)
      raise InvalidEvidence, "criterion #{criterion_id}: #{kind} evidence #{id} log is missing" unless File.file?(absolute)
      raise InvalidEvidence, "criterion #{criterion_id}: #{kind} evidence #{id} log digest is stale" unless
        digest_file(absolute) == log_sha

      text = File.read(absolute, encoding: "utf-8", invalid: :replace, undef: :replace)
      if text.match?(UNSUCCESSFUL_RESULT) || text.match?(NONZERO_SKIP) ||
         text.match?(/\b[1-9]\d*\s+(?:failures?|errors?|skips?|skipped)\b/i)
        raise InvalidEvidence,
              "criterion #{criterion_id}: #{kind} evidence #{id} log contains a failure or skip result"
      end
      summaries = text.scan(/^(\d+) runs?, (\d+) assertions?, (\d+) failures?, (\d+) errors?, (\d+) skips?\s*$/)
      counts = execution.values_at("tests", "assertions", "failures", "errors", "skips")
      unless counts[1].is_a?(Integer) && counts[1].positive? && summaries.map { |row| row.map(&:to_i) } == [counts]
        raise InvalidEvidence, "criterion #{criterion_id}: #{kind} evidence #{id} needs one matching execution summary"
      end

      if context.git
        language = binding.fetch(:language)
        contract = context.contracts.fetch("criteria").fetch(criterion_id)
        unless File.identical?(context.root, ML50Execution::ROOT) && command == ML50Execution.command(language) &&
               %w[test native_differential].include?(kind) && contract.fetch("required_evidence").include?(kind) &&
               contract.fetch("required_inputs") == [input] && binding.fetch(:commit) == context.head
          raise InvalidEvidence, "criterion #{criterion_id}: unbound execution command, input, kind or commit"
        end
        replay = context.file_cache[[:execution, language]] ||= ML50Execution.capture(language)
        unless replay == text.gsub("\r\n", "\n")
          raise InvalidEvidence, "criterion #{criterion_id}: log differs from native replay"
        end
        record = JSON.parse(replay.lines.first)
        entry = record.fetch("criteria").fetch(criterion_id, nil)
        unless record["commit"] == context.head && entry && entry["input"] == input &&
               entry["sha256"] == input_row["sha256"] && entry["proposition_sha256"] == contract["proposition_sha256"]
          raise InvalidEvidence, "criterion #{criterion_id}: native replay binding mismatch"
        end
        record.fetch("versions").each do |tool, version|
          unless Array(item["toolchains"]).include?(tool) && binding.fetch(:toolchains).dig(tool, "version") == version
            raise InvalidEvidence, "criterion #{criterion_id}: native replay toolchain mismatch for #{tool}"
          end
        end
      end
      {
        "command" => command, "input" => input, "input_sha256" => input_row["sha256"],
        "log" => log_path, "log_sha256" => log_sha,
        "tests" => execution["tests"], "assertions" => execution["assertions"],
        "failures" => execution["failures"], "errors" => execution["errors"],
        "skips" => execution["skips"], "replayed" => context.git == true,
        "result" => context.git ? "passed" : "metadata_only"
      }
    rescue ML50Execution::Failure => e
      raise InvalidEvidence, "criterion #{criterion_id}: #{e.message}"
    end

    def reference_input!(criterion_id, evidence_id, path, inputs)
      return nil if path.to_s.strip.empty?

      row = Array(inputs).find { |entry| entry["path"] == path.to_s }
      raise InvalidEvidence,
            "criterion #{criterion_id}: evidence #{evidence_id} input #{path.inspect} is not declared by the criterion" unless
        row
      row
    end

    def reference_artifact!(criterion_id, evidence_id, artifact, artifacts)
      unless artifact.is_a?(Hash)
        raise InvalidEvidence, "criterion #{criterion_id}: evidence #{evidence_id} artifact must be an object"
      end
      path = artifact["path"].to_s
      digest = artifact["sha256"].to_s
      row = Array(artifacts).find { |entry| entry["path"] == path }
      unless row && row["sha256"] == digest
        raise InvalidEvidence,
              "criterion #{criterion_id}: evidence #{evidence_id} artifact #{path.inspect} is not in the criterion binding"
      end
      row
    end

    def derive_status(kinds, assumptions)
      return "unknown" if kinds.include?("unknown")
      return "assumed" unless assumptions.empty?
      return "proved" if kinds.include?("proof")
      return "tested" if (EXECUTION_KINDS & kinds).any?

      "unknown"
    end

    def derive_level(status, evidence_rows, assumptions)
      case status
      when "proved"
        proofs = evidence_rows.select { |row| row.fetch("kind") == "proof" }
        unconditional = assumptions.empty? &&
                        proofs.all? { |row| row["verifier"] && row["kernel_verified"] == true }
        unconditional ? "L4_kernel_proved" : "L3_proved"
      when "tested"
        kinds = evidence_rows.map { |row| row.fetch("kind") }
        (kinds & %w[model_check native_differential replay]).any? ? "L2_model_checked" : "L1_executed"
      else
        "L0_unknown"
      end
    end

    def component_counts(evidence_rows)
      counts = EVIDENCE_KINDS.to_h { |kind| [kind, 0] }
      evidence_rows.each { |row| counts[row.fetch("kind")] += 1 }
      counts
    end

    def summarize(rows)
      status_counts = STATUSES.to_h { |status| [status, rows.count { |row| row["status"] == status }] }
      level_counts = LEVELS.to_h { |level| [level, rows.count { |row| row["level"] == level }] }
      languages = rows.group_by { |row| row["language"] }.transform_values do |items|
        items.group_by { |row| row["direction"] }.transform_values do |direction_items|
          {
            "criteria" => direction_items.length,
            "status_counts" => STATUSES.to_h do |status|
              [status, direction_items.count { |row| row["status"] == status }]
            end,
            "successful" => direction_items.all? { |row| SUCCESS_STATUSES.include?(row["status"]) }
          }
        end
      end
      {
        "status_counts" => status_counts,
        "level_counts" => level_counts,
        "languages" => languages
      }
    end

    def fallback_criterion_row(criterion)
      {
        "id" => criterion.is_a?(Hash) ? criterion["id"] : nil,
        "language" => criterion.is_a?(Hash) ? criterion["language"] : nil,
        "direction" => criterion.is_a?(Hash) ? criterion["direction"] : nil,
        "property" => criterion.is_a?(Hash) ? criterion["property"] : nil,
        "status" => "unknown",
        "level" => "L0_unknown",
        "conditional" => false,
        "components" => EVIDENCE_KINDS.to_h { |kind| [kind, 0] },
        "evidence" => [],
        "blockers" => ["criterion failed structural validation"]
      }
    end

    # --- dependency-change invalidation and GitHub condition synchronization ---

    def invalidate(ledger:, changed_paths:, head:, contract_path: nil)
      criteria = ledger.fetch("criteria")
      changed = Array(changed_paths).map(&:to_s).uniq.sort
      global_paths = Array(ledger["global_dependencies"]).dup
      global_paths << contract_path if contract_path
      global_changes = changed & global_paths.uniq
      decisions = criteria.map do |criterion|
        next fallback_invalidation_row(criterion) unless criterion.is_a?(Hash) && criterion["id"].is_a?(String)

        paths = binding_paths(criterion)
        changed_inputs = changed & paths
        global = !global_changes.empty?
        required = !changed_inputs.empty? || global
        at_head = commit_at_head?(criterion["commit"], head)
        reasons = []
        if required && !at_head
          reasons << {
            "kind" => "stale_reverification",
            "criterion" => criterion["id"],
            "reason" => "inputs changed; binding commit #{criterion['commit'].inspect} must be refreshed to head #{head}"
          }
        end
        {
          "criterion" => criterion["id"],
          "language" => criterion["language"],
          "direction" => criterion["direction"],
          "binding_paths" => paths,
          "changed_inputs" => changed_inputs,
          "global_dependency_change" => global,
          "reverification_required" => required,
          "binding_commit" => criterion["commit"],
          "reverified_at_head" => at_head,
          "blockers" => reasons
        }
      end
      mapped = decisions.flat_map { |row| Array(row["changed_inputs"]) }.uniq
      unmapped = changed.reject { |path| mapped.include?(path) || global_paths.include?(path) }
      blockers = decisions.flat_map { |row| Array(row["blockers"]) }
      status = if !blockers.empty?
        "failed"
      elsif !global_changes.empty?
        "full_reverification"
      elsif decisions.any? { |row| row["reverification_required"] }
        "incremental_reverification"
      else
        "no_criteria_changed"
      end
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_ml50_invalidation",
        "head" => head,
        "changed_paths" => changed,
        "global_dependency_changes" => global_changes,
        "unmapped_paths" => unmapped,
        "fallback_full" => !unmapped.empty? || !global_changes.empty?,
        "status" => status,
        "criteria" => decisions,
        "blockers" => blockers,
        "limitations" => [
          "Only declared inputs/artifacts and global dependencies invalidate a binding; unmapped changes force a full re-run.",
          "A refreshed commit still requires the evidence digests and contract hash to match."
        ]
      }
    end

    def binding_paths(criterion)
      paths = []
      Array(criterion["inputs"]).each { |entry| paths << entry["path"] if entry.is_a?(Hash) }
      Array(criterion["artifacts"]).each { |entry| paths << entry["path"] if entry.is_a?(Hash) }
      Array(criterion["evidence"]).each do |item|
        next unless item.is_a?(Hash)
        paths << item["path"] if item["path"]
        paths << item.dig("theorem", "artifact", "path") if item["theorem"].is_a?(Hash)
        paths << item.dig("execution", "log") if item["execution"].is_a?(Hash)
      end
      paths.compact.map(&:to_s).reject(&:empty?).uniq.sort
    end

    def fallback_invalidation_row(criterion)
      {
        "criterion" => criterion.is_a?(Hash) ? criterion["id"] : nil,
        "language" => criterion.is_a?(Hash) ? criterion["language"] : nil,
        "direction" => criterion.is_a?(Hash) ? criterion["direction"] : nil,
        "binding_paths" => [], "changed_inputs" => [], "global_dependency_change" => false,
        "reverification_required" => false, "binding_commit" => nil,
        "reverified_at_head" => false, "blockers" => []
      }
    end

    def commit_at_head?(binding_commit, head)
      return false if binding_commit.to_s.empty? || head.to_s.empty?

      expected = head.to_s.downcase
      actual = binding_commit.to_s.downcase
      expected == actual || expected.start_with?(actual)
    end

    def synchronize(ledger:, snapshot:, contracts: nil)
      validate_snapshot!(snapshot)
      contracts ||= ledger["contracts"]
      records = snapshot.fetch("issues").to_h { |record| [record.fetch("number"), record] }
      blockers = []
      rows = []
      required = ledger.dig("github_tracking", "required") == true
      if snapshot["repository"] != "stockedge/lean-ruby-transpiler"
        blockers << "GitHub snapshot belongs to another repository"
      end
      covered = []

      ledger.fetch("criteria").each do |criterion|
        unless criterion.is_a?(Hash) && criterion["id"].is_a?(String) && criterion["id"].match?(CRITERION_ID)
          blockers << "invalid criterion in GitHub synchronization"
          next
        end

        binding = criterion["github"]
        unless binding.is_a?(Hash)
          if ledger.dig("github_tracking", "required") == true
            blockers << "criterion #{criterion['id']}: GitHub condition binding is required"
          end
          next
        end

        %w[issue condition_id body_sha256 condition_sha256 revision].each do |field|
          unless binding.key?(field) && !binding[field].to_s.strip.empty?
            blockers << "criterion #{criterion['id']}: github.#{field} is required"
          end
        end
        next if blockers.any? { |message| message.include?("criterion #{criterion['id']}: github.") }

        record = records[binding["issue"]]
        unless record
          blockers << "criterion #{criterion['id']}: issue ##{binding['issue']} is absent from the GitHub snapshot"
          next
        end
        if record["body_sha256"] != binding["body_sha256"]
          blockers << "criterion #{criterion['id']}: issue ##{binding['issue']} body changed; old evidence is invalidated"
        end
        if record["revision"] != binding["revision"]
          blockers << "criterion #{criterion['id']}: issue ##{binding['issue']} revision changed; re-audit the condition"
        end
        condition = Array(record["conditions"]).find { |entry| entry["id"] == binding["condition_id"] }
        unless condition
          blockers << "criterion #{criterion['id']}: condition #{binding['condition_id']} is absent from issue ##{binding['issue']}"
          next
        end
        covered << [record["number"], condition["id"]]
        if condition["normalized_sha256"] != binding["condition_sha256"]
          blockers << "criterion #{criterion['id']}: condition #{binding['condition_id']} text changed; evidence is stale"
        end
        rows << {
          "criterion" => criterion["id"],
          "issue" => binding["issue"],
          "condition_id" => binding["condition_id"],
          "body_matches" => record["body_sha256"] == binding["body_sha256"],
          "condition_matches" => condition["normalized_sha256"] == binding["condition_sha256"],
          "revision_matches" => record["revision"] == binding["revision"]
        }
      end

      if required
        snapshot.fetch("issues").each do |record|
          record.fetch("conditions").each do |condition|
            next if covered.include?([record["number"], condition["id"]])

            blockers << "issue ##{record['number']}: GitHub condition #{condition['id']} has no ledger criterion"
          end
        end
      end

      {
        "schema_version" => SNAPSHOT_SCHEMA_VERSION,
        "kind" => "rails_formal_ml50_github_sync_report",
        "captured_at" => snapshot["captured_at"],
        "repository" => snapshot["repository"],
        "status" => blockers.empty? ? "synchronized" : "stale",
        "criteria" => rows,
        "blockers" => blockers,
        "limitations" => [
          "The snapshot is an input, not a proof of the GitHub API response.",
          "A matched condition hash says the body text is unchanged; it does not prove the claim."
        ]
      }
    end

    def validate_snapshot!(snapshot)
      raise InvalidEvidence, "GitHub condition snapshot must be an object" unless snapshot.is_a?(Hash)
      unless snapshot["schema_version"] == SNAPSHOT_SCHEMA_VERSION &&
             snapshot["kind"] == SNAPSHOT_KIND
        raise InvalidEvidence, "unsupported ML50 GitHub condition snapshot schema"
      end
      raise InvalidEvidence, "GitHub condition snapshot needs a repository" unless
        snapshot["repository"].is_a?(String) && !snapshot["repository"].strip.empty?
      begin
        Time.iso8601(snapshot["captured_at"].to_s)
      rescue ArgumentError
        raise InvalidEvidence, "GitHub condition snapshot captured_at must be ISO-8601"
      end
      issues = snapshot["issues"]
      raise InvalidEvidence, "GitHub condition snapshot issues must be an array" unless issues.is_a?(Array)
      raise InvalidEvidence, "empty or invalid GitHub issues" if issues.empty? || !issues.all?(Hash)
      numbers = issues.map { |record| record["number"] }
      duplicates = numbers.tally.select { |_value, count| count > 1 }.keys
      raise InvalidEvidence, "duplicate GitHub issue records: #{duplicates.join(', ')}" unless duplicates.empty?
      issues.each do |record|
        unless record.is_a?(Hash) && record["number"].is_a?(Integer) &&
               record["body_sha256"].to_s.match?(HASH_PATTERN) &&
               record["revision"].is_a?(String) && !record["revision"].empty? &&
               record["conditions"].is_a?(Array) && !record["conditions"].empty?
          raise InvalidEvidence, "invalid GitHub condition record #{record.inspect}"
        end
        ids = {}
        record["conditions"].each do |condition|
          unless condition.is_a?(Hash) && condition["id"].is_a?(String) &&
                 condition["id"].start_with?("#{record['number']}.") && !ids.key?(condition["id"]) &&
                 condition["normalized_sha256"].to_s.match?(HASH_PATTERN)
            raise InvalidEvidence, "invalid GitHub condition in issue ##{record['number']}"
          end
          ids[condition["id"]] = true
        end
      end
      true
    end

    def empty_sync_report
      {
        "schema_version" => SNAPSHOT_SCHEMA_VERSION,
        "kind" => "rails_formal_ml50_github_sync_report",
        "status" => "not_checked",
        "criteria" => [],
        "blockers" => []
      }
    end

    def render_markdown(report)
      rows = report["criteria"] || report.dig("evidence", "criteria") || []
      lines = [
        "# ML50 evidence gate",
        "",
        "- **Status**: `#{report['status'] || (report['ok'] ? 'verified' : 'failed')}`",
        "- **Head**: `#{report['head'] || report.dig('evidence', 'head')}`",
        "- **Criteria**: #{report['criterion_count'] || rows.length}",
        "- **Blockers**: #{Array(report['blockers']).length}",
        "",
        "| Criterion | Language | Direction | Status | Level | Conditional |",
        "|---|---|---|---|---|---|"
      ]
      rows.each do |row|
        lines << "| #{row['id']} | #{row['language']} | #{row['direction']} | " \
                 "`#{row['status']}` | `#{row['level']}` | #{row['conditional']} |"
      end
      blockers = Array(report["blockers"])
      lines.concat(["", "## Blockers", ""])
      lines.concat(blockers.empty? ? ["None recorded."] : blockers.map { |blocker| "- #{blocker}" })
      lines << ""
      lines.join("\n")
    end

    # --- internal helpers ---

    def resolve_head(ledger, root, head, git)
      return head.to_s.empty? ? ledger["head"].to_s : head.to_s unless git

      raise InvalidEvidence, "Git repository required" unless File.exist?(File.join(root, ".git"))

      out, _err, status = Open3.capture3("git", "rev-parse", "HEAD", chdir: root)
      raise InvalidEvidence, "cannot determine Git HEAD" unless status.success?
      actual = out.strip
      [head, ledger["head"]].compact.each do |claim|
        next if claim.to_s.empty? || claim == "HEAD"
        unless COMMIT_PATTERN.match?(claim.to_s) && actual.start_with?(claim.to_s)
          raise InvalidEvidence, "claimed head differs from Git HEAD"
        end
      end
      actual
    rescue SystemCallError => e
      raise InvalidEvidence, "cannot determine Git HEAD: #{e.message}"
    end

    def verify_blob!(root, path, commit, head)
      absolute = resolve_inside(root, path)
      unless File.file?(absolute) && !File.symlink?(absolute) &&
             path == absolute.delete_prefix("#{File.expand_path(root)}/")
        raise InvalidEvidence, "missing or noncanonical dependency #{path}"
      end
      current = digest_file(absolute)
      [commit, head].uniq.each do |revision|
        blob, _, status = Open3.capture3("git", "cat-file", "blob", "#{revision}:#{path}", chdir: root, binmode: true)
        unless status.success? && digest_bytes(path, blob) == current
          raise InvalidEvidence, "dependency #{path} differs from Git blob at #{revision}"
        end
      end
    end

    # The runner signs the complete projection, including negative results,
    # dependencies, artifact hashes and the exact GitHub snapshot being reviewed.
    def release_payload(ledger, contracts, snapshot, head, runner_id)
      {
        "kind" => "ml50_release_v1", "head" => head, "runner_id" => runner_id,
        "ledger_sha256" => StableDigest.sha256(ledger.reject { |key, _| key == "attestation" }),
        "contracts_sha256" => StableDigest.sha256(contracts),
        "snapshot_sha256" => StableDigest.sha256(snapshot)
      }
    end

    def verify_release!(root, ledger, contracts, snapshot, head)
      raise InvalidEvidence, "missing snapshot for release" unless snapshot
      policy = "rails_formal/assurance/trusted_runners.json"
      verify_blob!(root, policy, head, head)
      path = ledger.fetch("contracts_path")
      verify_blob!(root, path, head, head)
      unless contracts_file(resolve_inside(root, path)) == contracts
        raise InvalidEvidence, "release contracts differ from the checked-in policy"
      end
      attestation = ledger["attestation"]
      unless attestation.is_a?(Hash) && attestation["signature"].is_a?(String)
        raise InvalidEvidence, "missing detached ML50 release signature"
      end
      runner_id = attestation.fetch("runner_id")
      runner = Assurance.load_trust(root).fetch("runners").find { |r| r["id"] == runner_id }
      raise InvalidEvidence, "unknown ML50 release runner" unless runner
      kinds = ledger.fetch("criteria").flat_map { |row| row.fetch("evidence").map { |e| e.fetch("kind") } }
      required = kinds & (EXECUTION_KINDS + ["proof"])
      unless !required.empty? && (required - runner.fetch("allowed_evidence_kinds")).empty?
        raise InvalidEvidence, "runner cannot attest the required evidence kinds"
      end
      expected = release_payload(ledger, contracts, snapshot, head, runner_id)
      raise InvalidEvidence, "stale ML50 release payload" unless attestation["payload"] == expected
      Assurance.verify_attestation_signature!(runner, attestation, { "number" => 92 }, "ML50")
    rescue KeyError, JSON::ParserError, Assurance::InvalidAssurance => e
      raise InvalidEvidence, "invalid ML50 release attestation: #{e.message}"
    end

    def verify_commit!(id, commit, context)
      return true unless context.git && File.exist?(File.join(context.root, ".git"))

      _out, _err, status = Open3.capture3("git", "cat-file", "-e", "#{commit}^{commit}", chdir: context.root)
      raise InvalidEvidence, "criterion #{id}: commit #{commit} is not in the repository" unless status.success?

      head = context.head.to_s
      head = "HEAD" if head.empty?
      _out, _err, ancestor = Open3.capture3("git", "merge-base", "--is-ancestor", commit, head,
                                            chdir: context.root)
      raise InvalidEvidence, "criterion #{id}: commit #{commit} is stale or foreign to #{head}" unless
        ancestor.success?
      true
    end

    def resolve_inside(root, path)
      absolute = File.expand_path(path.to_s, root)
      unless absolute.start_with?("#{File.expand_path(root)}/")
        raise InvalidEvidence, "evidence path escapes the repository: #{path}"
      end

      if File.exist?(absolute) && !File.realpath(absolute).start_with?("#{File.realpath(root)}/")
        raise InvalidEvidence, "evidence symlink escapes the repository: #{path}"
      end
      absolute
    end
  end
end
