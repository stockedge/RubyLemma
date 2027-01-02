# frozen_string_literal: true

require "base64"
require "digest"
require "json"
require "open3"
require "openssl"
require "shellwords"
require "time"
require_relative "proof_carrying"

module RailsFormal
  # Validates the checked-in issue catalog and its resolution map. The key rule
  # is monotone evidence: an issue is `resolved` only when every acceptance
  # criterion has a completed status, an independently authored contract, and
  # evidence that actually binds to that contract. Execution evidence must be
  # attested by a trusted runner, theorem evidence must match an independently
  # contracted proposition and the kernel axiom closure, and the GitHub issue
  # state snapshot must agree with the ledger.
  #
  # A review cannot turn a skipped, failed, synthetic, external, unrelated,
  # hand-written, or stale result green by editing a summary line.
  module Assurance
    SCHEMA_VERSION = 3
    CONTRACT_SCHEMA_VERSION = 2
    TRUST_SCHEMA_VERSION = 1
    ATTESTATION_SCHEMA_VERSION = 1
    STATE_SNAPSHOT_SCHEMA_VERSION = 1
    COMPLETED_STATUSES = %w[proved model_checked tested translation_validated documented_boundary].freeze
    OPEN_STATUSES = %w[external not_run].freeze
    ALL_STATUSES = (COMPLETED_STATUSES + OPEN_STATUSES).freeze
    ISSUE_STATUSES = %w[resolved partially_resolved external open].freeze
    EVIDENCE_KINDS = %w[proof test command model_check replay artifact run document external].freeze
    EXECUTION_KINDS = %w[test command model_check replay].freeze
    STATUS_REQUIRED_KINDS = {
      "proved" => %w[proof],
      "model_checked" => %w[model_check run],
      "tested" => %w[test command replay run],
      "translation_validated" => %w[test command replay artifact run],
      "documented_boundary" => %w[document]
    }.freeze
    AUDIT_VERDICTS = %w[verified evidence_fix partial not_supported].freeze
    RESOLVED_AUDIT_VERDICTS = %w[verified].freeze
    UNSUCCESSFUL_RESULT = /\b(failed|failure|skipped|unknown|synthetic|not_run|timeout|external|unverified)\b/i
    NONZERO_SKIP = /\b[1-9]\d*\s+skips?\b/i
    CRITERION_ID = /\A(\d+)\.C(\d+)\z/
    COMMIT_PATTERN = /\A[0-9a-f]{7,40}\z/
    HASH_PATTERN = /\A[0-9a-f]{64}\z/
    CONTRACT_KINDS = %w[proof test command model_check replay run document artifact].freeze
    REVIEW_TITLE = /\[review\]/i
    UNSUCCESSFUL_JOB_CONCLUSIONS = %w[cancelled timed_out action_required stale unknown failure].freeze

    class InvalidAssurance < ArgumentError; end

    Context = Struct.new(
      :root, :contracts, :trust, :attestations, :issue_states, :git,
      :blob_cache, :file_cache, :tracked_cache, :commit_cache, :blob_reader,
      keyword_init: true
    )

    module_function

    def catalog(path)
      JSON.parse(File.read(path, encoding: "utf-8"))
    end

    def resolution(path)
      JSON.parse(File.read(path, encoding: "utf-8"))
    end

    def criterion_id(issue_number, index)
      "#{issue_number}.C#{index + 1}"
    end

    # Public API: validate and raise on the first structural error, preserving
    # the fail-closed contract used by callers. `check` is the non-raising form
    # used by the CLI to print per-condition blockers.
    def validate!(catalog:, resolution:, root: Dir.pwd, audit: nil, contracts: nil,
                  issue_states: nil, trusted_runners: nil, attestations: nil, git: true)
      report = check(
        catalog: catalog, resolution: resolution, root: root, audit: audit,
        contracts: contracts, issue_states: issue_states,
        trusted_runners: trusted_runners, attestations: attestations, git: git
      )
      blockers = report.fetch("blockers")
      raise InvalidAssurance, blockers.join("\n") unless blockers.empty?

      report
    end

    def check(catalog:, resolution:, root: Dir.pwd, audit: nil, contracts: nil,
              issue_states: nil, trusted_runners: nil, attestations: nil, git: true)
      raise InvalidAssurance, "catalog must be an object" unless catalog.is_a?(Hash)
      raise InvalidAssurance, "resolution must be an object" unless resolution.is_a?(Hash)
      issues = catalog.fetch("issues")
      entries = resolution.fetch("issues")
      raise InvalidAssurance, "catalog issues must be nonempty" unless issues.is_a?(Array) && !issues.empty?
      raise InvalidAssurance, "resolution issues must be an object" unless entries.is_a?(Hash)

      contracts ||= load_contracts(root)
      issue_states ||= load_issue_states(root)
      trust = load_trust(root, trusted_runners)
      attestation_set = load_attestations(root, attestations)

      validate_contracts!(contracts, issues)

      ids = issues.map { |issue| issue.fetch("number") }
      missing = ids - entries.keys.map(&:to_i)
      extra = entries.keys.map(&:to_i) - ids
      raise InvalidAssurance, "resolution is missing issues: #{missing.join(', ')}" unless missing.empty?
      raise InvalidAssurance, "resolution contains unknown issues: #{extra.join(', ')}" unless extra.empty?

      context = Context.new(
        root: root, contracts: contracts, trust: trust, attestations: attestation_set,
        issue_states: issue_states, git: git,
        blob_cache: {}, file_cache: {}, tracked_cache: {}, commit_cache: {}
      )
      blockers = issue_state_blockers(issues, entries, issue_states)
      with_blob_reader(context) do
        issues.each do |issue|
          entry = entries.fetch(issue.fetch("number").to_s)
          begin
            validate_entry!(issue, entry, context) { |message| blockers << message }
          rescue InvalidAssurance => error
            blockers << error.message
          end
        end
      end
      if audit
        begin
          validate_audit!(entries, audit)
        rescue InvalidAssurance => error
          blockers << error.message
        end
      end

      report = {
        "schema_version" => SCHEMA_VERSION,
        "generated_at" => Time.now.utc.iso8601,
        "ok" => blockers.empty?,
        "blockers" => blockers,
        "issue_count" => issues.length,
        "criterion_count" => issues.sum { |issue| issue.fetch("acceptance_criteria").length },
        "status_counts" => issues.group_by { |issue| entries.fetch(issue.fetch("number").to_s).fetch("status") }
                                 .transform_values(&:length),
        "criteria_counts" => issues.flat_map { |issue| entries.fetch(issue.fetch("number").to_s).fetch("criteria") }
                                     .group_by(&:itself).transform_values(&:length),
        "github_state_snapshot" => {
          "captured_at" => issue_states["captured_at"],
          "provider" => issue_states["provider"],
          "untracked_closed_review_issues" => untracked_closed_review_issues(issues, issue_states),
          "pending_closure_issues" => pending_closure_issues(issues, issue_states)
        },
        "issues" => issues.map do |issue|
          issue_report(issue, entries.fetch(issue.fetch("number").to_s), contracts, issue_states)
        end
      }
      report
    end

    def digest_file(path)
      RailsFormal::ProofCarrying.digest_file(path)
    end

    def load_contracts(root)
      path = File.join(root, "rails_formal/assurance/criterion_contracts.json")
      raise InvalidAssurance, "criterion contracts are missing: #{path}" unless File.file?(path)

      catalog(path)
    end

    def load_issue_states(root)
      path = File.join(root, "rails_formal/assurance/github_issue_state.json")
      raise InvalidAssurance, "GitHub issue-state snapshot is missing: #{path}" unless File.file?(path)

      catalog(path)
    end

    def load_trust(root, injected = nil)
      return injected if injected

      path = File.join(root, "rails_formal/assurance/trusted_runners.json")
      raise InvalidAssurance, "trusted runner policy is missing: #{path}" unless File.file?(path)

      catalog(path)
    end

    def load_attestations(root, injected = nil)
      return Array(injected).freeze if injected

      directory = File.join(root, "rails_formal/assurance/attestations")
      raise InvalidAssurance, "run attestation directory is missing: #{directory}" unless Dir.exist?(directory)

      Dir[File.join(directory, "*.json")].sort.map { |path| catalog(path) }.freeze
    end

    def validate_contracts!(contracts, issues)
      raise InvalidAssurance, "criterion contracts must be an object" unless contracts.is_a?(Hash)
      unless contracts["schema_version"] == CONTRACT_SCHEMA_VERSION
        raise InvalidAssurance, "unsupported criterion contract schema #{contracts['schema_version'].inspect}"
      end
      raise InvalidAssurance, "criterion contracts must declare kind" unless
        contracts["kind"] == "rails_formal_criterion_contracts"

      definitions = contracts.fetch("criteria")
      raise InvalidAssurance, "criterion contracts must be an object" unless definitions.is_a?(Hash)
      known = issues.flat_map do |issue|
        issue.fetch("acceptance_criteria").each_index.map { |index| criterion_id(issue.fetch("number"), index) }
      end
      unknown = definitions.keys - known
      missing = known - definitions.keys
      raise InvalidAssurance, "criterion contracts reference unknown criteria: #{unknown.join(', ')}" unless unknown.empty?
      raise InvalidAssurance, "criteria without an independent contract: #{missing.join(', ')}" unless missing.empty?

      definitions.each do |id, contract|
        validate_contract!(id, contract)
      end
      validate_contract_approvals!(contracts, definitions, known)
      true
    end

    def validate_contract!(id, contract)
      raise InvalidAssurance, "criterion contract #{id} must be an object" unless contract.is_a?(Hash)
      %w[property subject scope observed_property expected_proposition].each do |field|
        value = contract[field]
        raise InvalidAssurance, "criterion contract #{id}: #{field} must be a nonempty string" unless
          value.is_a?(String) && !value.strip.empty?
      end
      required = contract.fetch("required_evidence")
      unless required.is_a?(Array) && !required.empty? && (required - EVIDENCE_KINDS).empty?
        raise InvalidAssurance, "criterion contract #{id}: invalid required_evidence #{required.inspect}"
      end
      unless [true, false].include?(contract.fetch("boundary_ok"))
        raise InvalidAssurance, "criterion contract #{id}: boundary_ok must be true or false"
      end
      method = contract.fetch("check_method")
      raise InvalidAssurance, "criterion contract #{id}: check_method must be an object" unless method.is_a?(Hash)
      kind = method.fetch("kind")
      unless CONTRACT_KINDS.include?(kind)
        raise InvalidAssurance, "criterion contract #{id}: invalid check_method kind #{kind.inspect}"
      end
      awaiting = contract["awaiting_evidence"] == true
      case kind
      when "proof"
        proofs = contract["expected_proof"]
        unless proofs.is_a?(Array) && (!proofs.empty? || awaiting)
          raise InvalidAssurance, "criterion contract #{id}: proof contract needs expected_proof"
        end
        proofs.each do |proof|
          unless proof.is_a?(Hash) && proof["name"].to_s.include?(".") &&
                 proof["type_sha256"].to_s.match?(HASH_PATTERN) &&
                 proof["axioms"].is_a?(Array) && proof["source"].is_a?(String) && !proof["source"].empty?
            raise InvalidAssurance, "criterion contract #{id}: invalid expected_proof entry #{proof.inspect}"
          end
        end
      when "document"
        document = contract["expected_document"]
        unless awaiting || (document.is_a?(Hash) && document["path"].is_a?(String) && !document["path"].empty? &&
               document["sha256"].to_s.match?(HASH_PATTERN))
          raise InvalidAssurance, "criterion contract #{id}: document contract needs path and sha256"
        end
      when "run"
        runs = Array(contract["expected_runs"] || [contract["expected_run"]]).compact
        unless awaiting || (!runs.empty? && runs.all? do |run|
          run.is_a?(Hash) && run["provider"].is_a?(String) && run["run_id"].is_a?(String) &&
            run["required_jobs"].is_a?(Array) && !run["required_jobs"].empty?
        end)
          raise InvalidAssurance, "criterion contract #{id}: run contract needs provider, run_id, required_jobs"
        end
      when "artifact"
        artifacts = Array(contract["expected_artifacts"])
        unless awaiting || (!artifacts.empty? && artifacts.all? do |artifact|
          artifact.is_a?(Hash) && artifact["path"].is_a?(String) &&
            artifact["sha256"].to_s.match?(HASH_PATTERN)
        end)
          raise InvalidAssurance, "criterion contract #{id}: artifact contract needs path and sha256"
        end
      else
        executions = contract["expected_executions"]
        unless executions.is_a?(Array) && ((!executions.empty? && executions.all? do |row|
          row.is_a?(Hash) && row["input"].is_a?(String) && row["command"].is_a?(String)
        end) || (awaiting && executions.empty?))
          raise InvalidAssurance, "criterion contract #{id}: #{kind} contract needs expected_executions"
        end
      end
    end

    def validate_contract_approvals!(contracts, definitions, known)
      changes = contracts["changes"]
      raise InvalidAssurance, "criterion contracts need a change history" unless changes.is_a?(Array) && !changes.empty?

      approved = {}
      changes.each_with_index do |change, index|
        raise InvalidAssurance, "contract change #{index} must be an object" unless change.is_a?(Hash)
        %w[id reason diff approved_by approval].each do |field|
          value = change[field]
          raise InvalidAssurance, "contract change #{index}: #{field} is required" unless
            value.is_a?(String) && !value.strip.empty?
        end
        after = change["after"]
        raise InvalidAssurance, "contract change #{change['id']}: after must be a nonempty object" unless
          after.is_a?(Hash) && !after.empty?
        before = change["before"] || {}
        raise InvalidAssurance, "contract change #{change['id']}: before must be an object" unless before.is_a?(Hash)

        (before.keys | after.keys).each do |id|
          unless known.include?(id)
            raise InvalidAssurance, "contract change #{change['id']} references unknown criterion #{id}"
          end
        end
        before.each do |id, digest|
          unless digest.to_s.match?(HASH_PATTERN)
            raise InvalidAssurance, "contract change #{change['id']}: invalid before digest for #{id}"
          end
          unless approved[id] == digest
            raise InvalidAssurance,
                  "contract change #{change['id']}: before digest for #{id} does not match the previous approval"
          end
        end
        after.each do |id, digest|
          unless digest.to_s.match?(HASH_PATTERN)
            raise InvalidAssurance, "contract change #{change['id']}: invalid after digest for #{id}"
          end
          approved[id] = digest
        end
      end

      definitions.each do |id, contract|
        expected = approved[id]
        raise InvalidAssurance, "criterion contract #{id}: no reason/diff/approval record" unless expected
        actual = canonical_contract_sha256(contract)
        unless actual == expected
          raise InvalidAssurance,
                "criterion contract #{id}: changed without a recorded reason, diff, and approval (#{actual[0, 12]} != #{expected[0, 12]})"
        end
      end
      true
    end

    def canonical_contract_sha256(contract)
      Digest::SHA256.hexdigest(JSON.generate(deep_sort(contract)))
    end

    def deep_sort(value)
      case value
      when Hash
        value.keys.sort.to_h { |key| [key, deep_sort(value[key])] }
      when Array
        value.map { |item| deep_sort(item) }
      else
        value
      end
    end

    def validate_issue_state_tracking!(issues, entries, snapshot)
      blockers = issue_state_blockers(issues, entries, snapshot)
      raise InvalidAssurance, blockers.join("\n") unless blockers.empty?

      true
    end

    # Malformed snapshots remain fatal. State conflicts belong in the report
    # so a reopened issue cannot hide independent evidence failures.
    def issue_state_blockers(issues, entries, snapshot)
      raise InvalidAssurance, "GitHub issue-state snapshot must be an object" unless snapshot.is_a?(Hash)
      unless snapshot["schema_version"] == STATE_SNAPSHOT_SCHEMA_VERSION &&
             snapshot["kind"] == "rails_formal_github_issue_state_snapshot"
        raise InvalidAssurance, "unsupported GitHub issue-state snapshot schema"
      end
      states = snapshot.fetch("issues")
      raise InvalidAssurance, "GitHub issue-state issues must be an array" unless states.is_a?(Array)

      by_number = {}
      states.each do |state|
        number = state["number"]
        unless number.is_a?(Integer) && %w[OPEN CLOSED].include?(state["state"])
          raise InvalidAssurance, "invalid GitHub issue-state record: #{state.inspect}"
        end
        raise InvalidAssurance, "duplicate GitHub issue-state record for ##{number}" if by_number.key?(number)

        by_number[number] = state
      end

      catalog_numbers = issues.map { |issue| issue.fetch("number") }
      missing = catalog_numbers - by_number.keys
      raise InvalidAssurance, "GitHub issue-state snapshot is missing tracked issues: #{missing.join(', ')}" unless
        missing.empty?

      blockers = []
      issues.each do |issue|
        number = issue.fetch("number")
        status = entries.fetch(number.to_s).fetch("status")
        github = by_number.fetch(number).fetch("state")
        if github == "CLOSED" && status != "resolved"
          blockers << "issue ##{number} is CLOSED on GitHub but the ledger says #{status.inspect}; closed issues must be resolved or explicitly reconciled"
        end
        if github == "OPEN" && status == "resolved"
          pending = by_number.fetch(number)["closure_pending"]
          unless valid_pending_closure?(pending)
            blockers << "issue ##{number} is OPEN on GitHub but the ledger says resolved; record a reviewed closure_pending exception or close the issue"
          end
        end
      end

      by_number.each_value do |state|
        next unless state["title"].to_s.match?(REVIEW_TITLE)
        next unless state["state"] == "OPEN"
        next if catalog_numbers.include?(state["number"])

        blockers << "open review issue ##{state['number']} is outside the ledger; add it to the catalog and audit findings"
      end
      blockers
    end

    def valid_pending_closure?(record)
      return false unless record.is_a?(Hash)

      %w[reason approved_by approval].all? do |field|
        record[field].is_a?(String) && !record[field].strip.empty?
      end
    end

    def pending_closure_issues(issues, snapshot)
      catalog_numbers = issues.map { |issue| issue.fetch("number") }
      snapshot.fetch("issues").select do |state|
        state["state"] == "OPEN" && valid_pending_closure?(state["closure_pending"]) &&
          catalog_numbers.include?(state["number"])
      end.map { |state| state["number"] }.sort
    end

    def untracked_closed_review_issues(issues, snapshot)
      catalog_numbers = issues.map { |issue| issue.fetch("number") }
      snapshot.fetch("issues").select do |state|
        state["state"] == "CLOSED" && state["title"].to_s.match?(REVIEW_TITLE) &&
          !catalog_numbers.include?(state["number"])
      end.map { |state| state["number"] }.sort
    end

    def validate_entry!(issue, entry, context)
      raise InvalidAssurance, "issue #{issue.fetch('number')}: entry must be an object" unless entry.is_a?(Hash)
      status = entry.fetch("status")
      raise InvalidAssurance, "issue #{issue.fetch('number')}: unknown status #{status.inspect}" unless ISSUE_STATUSES.include?(status)

      criteria = entry.fetch("criteria")
      expected = issue.fetch("acceptance_criteria").length
      unless criteria.is_a?(Array) && criteria.length == expected
        raise InvalidAssurance, "issue #{issue.fetch('number')}: expected #{expected} criterion statuses, got #{criteria.inspect}"
      end
      invalid = criteria.reject { |value| ALL_STATUSES.include?(value) }
      raise InvalidAssurance, "issue #{issue.fetch('number')}: invalid criterion statuses #{invalid.inspect}" unless invalid.empty?

      evidence = entry.fetch("evidence")
      raise InvalidAssurance, "issue #{issue.fetch('number')}: evidence must be a nonempty array" unless
        evidence.is_a?(Array) && !evidence.empty?

      # Keep structural errors fatal for this entry. A changed file, however,
      # must not hide contract, attestation or status failures on the same issue.
      errors = []
      malformed = false
      evidence.each_with_index do |item, index|
        validate_evidence!(issue, item, index, context.root) { |message| errors << message }
      rescue InvalidAssurance => error
        errors << error.message
        malformed = true
      end
      begin
        validate_criterion_evidence!(issue, entry, evidence, context) { |message| errors << message } unless malformed
      rescue InvalidAssurance => error
        errors << error.message
      end

      derived = derive_status(criteria)
      unless derived == status
        errors << "issue #{issue.fetch('number')}: status #{status.inspect} does not match criterion statuses (#{derived})"
      end
      if status == "resolved" && !criteria.all? { |value| COMPLETED_STATUSES.include?(value) }
        errors << "issue #{issue.fetch('number')}: resolved requires every criterion completed"
      end
      raise InvalidAssurance, errors.join("\n") unless block_given? || errors.empty?
      errors.uniq.each { |message| yield message }
      true
    end

    # Every completed criterion needs an explicit stable ID, an independently
    # approved contract, and evidence entries that match that contract. The
    # mapping is intentionally explicit: a single document or unrelated test
    # cannot silently stand in for every acceptance criterion.
    def validate_criterion_evidence!(issue, entry, evidence, context)
      criteria = entry.fetch("criteria")
      completed = criteria.each_index.select { |index| COMPLETED_STATUSES.include?(criteria[index]) }
      mapping = entry["criterion_evidence"]
      if !completed.empty? && mapping.nil?
        raise InvalidAssurance, "issue #{issue.fetch('number')}: completed criteria require criterion_evidence"
      end
      return true if mapping.nil?

      unless mapping.is_a?(Array) && mapping.length == criteria.length
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion_evidence must have #{criteria.length} entries"
      end

      completed.each do |index|
        id = criterion_id(issue.fetch("number"), index)
        contract = context.contracts.fetch("criteria")[id]
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id} has no checked-in contract" unless contract
        indices = mapping.fetch(index)
        unless indices.is_a?(Array) && !indices.empty? &&
               indices.all? { |value| value.is_a?(Integer) && value.between?(0, evidence.length - 1) }
          raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id} has no valid evidence binding"
        end

        status = criteria.fetch(index)
        items = indices.map { |value| evidence.fetch(value) }
        required = contract.fetch("required_evidence")
        kinds = items.map { |item| item.fetch("kind") }.uniq
        absent = required - kinds
        unless absent.empty?
          raise InvalidAssurance,
                "issue #{issue.fetch('number')}: criterion #{id} (#{status}) lacks required #{absent.join('/')} evidence"
        end
        status_kinds = STATUS_REQUIRED_KINDS.fetch(status)
        unless items.any? { |item| status_kinds.include?(item.fetch("kind")) }
          raise InvalidAssurance,
                "issue #{issue.fetch('number')}: criterion #{id} (#{status}) is not supported by #{status_kinds.join('/')} evidence"
        end

        if status == "documented_boundary"
          unless contract.fetch("boundary_ok")
            raise InvalidAssurance,
                  "issue #{issue.fetch('number')}: criterion #{id} is not a boundary-specific criterion"
          end
          unless items.any? { |item| item.fetch("kind") == "document" }
            raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: documented_boundary requires a document"
          end
        end
        if status == "proved" && !items.any? { |item| item.fetch("kind") == "proof" && item["theorem"].is_a?(Hash) }
          raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: proved requires a theorem binding"
        end

        items.each do |item|
          verify_item_binding!(issue, id, item, contract, context)
        end
        unless items.any? { |item| contract_primary_match?(item, contract, context) }
          raise InvalidAssurance,
                "issue #{issue.fetch('number')}: criterion #{id}: no evidence matches the independent contract #{contract.dig('check_method', 'kind')}"
        end
      rescue InvalidAssurance => error
        raise unless block_given?

        yield error.message
      end
      true
    end

    def contract_primary_match?(item, contract, context)
      kind = contract.dig("check_method", "kind")
      case kind
      when "proof"
        item["kind"] == "proof" && expected_proof_for(contract, item.dig("theorem", "name"))
      when "document"
        document = contract["expected_document"]
        document && item["kind"] == "document" && item["path"] == document["path"] &&
          item["sha256"] == document["sha256"]
      when "run"
        item["kind"] == "run" && expected_run_for(contract, item["run"])
      when "artifact"
        artifact = contract["expected_artifact"]
        artifact && item["kind"] == "artifact" && item["path"] == artifact["path"] &&
          item["sha256"] == artifact["sha256"]
      else
        item["kind"] == kind && expected_execution_for(contract, item["execution"])
      end
    end

    def expected_proof_for(contract, name)
      Array(contract["expected_proof"]).find { |proof| proof["name"] == name }
    end

    def expected_execution_for(contract, execution)
      return nil unless execution.is_a?(Hash)

      Array(contract["expected_executions"]).find do |expected|
        expected["input"] == execution["input"] &&
          execution_command_matches?(expected["command"], execution["command"])
      end
    end

    def expected_run_for(contract, run)
      return nil unless run.is_a?(Hash)
      return nil if run["commit"].to_s.empty?

      runs = Array(contract["expected_runs"] || [contract["expected_run"]]).compact
      runs.find { |expected| expected["provider"] == run["provider"] && expected["run_id"] == run["run_id"] }
    end

    def expected_artifact_for(contract, item)
      Array(contract["expected_artifacts"]).find do |artifact|
        artifact["path"] == item["path"] && artifact["sha256"] == item["sha256"]
      end
    end

    def verify_item_binding!(issue, id, item, contract, context)
      unless Array(item["supported_criteria"]).include?(id)
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id} cites evidence #{item['id'].inspect} that does not declare it"
      end
      unless item["sha256"].to_s.match?(HASH_PATTERN)
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: evidence needs a SHA-256 digest"
      end
      unless item["commit"].to_s.match?(COMMIT_PATTERN)
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: evidence needs a commit"
      end
      if item["source"] == "external" || item["kind"] == "external"
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: external evidence cannot complete a criterion"
      end
      result = item["result"].to_s
      if %w[test command model_check replay proof run].include?(item.fetch("kind"))
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: evidence needs a result" if result.empty?
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: non-success result #{result.inspect}" if
          result.match?(UNSUCCESSFUL_RESULT) || result.match?(NONZERO_SKIP)
      end

      case item.fetch("kind")
      when *EXECUTION_KINDS
        validate_execution!(issue, id, item, contract, context)
      when "proof"
        validate_theorem!(issue, id, item, contract, context)
      when "run"
        validate_run!(issue, id, item, contract, context)
      when "document"
        validate_document!(issue, id, item, contract, context)
      when "artifact"
        validate_artifact!(issue, id, item, contract, context)
      end
    end

    def validate_execution!(issue, id, item, contract, context)
      execution = item["execution"]
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: #{item['kind']} needs an execution artifact" unless
        execution.is_a?(Hash)

      %w[path sha256 command result exit_code commit input input_sha256].each do |field|
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: execution needs #{field}" unless
          execution.key?(field)
      end
      expected = expected_execution_for(contract, execution)
      raise InvalidAssurance,
            "issue #{issue.fetch('number')}: criterion #{id}: execution input/command does not match the independent contract" unless
        expected
      if expected["artifact_path"] && expected["artifact_path"] != execution["path"]
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: execution artifact path does not match the contract"
      end
      if expected["artifact_sha256"] && expected["artifact_sha256"] != execution["sha256"]
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: execution artifact digest does not match the contract"
      end
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: execution result must be passed" unless
        execution["result"] == "passed" && execution["exit_code"].eql?(0)
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: execution command does not match the claim" unless
        execution_command_matches?(execution["command"], item["command"])
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: execution commit does not match the claim" unless
        execution["commit"] == item["commit"]
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: execution input hash does not match the evidence" unless
        execution["input_sha256"] == item["sha256"]

      absolute = resolve_inside(context.root, execution["path"])
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: execution artifact is missing: #{execution['path']}" unless
        File.file?(absolute)
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: execution artifact digest is stale" unless
        digest_file(absolute) == execution["sha256"]

      record = JSON.parse(File.read(absolute, encoding: "utf-8"))
      unless record["kind"] == "rails_formal_run_evidence" && record["schema_version"] == 1
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: not a run evidence artifact"
      end
      %w[result exit_code command commit input input_sha256].each do |field|
        next if field == "command" && execution_command_matches?(record[field], execution[field])

        unless record[field] == execution[field]
          raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: run artifact #{field} does not match"
        end
      end
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: run artifact dependencies do not match" unless
        record["dependencies"] == execution["dependencies"]
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: run artifact did not pass" unless
        record["result"] == "passed" && record["exit_code"].eql?(0)

      payload = verify_attestation!(
        issue, id, item, record, context, item["kind"],
        artifact: { "path" => execution["path"], "sha256" => execution["sha256"] }
      )
      verify_execution_payload!(issue, id, record, payload)
      verify_commit_and_inputs!(issue, id, record, context)
      verify_structured_result!(issue, id, record)
      true
    end

    def verify_execution_payload!(issue, id, record, payload)
      %w[command commit exit_code input input_sha256 dependencies].each do |field|
        next if field == "command" && execution_command_matches?(payload[field], record[field])

        unless payload[field] == record[field]
          raise InvalidAssurance,
                "issue #{issue.fetch('number')}: criterion #{id}: attestation #{field} does not match the run artifact"
        end
      end
      unless payload["dirty_worktree"] == record["dirty_worktree"]
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: attestation worktree state does not match the run artifact"
      end
      unless payload["environment_artifacts"] == record["environment_artifacts"]
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: attestation environment artifacts do not match the run artifact"
      end
      expected_result = structured_result(record)
      unless payload["structured_result"] == expected_result
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: attestation structured result does not match the captured output"
      end
      true
    end

    def verify_commit_and_inputs!(issue, id, record, context)
      commit = record["commit"].to_s
      verify_commit!(issue, id, commit, context)

      dependencies = record["dependencies"]
      unless dependencies.is_a?(Hash) && !dependencies.empty? &&
             dependencies.values.all? { |digest| digest.to_s.match?(HASH_PATTERN) }
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: execution needs dependency hashes"
      end
      dependencies.each do |path, digest|
        verify_dependency!(issue, id, commit, path, digest, context)
      end
      verify_environment_artifacts!(issue, id, record, context)
      verify_dependency!(issue, id, commit, record["input"], record["input_sha256"], context)

      missing_requires = ruby_require_closure(record["input"], context.root) - dependencies.keys
      unless missing_requires.empty?
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: undeclared Ruby dependencies: #{missing_requires.join(', ')}"
      end
      true
    end

    def verify_commit!(issue, id, commit, context)
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: invalid commit #{commit.inspect}" unless
        commit.match?(COMMIT_PATTERN)
      return true unless context.git && File.exist?(File.join(context.root, ".git"))
      return true if context.commit_cache[commit]

      _out, _err, status = Open3.capture3("git", "cat-file", "-e", "#{commit}^{commit}", chdir: context.root)
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: commit #{commit} is not in the repository" unless
        status.success?

      _out, _err, ancestor = Open3.capture3("git", "merge-base", "--is-ancestor", commit, "HEAD", chdir: context.root)
      raise InvalidAssurance,
            "issue #{issue.fetch('number')}: criterion #{id}: commit #{commit} is stale or foreign to the current history" unless
        ancestor.success?
      context.commit_cache[commit] = true
      true
    end

    def verify_dependency!(issue, id, commit, path, digest, context)
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: dependency path is missing" if
        path.to_s.strip.empty?
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: dependency #{path} has no SHA-256" unless
        digest.to_s.match?(HASH_PATTERN)

      absolute = resolve_inside(context.root, path)
      generated = generated_artifact_digest(context.trust, path)
      unless File.file?(absolute)
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: dependency is missing: #{path}"
      end
      current = context.file_cache[absolute] ||= digest_file(absolute)
      unless current == digest
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: dependency digest is stale: #{path}"
      end

      if generated
        unless generated == digest
          raise InvalidAssurance,
                "issue #{issue.fetch('number')}: criterion #{id}: generated dependency does not match the trusted pin: #{path}"
        end
        return true
      end

      committed = committed_digest(context.root, commit, path, context)
      if committed.nil? && !tracked_or_committed?(context.root, commit, path, context)
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: untracked dependency is not in the trusted generated-artifact pin: #{path}"
      end

      if committed.nil?
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: dependency #{path} does not exist at commit #{commit}"
      end
      unless committed == digest
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: dirty-tree input #{path} does not match its blob at commit #{commit}"
      end
      true
    end

    # Platform-specific build outputs (for example a local `rubycore.exe`) are
    # environment artifacts, not repository dependencies. The record binds the
    # digest and the checked-in source snapshot; a clean checkout that cannot
    # contain the platform binary still verifies the source and the attested
    # matrix result. A present binary with a different digest is rejected.
    def verify_environment_artifacts!(issue, id, record, context)
      artifacts = record["environment_artifacts"]
      return true if artifacts.nil?
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: environment_artifacts must be an object" unless
        artifacts.is_a?(Hash)

      artifacts.each do |path, binding|
        unless binding.is_a?(Hash) && binding["sha256"].to_s.match?(HASH_PATTERN) &&
               binding["platform"].is_a?(String) && binding["source_snapshot"].is_a?(String) &&
               binding["source_snapshot_sha256"].to_s.match?(HASH_PATTERN)
          raise InvalidAssurance,
                "issue #{issue.fetch('number')}: criterion #{id}: invalid environment artifact binding for #{path}"
        end
        pinned = generated_artifact_digest(context.trust, path)
        if pinned && pinned != binding["sha256"]
          raise InvalidAssurance,
                "issue #{issue.fetch('number')}: criterion #{id}: environment artifact is not the trusted pin: #{path}"
        end
        snapshot = resolve_inside(context.root, binding["source_snapshot"])
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: environment source snapshot is missing: #{binding['source_snapshot']}" unless
          File.file?(snapshot)
        unless digest_file(snapshot) == binding["source_snapshot_sha256"]
          raise InvalidAssurance,
                "issue #{issue.fetch('number')}: criterion #{id}: environment source snapshot is stale: #{binding['source_snapshot']}"
        end

        absolute = resolve_inside(context.root, path)
        if File.file?(absolute) && digest_file(absolute) != binding["sha256"]
          raise InvalidAssurance,
                "issue #{issue.fetch('number')}: criterion #{id}: environment artifact digest is stale: #{path}"
        end
      end
      true
    end

    def generated_artifact_digest(trust, path)
      generated = trust["generated_artifacts"]
      return nil unless generated.is_a?(Hash)

      generated[path]
    end

    def tracked_or_committed?(root, commit, path, context)
      return true unless context.git && File.exist?(File.join(root, ".git"))

      cache_key = "#{commit}:#{path}"
      return context.tracked_cache[cache_key] if context.tracked_cache.key?(cache_key)

      _out, _err, tracked = Open3.capture3("git", "ls-files", "--error-unmatch", path, chdir: root)
      result = if tracked.success?
        true
      else
        _out, _err, committed = Open3.capture3("git", "cat-file", "-e", "#{commit}:#{path}", chdir: root)
        committed.success?
      end
      context.tracked_cache[cache_key] = result
    end

    # Scope the Git process and caches to one check. Only blob bytes from
    # the cited commit may satisfy a dependency, even if HEAD tracks it.
    def with_blob_reader(context)
      return yield unless context.git && File.exist?(File.join(context.root, ".git"))

      Open3.popen2("git", "cat-file", "--batch", chdir: context.root) do |input, output, process|
        input.binmode
        output.binmode
        context.blob_reader = lambda do |key|
          raise InvalidAssurance, "invalid Git object path" if key.match?(/[\r\n\0]/)

          input.write(key, "\n")
          input.flush
          header = output.gets
          next nil if header == "#{key} missing\n"

          match = /\A[0-9a-f]+ (\w+) (\d+)\n\z/.match(header.to_s)
          raise IOError, "unexpected Git response for #{key}" unless match

          size = Integer(match[2])
          bytes = output.read(size)
          unless bytes&.bytesize == size && output.read(1) == "\n"
            raise IOError, "incomplete Git object for #{key}"
          end
          raise InvalidAssurance, "expected Git blob for #{key}" unless match[1] == "blob"

          bytes
        end
        yield
        input.close
        raise InvalidAssurance, "Git blob reader failed" unless process.value.success?
      ensure
        context.blob_reader = nil
      end
    end

    def committed_digest(root, commit, path, context)
      return nil unless context.git && File.exist?(File.join(root, ".git"))

      cache_key = "#{commit}:#{path}"
      return context.blob_cache[cache_key] if context.blob_cache.key?(cache_key)

      bytes = context.blob_reader.call(cache_key)
      context.blob_cache[cache_key] = bytes && digest_content(bytes, path)
    end

    def digest_content(data, path)
      name = File.basename(path.to_s)
      if RailsFormal::ProofCarrying::TEXT_EXTENSIONS.include?(File.extname(name).downcase) ||
         %w[lean-toolchain Gemfile.lock VERSION].include?(name)
        data = data.gsub("\r\n", "\n")
      end
      Digest::SHA256.hexdigest(data)
    end

    def ruby_require_closure(input, root)
      absolute = resolve_inside(root, input.to_s) rescue nil
      return [] unless absolute && File.file?(absolute) && absolute.end_with?(".rb")

      root = File.expand_path(root)
      physical_root = File.realpath(root)
      closure = []
      queue = [absolute]
      seen = { absolute => true }
      until queue.empty?
        current = queue.shift
        raise InvalidAssurance, "Ruby dependency escapes repository" unless
          File.realpath(current).start_with?("#{physical_root}/")
        text = File.read(current, encoding: "utf-8")
        text.scan(/\brequire_relative(?:\s*\(\s*|\s+)["']([^"']+)["']/) do |(target)|
          candidate = File.expand_path(target.end_with?(".rb") ? target : "#{target}.rb", File.dirname(current))
          next unless candidate.start_with?("#{root}/") && File.file?(candidate)
          next if seen[candidate]

          seen[candidate] = true
          relative = candidate[(root.length + 1)..].tr("\\", "/")
          closure << relative
          queue << candidate
        end
      end
      closure
    end

    def verify_structured_result!(issue, id, record)
      result = structured_result(record)
      unless result["status"] == "passed"
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: structured result is #{result['status'].inspect}"
      end
      if result["skips"].to_i.positive?
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: required skip present (#{result['skips']} skips); skips cannot complete a criterion"
      end
      if result["failures"].to_i.positive? || result["errors"].to_i.positive?
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: structured result reports failures/errors"
      end
      true
    end

    def structured_result(record)
      if record["kind"] == "rails_formal_run_evidence"
        argv = record["argv"]
        unless argv.is_a?(Array) && argv.all? { |arg| arg.is_a?(String) && !arg.include?("\0") } &&
               !argv.empty? && !argv.first.empty? && Shellwords.join(argv) == record["command"]
          return { "status" => "failed", "source" => "invalid_execution_argv" }
        end
      end
      observed = observed_result(record)
      return observed unless record.key?("structured_result")

      declared = record["structured_result"]
      return observed if declared.is_a?(Hash) &&
                         observed.all? { |key, value| declared.key?(key) && value.eql?(declared[key]) }

      observed.merge("status" => "failed", "source" => "inconsistent_summary")
    end

    def observed_result(record)
      text = [record["stdout_tail"], record["stderr_tail"]].compact.join("\n")
      success = record["result"] == "passed" && record["exit_code"].eql?(0) &&
                record.fetch("inputs_unchanged", true) == true
      base_status = success ? "passed" : "failed"
      summaries = text.scan(/^(\d+)\s+runs,\s+(\d+)\s+assertions,\s+(\d+)\s+failures,\s+(\d+)\s+errors,\s+(\d+)\s+skips\s*$/)
      if record["input"] == "test/import_ruby_test.rb"
        stdout = record["stdout_tail"].to_s
        report = stdout.match(/^ALL RUBY -> LEAN IMPORT CHECKS PASSED \((\d+) assertions; the original Ruby and the generated Lean agreed on (\d+) vectors, seed=(\d+)\)\.\r?\n?\z/)
        unless report && summaries.empty? && text.scan(/ALL RUBY -> LEAN IMPORT CHECKS PASSED/).one? &&
               report[1].to_i >= 5221 && report[2] == "4974" && report[3] == "20261130" &&
               !text.match?(/\bYou have skipped tests\b|\b[1-9]\d*\s+(?:skipped|skips?|failures?|errors?)\b/i)
          return { "status" => "failed", "source" => "invalid_import_summary" }
        end
        return { "status" => base_status, "source" => "ruby_lean_differential", "runs" => 1,
                 "assertions" => report[1].to_i, "vectors" => report[2].to_i, "seed" => report[3].to_i,
                 "skips" => 0, "failures" => 0, "errors" => 0 }
      end
      if summaries.any?
        runs, assertions, failures, errors, skips = summaries.first.map(&:to_i)
        status = base_status
        status = "failed" unless summaries.one? && runs.positive? && assertions.positive? &&
                                 failures.zero? && errors.zero? && skips.zero? &&
                                 !text.match?(/\bYou have skipped tests\b|\b[1-9]\d*\s+(?:skipped|skips?|failures?|errors?)\b/i)
        return {
          "status" => status, "runs" => runs, "assertions" => assertions,
          "failures" => failures, "errors" => errors, "skips" => skips,
          "source" => "minitest_summary"
        }
      end
      if text.match?(/\bYou have skipped tests\b/) || text.match?(/\b\d+\s+skipped\b/) || text.match?(NONZERO_SKIP)
        return {
          "status" => "failed", "runs" => nil, "assertions" => nil,
          "failures" => 0, "errors" => 0,
          "skips" => text[/\b(\d+)\s+skips?\b/i, 1].to_i.nonzero? || 1,
          "source" => "skip_text"
        }
      end
      if record["input"].to_s.end_with?("_test.rb")
        return { "status" => "failed", "source" => "missing_test_summary" }
      end
      {
        "status" => base_status, "runs" => nil, "assertions" => nil,
        "failures" => 0, "errors" => 0, "skips" => 0, "source" => "exit_code"
      }
    end

    def validate_theorem!(issue, id, item, contract, context)
      theorem = item["theorem"]
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: proof needs a theorem object" unless
        theorem.is_a?(Hash)
      %w[name axioms source extraction].each do |field|
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: theorem needs #{field}" unless
          theorem.key?(field)
      end
      expected = expected_proof_for(contract, theorem["name"])
      unless expected
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: theorem #{theorem['name'].inspect} is not the independently contracted proposition"
      end
      unless theorem["proposition_sha256"] == expected["type_sha256"]
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: theorem type does not match the contracted proposition"
      end
      unless Array(theorem["axioms"]).sort == Array(expected["axioms"]).sort
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: theorem axioms do not match the contracted closure"
      end
      unless theorem["source"] == expected["source"]
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: theorem source does not match the contracted source"
      end

      evidence = RailsFormal::ProofCarrying.verify_theorem_evidence(
        name: theorem.fetch("name"), extraction: theorem["extraction"],
        proposition: theorem["proposition"], proposition_sha256: theorem["proposition_sha256"],
        axioms: theorem.fetch("axioms"), source: theorem.fetch("source"), root: context.root
      )
      extraction = theorem["extraction"]
      absolute = resolve_inside(context.root, extraction.fetch("path"))
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: theorem extraction is missing" unless
        File.file?(absolute)
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: theorem extraction digest is stale" unless
        digest_file(absolute) == extraction["sha256"]
      payload = verify_attestation!(
        issue, id, item,
        { "kind" => "rails_formal_theorem_evidence", "schema_version" => 1 }, context, "proof",
        artifact: { "path" => extraction.fetch("path"), "sha256" => extraction.fetch("sha256") }
      )
      unless payload["artifact_kind"] == "rails_formal_theorem_evidence"
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: extraction attestation has the wrong kind"
      end
      unless evidence["proposition_sha256"] == expected["type_sha256"]
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: extracted Lean type does not match the contracted proposition"
      end
      true
    rescue RailsFormal::ProofCarrying::InvalidSpec => error
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: #{error.message}"
    end

    def validate_document!(issue, id, item, contract, context)
      document = contract["expected_document"]
      unless document && item["path"] == document["path"]
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: document #{item['path'].inspect} is not the contracted boundary document"
      end
      unless item["sha256"] == document["sha256"]
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: document digest does not match the approved contract"
      end
      true
    end

    def validate_artifact!(issue, id, item, contract, context)
      expected = expected_artifact_for(contract, item)
      unless expected
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: artifact #{item['path'].inspect} is not in the contracted artifact set"
      end
      true
    end

    def validate_run!(issue, id, item, contract, context)
      run = item["run"]
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: run evidence needs a run object" unless
        run.is_a?(Hash)
      expected = expected_run_for(contract, run)
      raise InvalidAssurance,
            "issue #{issue.fetch('number')}: criterion #{id}: run is not the contracted CI record" unless
        expected
      %w[provider run_id commit result].each do |field|
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: run needs #{field}" unless
          run.key?(field)
      end
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: hosted run did not pass" unless
        %w[passed success].include?(run["result"]) && run["commit"] == item["commit"]

      absolute = resolve_inside(context.root, item.fetch("path"))
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: run record is missing" unless File.file?(absolute)
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: run record digest is stale" unless
        digest_file(absolute) == item["sha256"]
      record = JSON.parse(File.read(absolute, encoding: "utf-8"))
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: not a hosted run record" unless
        record["kind"] == "rails_formal_hosted_run" && record["schema_version"] == 1
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: run id does not match" unless
        record["run_id"] == run["run_id"]
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: run commit does not match" unless
        record["head_sha"] == item["commit"]
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: run conclusion is #{record['conclusion'].inspect}" unless
        record["conclusion"] == "success"
      verify_commit!(issue, id, record["head_sha"], context)

      payload = verify_attestation!(
        issue, id, item, record, context, "run",
        artifact: { "path" => item.fetch("path"), "sha256" => item.fetch("sha256") }
      )
      unless payload["artifact_kind"] == "rails_formal_hosted_run" && payload["run_id"] == record["run_id"] &&
             payload["commit"] == record["head_sha"] && payload["conclusion"] == record["conclusion"]
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: run attestation does not match the record"
      end

      jobs = Array(record["jobs"])
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: run has no jobs" if jobs.empty?
      failed = jobs.reject { |job| job["conclusion"] == "success" }
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: jobs did not all pass: " \
                              "#{failed.map { |job| job['name'] }.join(', ')}" unless failed.empty?
      skipped_steps = jobs.flat_map do |job|
        Array(job["steps"]).select { |step| UNSUCCESSFUL_JOB_CONCLUSIONS.include?(step["conclusion"]) }
                          .map { |step| "#{job['name']} / #{step['name']}" }
      end
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: required steps were not successful: " \
                              "#{skipped_steps.join(', ')}" unless skipped_steps.empty?

      job_names = jobs.map { |job| job["name"] }
      required = Array(expected["required_jobs"])
      missing_jobs = required.reject do |required_job|
        job_names.any? { |name| name == required_job || name.start_with?("#{required_job} (") }
      end
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: run lacks contracted jobs: #{missing_jobs.join(', ')}" unless
        missing_jobs.empty?

      manifest = record["verification_manifest"]
      if manifest
        path = resolve_inside(context.root, manifest.fetch("path"))
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: verification manifest is missing" unless File.file?(path)
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: verification manifest digest is stale" unless
          digest_file(path) == manifest["sha256"]
        document = JSON.parse(File.read(path, encoding: "utf-8"))
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: verification manifest did not pass" unless
          document["status"] == "passed" && document["commit"] == record["manifest_commit"]
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: verification manifest has blockers" unless
          Array(document["blockers"]).empty?
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: verification manifest records required skips" unless
          Array(document["skips"]).empty?
        required_manifest_jobs = Array(document["required_jobs"])
        missing_manifest = required_manifest_jobs.reject do |required_job|
          job_names.any? { |name| name == required_job || name.start_with?("#{required_job} (") }
        end
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: run record lacks required jobs: #{missing_manifest.join(', ')}" unless
          missing_manifest.empty?
      end
      true
    end

    def verify_attestation!(issue, id, item, record, context, evidence_kind, artifact: nil)
      path = artifact ? artifact["path"] : item["path"]
      sha = artifact ? artifact["sha256"] : item["sha256"]
      attestation = context.attestations.find do |candidate|
        candidate["artifact_path"] == path && candidate["artifact_sha256"] == sha
      end
      unless attestation
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: no trusted runner attestation for #{path}"
      end
      unless attestation["schema_version"] == ATTESTATION_SCHEMA_VERSION &&
             attestation["kind"] == "rails_formal_run_attestation"
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: unsupported attestation schema"
      end
      runner = Array(context.trust["runners"]).find { |candidate| candidate["id"] == attestation["runner_id"] }
      raise InvalidAssurance,
            "issue #{issue.fetch('number')}: criterion #{id}: attestation names an unknown runner #{attestation['runner_id'].inspect}" unless
        runner
      unless Array(runner["allowed_evidence_kinds"]).include?(evidence_kind)
        raise InvalidAssurance,
              "issue #{issue.fetch('number')}: criterion #{id}: runner #{runner['id']} may not attest #{evidence_kind} evidence"
      end
      verify_attestation_signature!(runner, attestation, issue, id)
      payload = attestation.fetch("payload")
      unless payload["artifact_path"] == path && payload["artifact_sha256"] == sha
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: attestation payload artifact does not match"
      end
      unless payload["artifact_kind"] == record["kind"]
        raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: attestation payload kind does not match"
      end
      payload
    end

    def verify_attestation_signature!(runner, attestation, issue, id)
      public_key = OpenSSL::PKey.read(runner.fetch("public_key"))
      signature = Base64.strict_decode64(attestation.fetch("signature"))
      data = JSON.generate(deep_sort(attestation.fetch("payload")))
      valid = if public_key.respond_to?(:oid) && public_key.oid == "ED25519"
                public_key.verify(nil, signature, data)
              else
                public_key.verify(OpenSSL::Digest.new("SHA256"), signature, data)
              end
      raise InvalidAssurance, "issue #{issue.fetch('number')}: criterion #{id}: attestation signature is invalid" unless valid
    rescue OpenSSL::PKey::PKeyError, OpenSSL::PKey::RSAError, ArgumentError => error
      raise InvalidAssurance,
            "issue #{issue.fetch('number')}: criterion #{id}: cannot verify attestation signature (#{error.message})"
    end

    def resolve_inside(root, path)
      absolute = File.expand_path(path.to_s, root)
      raise InvalidAssurance, "evidence path escapes the repository: #{path}" unless
        absolute.start_with?("#{File.expand_path(root)}/")

      absolute
    end

    def execution_command_matches?(left, right)
      a = Shellwords.split(left.to_s)
      b = Shellwords.split(right.to_s)
      return false if a.empty? || b.empty?

      File.basename(a.first).sub(/\.exe\z/i, "") == File.basename(b.first).sub(/\.exe\z/i, "") && a[1..] == b[1..]
    rescue ArgumentError
      false
    end

    # The ledger alone cannot tell whether a cited artifact establishes the
    # criterion. The independent audit findings are a second, checked-in gate:
    # an issue the audit did not verify may not be marked resolved, no matter
    # how complete its status array looks.
    def validate_audit!(entries, audit)
      raise InvalidAssurance, "audit findings must be an object" unless audit.is_a?(Hash)
      findings = audit.fetch("issues")
      raise InvalidAssurance, "audit findings issues must be an object" unless findings.is_a?(Hash)

      issue_ids = entries.keys.map(&:to_i).sort
      audit_ids = findings.keys.map(&:to_i).sort
      missing = issue_ids - audit_ids
      extra = audit_ids - issue_ids
      raise InvalidAssurance, "audit findings are missing issues: #{missing.join(', ')}" unless missing.empty?
      raise InvalidAssurance, "audit findings contain unknown issues: #{extra.join(', ')}" unless extra.empty?

      entries.each do |number, entry|
        finding = findings.fetch(number)
        verdict = finding["verdict"]
        unless AUDIT_VERDICTS.include?(verdict)
          raise InvalidAssurance, "issue #{number}: invalid audit verdict #{verdict.inspect}"
        end
        if entry.fetch("status") == "resolved" && !RESOLVED_AUDIT_VERDICTS.include?(verdict)
          raise InvalidAssurance,
                "issue #{number}: audit verdict #{verdict.inspect} does not permit resolved"
        end
        if entry.fetch("status") == "resolved" &&
           (!Array(finding["blockers"]).empty? || !Array(finding["required_to_close"]).empty?)
          raise InvalidAssurance,
                "issue #{number}: resolved requires an audit with no open blockers"
        end
      end
      true
    end

    def validate_evidence!(issue, item, index, root)
      raise InvalidAssurance, "issue #{issue.fetch('number')}: evidence #{index} must be an object" unless item.is_a?(Hash)
      kind = item["kind"]
      raise InvalidAssurance, "issue #{issue.fetch('number')}: unknown evidence kind #{kind.inspect}" unless EVIDENCE_KINDS.include?(kind)
      unless item["boundary"].is_a?(String) && !item["boundary"].strip.empty?
        raise InvalidAssurance, "issue #{issue.fetch('number')}: evidence #{index} must state its boundary"
      end
      return true if item["source"] == "external"

      path = item.fetch("path")
      absolute = resolve_inside(root, path)
      unless File.file?(absolute)
        raise InvalidAssurance, "issue #{issue.fetch('number')}: evidence path does not exist inside the repository: #{path}"
      end
      if item["sha256"] && digest_file(absolute) != item["sha256"]
        message = "issue #{issue.fetch('number')}: evidence digest is stale: #{path}"
        raise InvalidAssurance, message unless block_given?

        yield message
      end
      if EXECUTION_KINDS.include?(kind)
        command = item["command"]
        raise InvalidAssurance, "issue #{issue.fetch('number')}: #{kind} evidence needs a command" unless
          command.is_a?(String) && !command.strip.empty?
        raise InvalidAssurance, "issue #{issue.fetch('number')}: #{kind} evidence needs a result" unless
          item["result"].is_a?(String) && !item["result"].strip.empty?
      end
      true
    end

    def derive_status(criteria)
      completed = criteria.count { |value| COMPLETED_STATUSES.include?(value) }
      if completed == criteria.length
        "resolved"
      elsif completed.positive?
        "partially_resolved"
      elsif criteria.all? { |value| value == "external" }
        "external"
      else
        "open"
      end
    end

    def issue_report(issue, entry, contracts, issue_states = nil)
      snapshot = issue_states && Array(issue_states["issues"]).find { |state| state["number"] == issue.fetch("number") }
      {
        "number" => issue.fetch("number"),
        "title" => issue.fetch("title"),
        "priority" => issue["priority"],
        "github_state" => snapshot && snapshot["state"],
        "review_issue" => issue.fetch("title").to_s.match?(REVIEW_TITLE),
        "status" => entry.fetch("status"),
        "criteria" => issue.fetch("acceptance_criteria").each_with_index.map do |text, index|
          id = criterion_id(issue.fetch("number"), index)
          contract = contracts.fetch("criteria")[id] || {}
          bound = Array(entry.dig("criterion_evidence", index)).map { |offset| entry.fetch("evidence")[offset] }.compact
          {
            "id" => id,
            "text" => text,
            "status" => entry.fetch("criteria").fetch(index),
            "required_evidence" => contract["required_evidence"],
            "boundary_ok" => contract["boundary_ok"],
            "subject" => contract["subject"],
            "scope" => contract["scope"],
            "observed_property" => contract["observed_property"],
            "check_method" => contract["check_method"],
            "expected_proposition" => contract["expected_proposition"],
            "contract_sha256" => contract.empty? ? nil : canonical_contract_sha256(contract),
            "evidence" => bound.map do |item|
              {
                "id" => item["id"], "kind" => item["kind"], "path" => item["path"],
                "result" => item["result"], "commit" => item["commit"],
                "sha256" => item["sha256"], "theorem" => item.dig("theorem", "name")
              }
            end
          }
        end,
        "evidence" => entry.fetch("evidence"),
        "notes" => entry["notes"]
      }
    end

    def render_markdown(report)
      lines = [
        "# Issue Resolution Report",
        "",
        "- **Generated**: #{report.fetch('generated_at')}",
        "- **Issues**: #{report.fetch('issue_count')}",
        "- **Acceptance criteria**: #{report.fetch('criterion_count')}",
        "- **Issue statuses**: #{report.fetch('status_counts').sort.to_h.map { |key, value| "#{key}=#{value}" }.join(', ')}",
        "- **Criterion statuses**: #{report.fetch('criteria_counts').sort.to_h.map { |key, value| "#{key}=#{value}" }.join(', ')}",
        "- **GitHub state snapshot**: #{report.dig('github_state_snapshot', 'captured_at') || 'missing'}",
        "- **Blockers**: #{Array(report['blockers']).length}",
        "",
        "| Issue | Priority | GitHub | Status | Criteria | Evidence |",
        "|---|---|---|---|---|---|"
      ]
      report.fetch("issues").sort_by { |issue| issue.fetch("number") }.each do |issue|
        criteria = issue.fetch("criteria").group_by { |item| item.fetch("status") }
                        .sort.to_h.map { |key, value| "#{key}:#{value.length}" }.join(" ")
        evidence = issue.fetch("evidence").map { |item| "`#{item['path'] || item['source']}`" }.uniq.join("<br>")
        lines << "| ##{issue.fetch('number')} | #{issue['priority'] || ''} | #{issue['github_state'] || ''} | `#{issue.fetch('status')}` | #{criteria} | #{evidence} |"
      end
      lines << ""
      blockers = Array(report["blockers"])
      unless blockers.empty?
        lines << "## Blockers"
        lines << ""
        blockers.each { |blocker| lines << "- #{blocker}" }
        lines << ""
      end
      lines.join("\n")
    end
  end
end
