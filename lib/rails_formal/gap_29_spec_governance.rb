# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "time"
require_relative "trusted_approval"
require_relative "semantic_diff"

module RailsFormal
  # Issue #29 (GAP.29.1 / GAP.29.2, follow-up 29.R1-R3):
  # Separates descriptive (implementation-derived), observed (runtime/test
  # observation), and normative (human-approved requirement) specifications.
  # Normative approval is delegated to the #65 TrustedApproval verifier and is
  # bound to requirement id/version, natural-language/formal digests, authority,
  # scope, rationale, validity window, and revocation. Approved normative entries
  # are automatically expired when code, dependency, contract, or deadline
  # bindings change, and an expired requirement can no longer validate usage.
  module Gap29SpecGovernance
    SCHEMA_VERSION = 1
    ISSUE_ID = 29
    WORK_IDS = %w[GAP.29.1 GAP.29.2].freeze
    KINDS = %w[descriptive observed normative].freeze
    APPROVAL_STATES = %w[draft pending_review approved expired revoked].freeze
    NORMATIVE_AUTHORITY = "normative_requirement_approval"
    AUTO_APPROVERS = %w[system ci bot automated auto agent].freeze
    CHANGE_DIMENSIONS = %w[code dependency contract deadline].freeze
    HASH_PATTERN = /\A[0-9a-f]{64}\z/.freeze
    BUG_JUSTIFICATION = /(implementation|code|observed).{0,80}(bug|defect|mismatch|behavio[u]?r)|to match (the )?(implementation|code)|auto.?weaken/i.freeze
    PROVENANCE_BY_KIND = {
      "descriptive" => %w[implementation_derivation inferred_from_code source_derivation],
      "observed" => %w[runtime_observation test_observation observation],
      "normative" => %w[human_requirement stakeholder_requirement regulatory_requirement]
    }.freeze
    ACCEPTED_COMPARISON_STATUSES = %w[
      equivalent equal equivalent_with_smt proven_equivalent
    ].freeze
    INCOMPLETE_COMPARISON_STATUSES = %w[
      not_run unknown unsupported timeout incomplete incomparable inconclusive solver_unavailable solver_error
    ].freeze

    class InvalidSpec < ArgumentError; end
    class InvalidApproval < ArgumentError; end
    class InvalidUsage < ArgumentError; end

    module_function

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
        value.each_with_object({}) do |(key, item), out|
          out[key.to_s] = canonical_value(item)
        end.sort.to_h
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

    def sha256_text(text)
      Digest::SHA256.hexdigest(text.to_s)
    end

    def sha256_file(path)
      Digest::SHA256.file(path).hexdigest
    end

    def formal_expression(entry)
      value = entry["formal_expression"]
      return value if value.is_a?(String)

      formal = entry["formal"]
      return formal if formal.is_a?(String)
      return formal["expression"].to_s if formal.is_a?(Hash)

      ""
    end

    def natural_language_text(entry)
      value = entry["natural_language_text"]
      return value.to_s unless value.nil?

      natural = entry["natural_language"]
      return natural["text"].to_s if natural.is_a?(Hash)

      natural.to_s
    end

    def formal_digest(entry)
      sha256_text(formal_expression(entry))
    end

    def natural_language_digest(entry)
      sha256_text(natural_language_text(entry))
    end

    def spec_content_digest(entry)
      digest_json(
        "id" => entry["id"].to_s,
        "version" => entry["version"].to_s,
        "kind" => entry["kind"].to_s,
        "provenance" => entry["provenance"],
        "natural_language" => entry["natural_language"],
        "natural_language_text" => entry["natural_language_text"],
        "formal" => entry["formal"],
        "formal_expression" => entry["formal_expression"],
        "ambiguities" => entry["ambiguities"] || [],
        "counterexamples" => entry["counterexamples"] || [],
        "correspondence" => entry["correspondence"] || [],
        "bindings" => bindings_for(entry)
      )
    end

    def normalize_digest(value)
      return nil if value.nil?

      text = value.to_s
      return nil if text.strip.empty?
      return text if text.match?(HASH_PATTERN)

      sha256_text(text)
    end

    def parse_time(value)
      return value.utc if value.is_a?(Time)

      Time.iso8601(value.to_s)
    rescue ArgumentError
      nil
    end

    def normalize_binding(dimension, value)
      return nil if value.nil?

      if dimension == "deadline"
        parsed = parse_time(value)
        parsed ? parsed.utc.iso8601 : value.to_s
      else
        normalize_digest(value)
      end
    end

    def bindings_for(entry)
      raw = entry["bindings"]
      raw = {} unless raw.is_a?(Hash)
      CHANGE_DIMENSIONS.each_with_object({}) do |dimension, out|
        if raw.key?(dimension) && !raw[dimension].nil?
          out[dimension] = raw[dimension]
        elsif dimension == "deadline" && entry.key?("deadline") && !entry["deadline"].nil?
          out[dimension] = entry["deadline"]
        elsif dimension != "deadline" && entry.key?("#{dimension}_sha256") && !entry["#{dimension}_sha256"].nil?
          out[dimension] = entry["#{dimension}_sha256"]
        end
      end
    end

    def validate_entry!(entry, entry_kind)
      raise InvalidSpec, "specification entry must be an object" unless entry.is_a?(Hash)
      raise InvalidSpec, "unknown specification kind #{entry_kind.inspect}" unless KINDS.include?(entry_kind)
      raise InvalidSpec, "specification id must be a nonempty string" if entry["id"].to_s.strip.empty?
      raise InvalidSpec, "specification version must be a nonempty string" if entry["version"].to_s.strip.empty?

      provenance = entry["provenance"]
      unless provenance.is_a?(Hash) && !provenance["kind"].to_s.strip.empty?
        raise InvalidSpec, "#{entry_kind} provenance must be an object with a nonempty kind"
      end
      allowed = PROVENANCE_BY_KIND.fetch(entry_kind)
      unless allowed.include?(provenance["kind"].to_s)
        raise InvalidSpec,
              "#{entry_kind} provenance must be one of #{allowed.join(', ')}, got #{provenance['kind'].inspect}"
      end

      return unless entry_kind == "normative"

      if formal_expression(entry).strip.empty?
        raise InvalidSpec, "normative specification requires a formal expression"
      end
      if natural_language_text(entry).strip.empty?
        raise InvalidSpec, "normative specification requires a natural-language requirement"
      end
    end

    def expected_approval_fields(entry)
      {
        "requirement_id" => entry["id"].to_s,
        "requirement_version" => entry["version"].to_s,
        "formal_sha256" => formal_digest(entry),
        "natural_language_sha256" => natural_language_digest(entry)
      }
    end

    # Verify and apply a #65 TrustedApproval record. A bare approver string,
    # self-declared flag, unsigned record, or hash-only match is rejected.
    def approve_entry(entry, approval: nil, rationale: nil, approver: nil,
                      reviewer_keys: {}, trusted_reviewers: [], now: Time.now.utc,
                      revoked_approval_ids: [], change_request: nil)
      raise InvalidApproval, "only normative entries can be approved" unless
        entry.is_a?(Hash) && entry["kind"].to_s == "normative"
      if !approver.nil? && AUTO_APPROVERS.include?(approver.to_s.downcase)
        raise InvalidApproval, "approver must be an authenticated human, not #{approver.inspect}"
      end
      raise InvalidSpec, "normative specification requires a version" if entry["version"].to_s.strip.empty?
      if formal_expression(entry).strip.empty? || natural_language_text(entry).strip.empty?
        raise InvalidSpec, "normative specification requires both natural-language and formal content"
      end
      if approval.nil?
        raise InvalidApproval,
              "an approver name alone is not approval; a signed #65 TrustedApproval record is required"
      end
      raise InvalidApproval, "approval must be an object" unless approval.is_a?(Hash)
      raise InvalidApproval, "approval_id is required" if approval["approval_id"].to_s.strip.empty?
      raise InvalidApproval, "approval must be signed by a human, not #{approval['reviewer'].inspect}" if
        AUTO_APPROVERS.include?(approval["reviewer"].to_s.downcase)

      signed_reason = approval["reason"].to_s
      reason = rationale.nil? ? signed_reason : rationale.to_s
      raise InvalidApproval, "rationale is required" if reason.strip.empty?
      if !rationale.nil? && !signed_reason.strip.empty? && signed_reason.strip != rationale.to_s.strip
        raise InvalidApproval, "rationale does not match the signed approval reason"
      end
      if reason.match?(BUG_JUSTIFICATION) && (change_request || approval["change_request"]).to_s.strip.empty?
        raise InvalidApproval,
              "normative weakening that cites implementation behavior requires an explicit requirement-change record"
      end

      expected = expected_approval_fields(entry)
      verified = begin
        TrustedApproval.verify(
          approval, reviewer_keys: reviewer_keys, trusted_reviewers: trusted_reviewers,
          now: now, revoked_ids: revoked_approval_ids, expected: expected,
          required_authority: NORMATIVE_AUTHORITY, subject_scope: entry["id"]
        )
      rescue TrustedApproval::Invalid => error
        raise InvalidApproval, error.message
      end
      if AUTO_APPROVERS.include?(verified["reviewer"].to_s.downcase)
        raise InvalidApproval, "automated reviewer #{verified['reviewer'].inspect} cannot approve a normative requirement"
      end
      if !approver.nil? && approver.to_s != verified["reviewer"].to_s
        raise InvalidApproval, "approver #{approver.inspect} does not match the signed reviewer"
      end

      approved = deep_copy(entry)
      submitted = approved["state"].to_s
      from_state = APPROVAL_STATES.include?(submitted) ? submitted : "draft"
      snapshot = {
        "approval_id" => verified["approval_id"],
        "reviewer" => verified["reviewer"],
        "reviewer_authority" => verified["reviewer_authority"],
        "reviewer_scope" => verified["reviewer_scope"],
        "key_id" => verified["key_id"],
        "verified_at" => verified["verified_at"],
        "requirement_id" => expected.fetch("requirement_id"),
        "requirement_version" => expected.fetch("requirement_version"),
        "formal_sha256" => expected.fetch("formal_sha256"),
        "natural_language_sha256" => expected.fetch("natural_language_sha256"),
        "content_sha256" => spec_content_digest(entry),
        "bindings" => bindings_for(entry),
        "rationale" => reason,
        "change_request" => change_request || verified["change_request"],
        "issued_at" => verified["issued_at"],
        "expires_at" => verified["expires_at"]
      }
      history = Array(approved["history"])
      history << {
        "action" => "approved", "from" => from_state, "to" => "approved",
        "reviewer" => verified["reviewer"], "approval_id" => verified["approval_id"],
        "rationale" => reason, "at" => verified["verified_at"]
      }
      approved["state"] = "approved"
      approved["approval"] = deep_copy(approval)
      approved["approval_snapshot"] = snapshot
      approved["history"] = history
      approved
    end

    def transition_entry!(entry, to_state, reason, at)
      from_state = entry["state"].to_s
      entry["state"] = to_state
      entry[to_state == "revoked" ? "revoked_at" : "expired_at"] = at.utc.iso8601
      entry[to_state == "revoked" ? "revocation_reason" : "expiration_reason"] = reason.to_s
      entry["history"] = Array(entry["history"]) + [{
        "action" => to_state, "from" => from_state, "to" => to_state,
        "reason" => reason.to_s, "at" => at.utc.iso8601
      }]
      entry
    end

    def comparison_accepted?(result)
      return false unless result.is_a?(Hash)

      status = result["status"].to_s
      method = result["method"].to_s
      return false if INCOMPLETE_COMPARISON_STATUSES.include?(status)
      return false if result["complete"] == false
      return false unless ACCEPTED_COMPARISON_STATUSES.include?(status)
      return false unless %w[smt quint].include?(method)
      return false if result["domain_size"].to_i <= 0 && result.key?("domain_size")
      return false if result["domain_size"].to_s == "0"
      return false if result["solver_status"].to_s.match?(/unknown|timeout|unsupported|incomplete/i)

      true
    end

    def compare_expressions(normative_entry, observed_expression, comparator: nil,
                            domains: {}, smt: true)
      observed = observed_expression.to_s
      if observed.strip.empty?
        return { "accepted" => false, "status" => "rejected",
                 "reason" => "observed_expression_missing", "method" => nil }
      end
      if comparator
        result = begin
          comparator.call(normative_entry, observed)
        rescue StandardError => error
          { "status" => "error", "reason" => error.message }
        end
        unless result.is_a?(Hash)
          result = { "status" => "error", "reason" => "comparator must return an object",
                     "raw" => result.to_s }
        end
        result = result.transform_keys(&:to_s)
        if comparison_accepted?(result)
          return result.merge("accepted" => true, "status" => result["status"].to_s)
        end
        reason = if result.is_a?(Hash) && !result["reason"].to_s.strip.empty?
                   result["reason"].to_s
                 else
                   "semantic_comparison_not_completed"
                 end
        hard_reject = result.is_a?(Hash) && %w[differences_found distinguishable rejected not_equivalent].include?(result["status"].to_s)
        return result.merge("accepted" => false, "status" => hard_reject ? "rejected" : "needs_review",
                            "reason" => reason)
      end

      normative = formal_expression(normative_entry)
      report = begin
        SemanticDiff.expressions(
          old_source: observed, new_source: normative,
          domains: domains, smt: smt
        )
      rescue SemanticDiff::InvalidDiff => error
        return { "accepted" => false, "status" => "needs_review",
                 "reason" => "incomparable: #{error.message}", "method" => "smt" }
      end
      semantic_status = report.fetch("status").to_s
      smt_report = report["smt"]
      domain_size = report["domain_size"].to_i
      base = {
        "semantic_status" => semantic_status,
        "witnesses" => report.fetch("witnesses", []),
        "witness_count" => report.fetch("witness_count", 0),
        "domain_size" => domain_size,
        "smt" => smt_report,
        "method" => "smt"
      }
      if semantic_status == "differences_found"
        return base.merge("accepted" => false, "status" => "rejected",
                          "reason" => "semantic_difference_found")
      end
      if semantic_status == "incomparable"
        return base.merge("accepted" => false, "status" => "needs_review",
                          "reason" => "semantic_comparison_incomparable")
      end
      if semantic_status != "no_observed_difference" || domain_size <= 0
        return base.merge("accepted" => false, "status" => "needs_review",
                          "reason" => "semantic_comparison_incomplete_or_empty_domain")
      end
      unless smt && smt_report.is_a?(Hash)
        return base.merge("accepted" => false, "status" => "needs_review",
                          "reason" => "symbolic_smt_equivalence_not_run")
      end
      smt_status = smt_report["status"].to_s
      if smt_status == "equivalent_over_allowed_domain"
        base.merge("accepted" => true, "status" => "equivalent_with_smt",
                   "reason" => "smt_equivalent_over_allowed_domain")
      elsif smt_status == "distinguishable"
        base.merge("accepted" => false, "status" => "rejected",
                   "reason" => "smt_distinguishable")
      else
        base.merge("accepted" => false, "status" => "needs_review",
                   "reason" => "semantic_comparison_unverified_smt_#{smt_status}")
      end
    end

    class Registry
      attr_reader :reviewer_keys, :trusted_reviewers, :revoked_approval_ids, :now

      def initialize(reviewer_keys: {}, trusted_reviewers: [], revoked_approval_ids: [],
                     now: Time.now.utc)
        @reviewer_keys = reviewer_keys.is_a?(Hash) ? Gap29SpecGovernance.deep_copy(reviewer_keys) : {}
        @trusted_reviewers = trusted_reviewers
        @revoked_approval_ids = Array(revoked_approval_ids).map(&:to_s)
        @now = now
        @stores = KINDS.each_with_object({}) { |entry_kind, out| out[entry_kind] = [] }
      end

      def add(entry, kind: nil)
        raise InvalidSpec, "specification entry must be an object" unless entry.is_a?(Hash)

        item = Gap29SpecGovernance.deep_copy(entry)
        entry_kind = (kind || item["kind"]).to_s
        item["kind"] = entry_kind
        Gap29SpecGovernance.validate_entry!(item, entry_kind)
        if entry_kind == "normative"
          requested_state = item["state"].to_s
          if requested_state == "approved" || item.key?("approval")
            unless requested_state == "approved" && item["approval"].is_a?(Hash)
              raise InvalidApproval, "cannot register an approved normative entry without a signed approval record"
            end
            item = Gap29SpecGovernance.approve_entry(
              item.merge("state" => "pending_review"), approval: item["approval"],
              rationale: item.dig("approval", "reason"), reviewer_keys: @reviewer_keys,
              trusted_reviewers: @trusted_reviewers, now: @now,
              revoked_approval_ids: @revoked_approval_ids
            )
          elsif requested_state.empty?
            item["state"] = "draft"
          elsif !%w[draft pending_review].include?(requested_state)
            raise InvalidApproval,
                  "cannot register normative entry in state #{requested_state.inspect} without authenticated approval"
          end
          item["history"] = Array(item["history"])
        else
          item["state"] = entry_kind
        end

        existing = find_record(entry_kind, item["id"], item["version"])
        if existing
          if Gap29SpecGovernance.spec_content_digest(existing) == Gap29SpecGovernance.spec_content_digest(item)
            return Gap29SpecGovernance.deep_copy(existing)
          end
          raise InvalidSpec,
                "#{entry_kind} specification #{item['id']} v#{item['version']} already exists with different content; register a new version"
        end
        if entry_kind == "normative"
          @stores["normative"].each do |previous_entry|
            next if previous_entry["version"].to_s == item["version"].to_s
            next unless previous_entry["state"] == "approved"

            Gap29SpecGovernance.transition_entry!(previous_entry, "expired", "normative_changed", @now)
          end
        end
        @stores[entry_kind] << item
        Gap29SpecGovernance.deep_copy(item)
      end
      alias register add

      def fetch(kind:, id:, version: nil)
        found = find_record(kind.to_s, id.to_s, version)
        found ? Gap29SpecGovernance.deep_copy(found) : nil
      end

      def entries(kind_arg = nil, kind: nil)
        kind ||= kind_arg
        if kind
          store = @stores[kind.to_s]
          raise InvalidSpec, "unknown specification kind #{kind.inspect}" unless store

          Gap29SpecGovernance.deep_copy(store)
        else
          KINDS.each_with_object({}) do |entry_kind, out|
            out[entry_kind] = Gap29SpecGovernance.deep_copy(@stores[entry_kind])
          end
        end
      end

      def submit_for_review(id, version: nil, reason: "pending human review")
        record = find_record("normative", id.to_s, version)
        raise InvalidSpec, "normative specification #{id.inspect} not found" unless record

        if record["state"] == "draft"
          record["state"] = "pending_review"
          record["history"] = Array(record["history"]) + [{
            "action" => "submit_for_review", "from" => "draft", "to" => "pending_review",
            "reason" => reason.to_s, "at" => @now.utc.iso8601
          }]
        elsif record["state"] != "pending_review"
          raise InvalidUsage, "cannot submit #{id} v#{record['version']} from state #{record['state'].inspect}"
        end
        Gap29SpecGovernance.deep_copy(record)
      end

      def approve(target, version: nil, approval: nil, rationale: nil, approver: nil,
                  reviewer_keys: @reviewer_keys, trusted_reviewers: @trusted_reviewers,
                  now: @now, revoked_approval_ids: @revoked_approval_ids, change_request: nil)
        record = if target.is_a?(Hash)
                   found = find_record("normative", target["id"].to_s, target["version"])
                   raise InvalidSpec, "normative specification is not registered" unless found
                   unless Gap29SpecGovernance.spec_content_digest(found) == Gap29SpecGovernance.spec_content_digest(target)
                     raise InvalidSpec, "registered normative content differs; register a new version"
                   end
                   found
                 else
                   find_record("normative", target.to_s, version)
                 end
        raise InvalidSpec, "normative specification #{target.inspect} not found" unless record
        if %w[expired revoked].include?(record["state"])
          raise InvalidUsage, "cannot approve an #{record['state']} version; register a new version"
        end

        updated = Gap29SpecGovernance.approve_entry(
          record, approval: approval, rationale: rationale, approver: approver,
          reviewer_keys: reviewer_keys, trusted_reviewers: trusted_reviewers,
          now: now, revoked_approval_ids: revoked_approval_ids,
          change_request: change_request
        )
        replace_record(record, updated)
        Gap29SpecGovernance.deep_copy(updated)
      end

      def revoke(id, version: nil, reason: "revoked by human reviewer")
        raise InvalidUsage, "revocation reason is required" if reason.to_s.strip.empty?

        record = find_record("normative", id.to_s, version)
        raise InvalidSpec, "normative specification #{id.inspect} not found" unless record

        approval_id = record.dig("approval_snapshot", "approval_id") || record.dig("approval", "approval_id")
        @revoked_approval_ids << approval_id.to_s unless approval_id.to_s.empty? || @revoked_approval_ids.include?(approval_id.to_s)
        Gap29SpecGovernance.transition_entry!(record, "revoked", reason, @now)
        Gap29SpecGovernance.deep_copy(record)
      end

      def refresh!(context: {}, now: @now)
        @now = now unless now.nil?
        @stores["normative"].each do |record|
          next unless record["state"] == "approved"

          reason = expiration_reason(record, context: context)
          next unless reason

          to_state = reason.start_with?("approval_revoked") ? "revoked" : "expired"
          Gap29SpecGovernance.transition_entry!(record, to_state, reason, @now)
        end
        self
      end

      def verify(id, version: nil, observed_expression: nil, context: {}, domains: {},
                 smt: true, comparator: nil, now: nil)
        refresh!(context: context, now: now || @now)
        record = find_record("normative", id.to_s, version)
        unless record
          return rejected("normative_spec_missing", "normative specification #{id.inspect} is not registered")
        end

        case record["state"]
        when "approved"
          invalid_reason = expiration_reason(record, context: context)
          if invalid_reason
            to_state = invalid_reason.start_with?("approval_revoked") ? "revoked" : "expired"
            Gap29SpecGovernance.transition_entry!(record, to_state, invalid_reason, now || @now)
            return rejected("normative_spec_#{to_state}", invalid_reason, record)
          end
        when "expired"
          return rejected("normative_spec_expired", record["expiration_reason"] || "normative specification expired", record)
        when "revoked"
          return rejected("normative_spec_revoked", record["revocation_reason"] || "normative specification revoked", record)
        when "pending_review"
          return rejected("normative_spec_pending_review", "normative specification awaits human approval", record)
        else
          return rejected("normative_spec_draft", "normative specification has no human approval", record)
        end

        comparison = nil
        if observed_expression
          comparison = Gap29SpecGovernance.compare_expressions(
            record, observed_expression, comparator: comparator, domains: domains, smt: smt
          )
          unless comparison["accepted"]
            result_status = comparison["status"] == "rejected" ? "rejected" : "needs_review"
            return {
              "schema_version" => SCHEMA_VERSION,
              "kind" => "rails_formal_gap_29_usage_check",
              "issue_id" => ISSUE_ID,
              "status" => result_status,
              "valid" => false,
              "reason" => comparison["reason"],
              "requirement_id" => record["id"],
              "requirement_version" => record["version"],
              "spec_state" => record["state"],
              "comparison" => comparison
            }
          end
        end
        {
          "schema_version" => SCHEMA_VERSION,
          "kind" => "rails_formal_gap_29_usage_check",
          "issue_id" => ISSUE_ID,
          "status" => "verified",
          "valid" => true,
          "reason" => "authenticated_approval_current",
          "requirement_id" => record["id"],
          "requirement_version" => record["version"],
          "spec_state" => record["state"],
          "approval_id" => record.dig("approval_snapshot", "approval_id"),
          "comparison" => comparison
        }
      end

      def compare_views(id, domains: {}, smt: true, version: nil)
        descriptive = find_record("descriptive", id.to_s, version)
        normative = find_record("normative", id.to_s, version)
        return { "id" => id.to_s, "status" => "missing_side" } unless descriptive && normative

        left = formal_expression(descriptive)
        right = formal_expression(normative)
        report = begin
          SemanticDiff.expressions(old_source: left, new_source: right, domains: domains, smt: smt)
        rescue SemanticDiff::InvalidDiff => error
          { "status" => "incomparable", "error" => error.message, "witnesses" => [] }
        end
        {
          "id" => id.to_s,
          "status" => report["status"],
          "witness_count" => report["witness_count"],
          "witnesses" => report["witnesses"] || [],
          "smt" => report["smt"],
          "normative_state" => normative["state"],
          "normative_version" => normative["version"],
          "descriptive_version" => descriptive["version"],
          "note" => "implementation/observation behavior is descriptive only and never overrides the normative requirement"
        }
      end

      def report
        refresh!
        normative = @stores["normative"]
        unapproved = normative.reject { |entry| entry["state"] == "approved" }
        {
          "schema_version" => SCHEMA_VERSION,
          "kind" => "rails_formal_gap_29_spec_governance_report",
          "issue_id" => ISSUE_ID,
          "work_ids" => WORK_IDS.dup,
          "status" => !normative.empty? && unapproved.empty? ? "approved" : "needs_review",
          "smt_enabled" => true,
          "descriptive_versions" => summarize_kind("descriptive"),
          "observed_versions" => summarize_kind("observed"),
          "normative_versions" => summarize_kind("normative"),
          "entries" => KINDS.each_with_object({}) do |entry_kind, out|
            out[entry_kind] = Gap29SpecGovernance.deep_copy(@stores[entry_kind])
          end,
          "approval_states" => APPROVAL_STATES.dup,
          "pending_or_invalid" => unapproved.map do |entry|
            { "id" => entry["id"], "version" => entry["version"], "state" => entry["state"],
              "reason" => entry["expiration_reason"] || entry["revocation_reason"] }
          end,
          "rules" => [
            "Descriptive, observed, and normative specifications are stored separately with independent versions and provenance.",
            "A normative requirement is approved only through #65 TrustedApproval with authenticated principal, authority, scope, exact id/version, natural-language/formal digests, rationale, and validity window.",
            "An approver string, self-declared flag, or bare digest match never approves a normative requirement.",
            "Approval is automatically expired when code, dependency, contract, or deadline bindings change or the approval window lapses.",
            "Expired, revoked, draft, pending_review, or stale-approval normative requirements cannot validate usage.",
            "Unfinished, unknown, timeout, unsupported, empty-domain, or finite-only semantic comparisons are never treated as approved equivalence.",
            "Implementation bugs or observations are never used to weaken a normative requirement automatically."
          ],
          "limitations" => [
            "Key custody, reviewer identity enrollment, and revocation list distribution are external trusted inputs.",
            "The registry cannot prove a reviewer understood the natural-language requirement.",
            "Quint equivalence is accepted only through an injected completed comparator; unavailable/unfinished Quint is needs_review.",
            "No Lean theorem is introduced by this Ruby governance module."
          ]
        }
      end

      private

      def summarize_kind(entry_kind)
        @stores[entry_kind].map do |entry|
          {
            "id" => entry["id"], "version" => entry["version"], "kind" => entry["kind"],
            "state" => entry["state"], "provenance" => entry["provenance"],
            "formal_sha256" => Gap29SpecGovernance.formal_digest(entry),
            "natural_language_sha256" => Gap29SpecGovernance.natural_language_digest(entry),
            "content_sha256" => Gap29SpecGovernance.spec_content_digest(entry),
            "bindings" => Gap29SpecGovernance.bindings_for(entry)
          }
        end
      end

      def find_record(entry_kind, id, version)
        store = @stores[entry_kind]
        return nil unless store

        matches = store.select { |entry| entry["id"].to_s == id.to_s }
        if version.nil?
          matches.last
        else
          matches.find { |entry| entry["version"].to_s == version.to_s }
        end
      end

      def replace_record(old_record, new_record)
        store = @stores[new_record["kind"].to_s]
        index = store.index { |entry| entry.equal?(old_record) }
        raise InvalidSpec, "internal error: registered record vanished" unless index

        store[index] = new_record
      end

      def rejected(reason, detail, record = nil)
        {
          "schema_version" => SCHEMA_VERSION,
          "kind" => "rails_formal_gap_29_usage_check",
          "issue_id" => ISSUE_ID,
          "status" => "rejected",
          "valid" => false,
          "reason" => reason,
          "detail" => detail,
          "requirement_id" => record && record["id"],
          "requirement_version" => record && record["version"],
          "spec_state" => record && record["state"]
        }
      end

      def expiration_reason(record, context:)
        snapshot = record["approval_snapshot"]
        return "missing_approval_snapshot" unless snapshot.is_a?(Hash)

        if snapshot["requirement_id"].to_s != record["id"].to_s ||
           snapshot["requirement_version"].to_s != record["version"].to_s
          return "approval_bound_to_other_requirement_or_version"
        end
        if snapshot["formal_sha256"].to_s != Gap29SpecGovernance.formal_digest(record) ||
           snapshot["natural_language_sha256"].to_s != Gap29SpecGovernance.natural_language_digest(record)
          return "content_changed_after_approval"
        end

        approved_bindings = snapshot["bindings"].is_a?(Hash) ? snapshot["bindings"] : {}
        current_bindings = Gap29SpecGovernance.bindings_for(record)
        supplied = context.is_a?(Hash) ? context : {}

        CHANGE_DIMENSIONS.each do |dimension|
          approved_raw = approved_bindings[dimension]
          current_raw = if supplied.key?(dimension) && !supplied[dimension].nil?
                          supplied[dimension]
                        else
                          current_bindings[dimension]
                        end
          approved_value = Gap29SpecGovernance.normalize_binding(dimension, approved_raw)
          current_value = Gap29SpecGovernance.normalize_binding(dimension, current_raw)
          if approved_value != current_value
            return dimension == "deadline" ? "deadline_changed" : "#{dimension}_changed"
          end
          next unless dimension == "deadline" && !current_value.nil?

          deadline_time = Gap29SpecGovernance.parse_time(current_value)
          return "deadline_expired" if deadline_time && @now > deadline_time
        end

        approval = record["approval"]
        return "missing_signed_approval" unless approval.is_a?(Hash)
        if approval["revoked"] == true || !approval["revoked_at"].to_s.strip.empty?
          return "approval_revoked"
        end
        approval_id = approval["approval_id"].to_s
        return "approval_revoked" if !approval_id.empty? && @revoked_approval_ids.include?(approval_id)

        begin
          TrustedApproval.verify(
            approval, reviewer_keys: @reviewer_keys, trusted_reviewers: @trusted_reviewers,
            now: @now, revoked_ids: @revoked_approval_ids,
            expected: Gap29SpecGovernance.expected_approval_fields(record),
            required_authority: NORMATIVE_AUTHORITY, subject_scope: record["id"]
          )
        rescue TrustedApproval::Invalid => error
          message = error.message.to_s
          return "approval_revoked" if message.include?("revoked")
          return "approval_window_expired" if message.include?("expired") || message.include?("timestamps")

          return "approval_invalid_#{message.gsub(/[^a-zA-Z0-9_]+/, '_')}"
        end
        nil
      end
    end
  end
end
