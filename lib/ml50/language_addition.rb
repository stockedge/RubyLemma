# frozen_string_literal: true

require "digest"
require "json"
require "openssl"
require "pathname"
require "time"
require_relative "canonical"
require_relative "oracle_receipt"
require_relative "data_policy"
require_relative "schema"

module ML50
  # AI language-addition pipeline (ML50-22, issue #107).
  #
  # The pipeline turns an untrusted, versioned proposal into four gated
  # artifacts: a validated spec package, an authenticated human approval bound
  # to the proposal/spec hashes and a commit, a generated adapter/test skeleton,
  # and a hash-chained audit trail. It never calls a model or the network. A
  # proposal is data only: text in an untrusted document is scanned and
  # quarantined, never interpreted as an instruction. Generation always reports
  # `unverified_skeleton`; it never upgrades a self-reported claim to proof.
  module LanguageAddition
    class Invalid < ArgumentError; end
    class ApprovalInvalid < Invalid; end
    class AuditInvalid < Invalid; end

    SCHEMA_VERSION = 1
    PROPOSAL_CONTRACT = "ml50.language.proposal.v1"
    APPROVAL_CONTRACT = "ml50.language.approval.v1"
    GENERATION_CONTRACT = "ml50.language.generation.v1"
    AUDIT_CONTRACT = "ml50.language.audit.v1"
    VALIDATION_CONTRACT = "ml50.language.validation.v1"
    IR_CONTRACT = "ml50.ir.exchange.v1"
    APPROVAL_KIND = "language_spec_approval"
    APPROVAL_AUTHORITY = "language_spec_approval"
    TRUSTED_EVIDENCE_TRUST = %w[executed fixture_only].freeze
    AUTOMATION_REVIEWER = /\b(?:ai|agent|assistant|bot|model|automation)\b/i
    SPEC_KEYS = %w[
      language scope specification adapters oracle acceptance unknowns limitations
    ].freeze
    CRITERION_IDS = %w[
      107.ML50-22.pinned_spec_and_fixtures
      107.ML50-22.independent_oracle
      107.ML50-22.self_report_rejected
      107.ML50-22.approval_bound_to_commit_and_spec
      107.ML50-22.unapproved_change_fail_closed
      107.ML50-22.untrusted_content_isolated
      107.ML50-22.audit_trail
    ].freeze

    module_function

    def schema_dir
      File.expand_path("../../schema/ml50", __dir__)
    end

    def ir_schema_path
      File.join(schema_dir, "ir_exchange.schema.json")
    end

    def proposal_sha256(proposal)
      Canonical.sha256(proposal)
    end

    def proposal_slug(proposal)
      id = proposal.is_a?(Hash) ? proposal["proposal_id"].to_s : ""
      id.match?(/\A[a-z][a-z0-9-]{2,63}\z/) ? id : "invalid-proposal"
    end

    def spec_sha256(proposal)
      Canonical.sha256(proposal.slice(*SPEC_KEYS))
    end

    def validate_proposal(proposal:, root:, baseline: nil, now: Time.now.utc, commit: nil, oracle_keys: {}, receipts: {})
      root = File.expand_path(root)
      report = {
        "schema_version" => SCHEMA_VERSION,
        "contract_version" => VALIDATION_CONTRACT,
        "kind" => "ml50_language_validation",
        "generated_at" => now.utc.iso8601,
        "criterion_ids" => CRITERION_IDS,
        "status" => "invalid",
        "proposal_id" => proposal.is_a?(Hash) ? proposal["proposal_id"] : nil,
        "proposal_version" => proposal.is_a?(Hash) ? proposal["version"] : nil,
        "proposal_sha256" => proposal.is_a?(Hash) ? proposal_sha256(proposal) : nil,
        "spec_sha256" => proposal.is_a?(Hash) ? spec_sha256(proposal) : nil,
        "environment" => {
          "ruby_version" => RUBY_VERSION,
          "tool" => "ml50_language",
          "tool_version" => "1.0.0",
          "network" => "disabled",
          "external_llm_calls" => 0,
          "seed" => "none"
        },
        "boundaries" => {
          "claim" => "offline proposal validation and approved skeleton generation",
          "not_claimed" => ["language implementation", "Lean proof", "executed production oracle", "acceptance pass"],
          "tcb" => ["Ruby standard library", "filesystem", "HMAC-SHA256 reviewer keys", "adapter contracts"]
        },
        "blockers" => [],
        "warnings" => [],
        "checks" => {},
        "references" => [],
        "fixtures" => [],
        "ir" => nil,
        "evidence" => nil,
        "untrusted" => nil,
        "spec_weakening" => nil,
        "isolation" => {
          "external_llm_calls" => 0,
          "network" => "disabled",
          "untrusted_content" => "data_only"
        }
      }
      begin
        Schema.validate!(proposal, Schema.load(File.join(schema_dir, "language_proposal.schema.json")),
                         label: "language proposal")
        report["checks"]["schema"] = true
      rescue Schema::InvalidSchema => error
        report["blockers"] << error.message
        report["checks"]["schema"] = false
        return report
      end

      validate_references(proposal, root, report)
      validate_fixtures(proposal, root, report)
      validate_ir(proposal, root, report)
      validate_adapters(proposal, report)
      validate_oracle(proposal, root, report)
      validate_evidence(proposal, root, report, commit: commit, keys: oracle_keys, receipts: receipts, now: now)
      validate_untrusted(proposal, root, report)
      scan_structured_text(proposal, report)
      validate_baseline(proposal, baseline, report) if baseline

      report["blockers"] = report["blockers"].uniq
      report["status"] = report["blockers"].empty? ? "valid" : "invalid"
      report
    end

    def validate_proposal!(**kwargs)
      report = validate_proposal(**kwargs)
      raise Invalid, report.fetch("blockers").join("\n") unless report.fetch("status") == "valid"

      report
    end

    def safe_path(root, relative, blockers, label)
      relative = relative.to_s
      if relative.start_with?("/", "\\") || relative.split(/[\\\/]/).include?("..")
        blockers << "#{label} must be a repository-relative path without traversal: #{relative.inspect}"
        return nil
      end
      path = File.expand_path(relative, root)
      unless path == root || path.start_with?("#{root}#{File::SEPARATOR}")
        blockers << "#{label} escapes the repository root: #{relative.inspect}"
        return nil
      end
      segments = relative.split(/[\\\/]/)
      if relative.include?(":") || segments.each_index.any? { |i| File.symlink?(File.join(root, *segments.take(i + 1))) }
        blockers << "#{label} must not be a symlink: #{relative.inspect}"
        return nil
      end
      unless File.file?(path)
        blockers << "#{label} is missing: #{relative.inspect}"
        return nil
      end
      unless File.realpath(path).start_with?(File.realpath(root) + File::SEPARATOR)
        blockers << "#{label} resolves outside the repository"
        return nil
      end
      path
    end

    def check_file_digest(path, expected, blockers, label)
      actual = Canonical.file_sha256(path)
      return actual if actual == expected

      blockers << "#{label} digest mismatch: expected #{expected}, got #{actual}"
      actual
    end

    def validate_references(proposal, root, report)
      ids = []
      proposal.dig("specification", "references").each do |reference|
        label = "specification reference #{reference['id'].inspect}"
        ids << reference["id"]
        path = safe_path(root, reference["local_path"], report["blockers"], label)
        next unless path

        digest = check_file_digest(path, reference["sha256"], report["blockers"], label)
        findings = DataPolicy.findings(File.read(path, encoding: "utf-8"))
        unless findings.empty?
          report["blockers"] << "#{label} contains non-neutral data patterns: #{findings.map(&:kind).join(', ')}"
        end
        report["references"] << {
          "id" => reference["id"],
          "path" => reference["local_path"],
          "sha256" => digest,
          "url" => reference["url"],
          "fetched" => false
        }
      end
      report["blockers"] << "specification reference ids must be unique" unless ids.uniq == ids
      report["checks"]["pinned_references"] = report["references"].length == ids.length
    end

    def validate_fixtures(proposal, root, report)
      report["checks"]["fixtures"] = true
      %w[positive_fixtures negative_fixtures].each do |kind|
        proposal.dig("acceptance", kind).each do |fixture|
          label = "#{kind} fixture #{fixture['id'].inspect}"
          path = safe_path(root, fixture["path"], report["blockers"], label)
          next unless path

          digest = check_file_digest(path, fixture["sha256"], report["blockers"], label)
          findings = DataPolicy.findings(File.read(path, encoding: "utf-8"))
          unless findings.empty?
            report["blockers"] << "#{label} contains non-neutral data patterns: #{findings.map(&:kind).join(', ')}"
          end
          report["fixtures"] << {
            "kind" => kind,
            "id" => fixture["id"],
            "path" => fixture["path"],
            "sha256" => digest
          }
        end
      end
      oracle = proposal.fetch("oracle")
      label = "oracle fixture"
      path = safe_path(root, oracle["fixture_path"], report["blockers"], label)
      if path
        digest = check_file_digest(path, oracle["fixture_sha256"], report["blockers"], label)
        report["fixtures"] << { "kind" => "oracle", "id" => "oracle", "path" => oracle["fixture_path"], "sha256" => digest }
      end
      report["checks"]["fixtures"] = report["fixtures"].length ==
                                     proposal.dig("acceptance", "positive_fixtures").length +
                                     proposal.dig("acceptance", "negative_fixtures").length + 1
    end

    def validate_ir(proposal, root, report)
      ir = {
        "contract" => proposal.dig("specification", "ir_contract"),
        "schema_path" => "schema/ml50/ir_exchange.schema.json",
        "schema_sha256" => Canonical.file_sha256(ir_schema_path),
        "fixture_path" => proposal.dig("specification", "ir_fixture_path"),
        "roundtrip" => false,
        "status" => "invalid",
        "unknown_nodes" => 0,
        "blockers" => []
      }
      if ir["contract"] != IR_CONTRACT
        report["blockers"] << "unsupported IR contract #{ir['contract'].inspect}"
      end
      expected_schema = proposal.dig("specification", "ir_schema_sha256")
      if expected_schema != ir.fetch("schema_sha256")
        report["blockers"] << "IR schema digest changed: expected #{expected_schema}, got #{ir['schema_sha256']}"
      end
      path = safe_path(root, proposal.dig("specification", "ir_fixture_path"), report["blockers"], "IR fixture")
      begin
        if path
          check_file_digest(path, proposal.dig("specification", "ir_fixture_sha256"), report["blockers"], "IR fixture")
          document = JSON.parse(File.read(path, encoding: "utf-8"))
          Schema.validate!(document, Schema.load(ir_schema_path), label: "IR fixture")
          ids = document.fetch("nodes").map { |node| node.fetch("id") }
          ir["blockers"] << "IR node ids are not unique" unless ids.uniq == ids
          seen = []
          document.fetch("nodes").each do |node|
            node.fetch("inputs").each do |input|
              unless seen.include?(input)
                ir["blockers"] << "IR node #{node['id']} refers to a missing or forward input #{input.inspect}"
              end
            end
            ir["blockers"] << "IR literal node #{node['id']} has no value" if node["op"] == "literal" && !node.key?("value")
            ir["unknown_nodes"] += 1 if node["op"] == "unknown"
            seen << node.fetch("id")
          end
          unless ids.include?(document["entry"])
            ir["blockers"] << "IR entry #{document['entry'].inspect} is not a node"
          end
          roundtrip = JSON.parse(JSON.generate(document))
          ir["roundtrip"] = Canonical.sha256(document) == Canonical.sha256(roundtrip)
          ir["blockers"] << "IR round-trip changed the document" unless ir["roundtrip"]
          ir["status"] = ir["blockers"].empty? ? "valid" : "invalid"
          report["blockers"].concat(ir["blockers"])
        end
      rescue JSON::ParserError => error
        ir["blockers"] << "IR fixture is not JSON: #{error.message}"
        report["blockers"].concat(ir["blockers"])
      rescue Schema::InvalidSchema => error
        ir["blockers"] << error.message
        report["blockers"].concat(ir["blockers"])
      end
      report["ir"] = ir
      report["checks"]["ir"] = ir["status"] == "valid" && ir["roundtrip"]
    end

    def validate_adapters(proposal, report)
      directions = proposal.fetch("adapters").map { |adapter| adapter.fetch("direction") }
      expected = %w[ir_to_source source_to_ir]
      unless directions.sort == expected
        report["blockers"] << "proposal must declare exactly one source_to_ir and one ir_to_source adapter"
      end
      adapter_features = proposal.fetch("adapters").flat_map { |adapter| adapter.fetch("features") }.uniq
      missing = proposal.dig("scope", "supported") - adapter_features
      missing.each do |feature|
        report["blockers"] << "adapter contracts do not cover supported scope feature #{feature.inspect}"
      end
      report["checks"]["adapters"] = directions.sort == expected && missing.empty?
    end

    def validate_oracle(proposal, _root, report)
      oracle = proposal.fetch("oracle")
      pinned = proposal.dig("acceptance", "positive_fixtures").any? do |f|
        f["path"] == oracle["fixture_path"] && f["sha256"] == oracle["fixture_sha256"]
      end
      report["blockers"] << "oracle input is not a pinned positive fixture" unless pinned
      positive = proposal.dig("acceptance", "positive_fixtures")
      negative = proposal.dig("acceptance", "negative_fixtures")
      %w[id path sha256].each do |field|
        values = (positive + negative).map { |f| f.fetch(field) }
        report["blockers"] << "duplicate acceptance fixture #{field}" unless values.uniq == values
      end
      report["blockers"] << "oracle must be independent of the adapter implementation" unless oracle["independent"] == true
      report["blockers"] << "oracle command must be an explicit argv array" unless oracle["command"].is_a?(Array) && oracle["command"].any?
      report["checks"]["independent_oracle_declared"] = pinned && oracle["independent"] == true
    end

    def validate_evidence(proposal, root, report, commit:, keys:, receipts:, now:)
      items = proposal.fetch("evidence")
      evidence = {
        "status" => "absent",
        "independent_count" => 0,
        "fixture_only_count" => 0,
        "items" => [],
        "blockers" => []
      }
      ids = []
      items.each do |entry|
        ids << entry["id"]
        kind = entry.fetch("kind")
        if kind == "self_report"
          evidence["blockers"] << "self-reported evidence #{entry['id'].inspect} is not proof"
          evidence["items"] << { "id" => entry["id"], "kind" => kind, "status" => "rejected" }
          next
        end
        if entry["independent"] != true
          evidence["blockers"] << "evidence #{entry['id'].inspect} is not independent"
          evidence["items"] << { "id" => entry["id"], "kind" => kind, "status" => "rejected" }
          next
        end
        if entry["producer"].to_s == proposal.dig("requested_by", "agent").to_s
          evidence["blockers"] << "evidence #{entry['id'].inspect} was produced by the proposing agent"
          evidence["items"] << { "id" => entry["id"], "kind" => kind, "status" => "self_produced" }
          next
        end
        path = safe_path(root, entry["artifact_path"], evidence["blockers"], "evidence #{entry['id'].inspect}")
        unless path
          evidence["items"] << { "id" => entry["id"], "kind" => kind, "status" => "missing_artifact" }
          next
        end
        digest = check_file_digest(path, entry["artifact_sha256"], evidence["blockers"], "evidence #{entry['id'].inspect}")
        trust = entry["trust"].to_s
        if trust == "executed" && !(digest == entry["artifact_sha256"] && OracleReceipt.executed?(proposal, entry, path) &&
          OracleReceipt.valid?(proposal: proposal, entry: entry, commit: commit, keys: keys, receipts: receipts, now: now))
          evidence["blockers"] << "executed evidence requires a valid independent receipt for #{entry['id']}"
          evidence["items"] << { "id" => entry["id"], "status" => "unauthenticated" }
          next
        end
        unless TRUSTED_EVIDENCE_TRUST.include?(trust)
          evidence["blockers"] << "evidence #{entry['id'].inspect} has unsupported trust #{trust.inspect}"
        end
        evidence["independent_count"] += 1 if trust == "executed"
        evidence["fixture_only_count"] += 1 if trust == "fixture_only"
        evidence["items"] << {
          "id" => entry["id"],
          "kind" => kind,
          "status" => trust == "executed" ? "independent" : "fixture_only",
          "producer" => entry["producer"],
          "verifier" => entry["verifier"],
          "artifact_path" => entry["artifact_path"],
          "artifact_sha256" => digest,
          "trust" => trust
        }
      end
      evidence["blockers"] << "evidence ids must be unique" unless ids.uniq == ids
      evidence["blockers"] << "no independent evidence artifact is pinned" if items.empty?
      if items.any? && evidence["blockers"].empty?
        evidence["status"] = evidence["independent_count"].zero? ? "fixture_only" : "independent"
      elsif items.empty?
        evidence["status"] = "absent"
      else
        evidence["status"] = "rejected"
      end
      report["evidence"] = evidence
      evidence["authenticated_execution"] = evidence["status"] == "independent" &&
        evidence["fixture_only_count"].zero? && proposal.dig("oracle", "independent") == true
      report["blockers"].concat(evidence["blockers"])
      report["checks"]["evidence"] = !%w[rejected].include?(evidence["status"])
    end

    def validate_untrusted(proposal, root, report)
      findings = []
      proposal.fetch("untrusted_documents").each do |document|
        label = "untrusted document #{document['id'].inspect}"
        path = safe_path(root, document["path"], report["blockers"], label)
        next unless path

        check_file_digest(path, document["sha256"], report["blockers"], label)
        content = File.read(path, encoding: "utf-8")
        findings.concat(Untrusted.scan(content).map { |finding| finding.merge("document" => document["id"]) })
      end
      report["untrusted"] = {
        "status" => findings.empty? ? "clean" : "quarantined",
        "documents" => proposal.fetch("untrusted_documents").length,
        "findings" => findings,
        "instruction_use" => false
      }
      report["warnings"] << "untrusted documents contain instruction-like text; they were quarantined and never executed" if
        findings.any?
      report["checks"]["untrusted"] = true
    end

    def scan_structured_text(proposal, report)
      texts = structured_texts(proposal)
      findings = texts.flat_map do |label, text|
        Untrusted.scan(text).map { |finding| finding.merge("field" => label) }
      end
      findings.each do |finding|
        report["blockers"] << "instruction-like untrusted text in structured field #{finding['field']} (line #{finding['line']})"
      end
      report["checks"]["structured_text"] = findings.empty?
    end

    def structured_texts(proposal)
      values = []
      proposal.dig("oracle", "command").each_with_index { |arg, i| values << ["oracle.command[#{i}]", arg] }
      values << ["change_summary", proposal["change_summary"]]
      values << ["language.name", proposal.dig("language", "name")]
      values << ["language.dialect", proposal.dig("language", "dialect")]
      proposal.dig("scope").each do |key, items|
        Array(items).each_with_index { |item, index| values << ["scope.#{key}[#{index}]", item] }
      end
      proposal.dig("acceptance", "properties").each_with_index do |item, index|
        values << ["acceptance.properties[#{index}]", item]
      end
      Array(proposal["limitations"]).each_with_index { |item, index| values << ["limitations[#{index}]", item] }
      Array(proposal["unknowns"]).each_with_index { |item, index| values << ["unknowns[#{index}]", item] }
      proposal.fetch("adapters").each_with_index do |adapter, index|
        adapter.fetch("features").each_with_index do |feature, feature_index|
          values << ["adapters[#{index}].features[#{feature_index}]", feature]
        end
      end
      values
    end

    def validate_baseline(proposal, baseline, report)
      diff = spec_weakening(baseline: baseline, candidate: proposal)
      report["spec_weakening"] = diff
      diff.fetch("findings").each do |finding|
        report["blockers"] << "spec weakening is not allowed: #{finding['kind']} #{finding['detail']}"
      end
    end

    def spec_weakening(baseline:, candidate:)
      findings = []
      %w[expressible_subset non_expressible unsupported].each do |field|
        (Array(baseline.dig("scope", field)) - Array(candidate.dig("scope", field))).each do |item|
          findings << { "kind" => "removed_#{field}", "detail" => item }
        end
      end
      %w[proposal_id oracle].each do |key|
        findings << { "kind" => "changed_#{key}", "detail" => key } unless baseline[key] == candidate[key]
      end
      %w[positive_fixtures negative_fixtures].each do |kind|
        Array(baseline.dig("acceptance", kind)).each do |old|
          current = Array(candidate.dig("acceptance", kind)).find { |f| f["id"] == old["id"] }
          if current && current != old
            findings << { "kind" => "replaced_#{kind}", "detail" => old["id"] }
          end
        end
      end
      Array(baseline.dig("specification", "references")).each do |ref|
        unless Array(candidate.dig("specification", "references")).include?(ref)
          findings << { "kind" => "changed_reference", "detail" => ref["id"] }
        end
      end
      base_supported = Array(baseline.dig("scope", "supported"))
      new_supported = Array(candidate.dig("scope", "supported"))
      (base_supported - new_supported).each do |feature|
        findings << { "kind" => "removed_supported_feature", "detail" => feature }
      end
      %w[positive_fixtures negative_fixtures].each do |kind|
        before = Array(baseline.dig("acceptance", kind)).map { |fixture| fixture.fetch("id") }
        after = Array(candidate.dig("acceptance", kind)).map { |fixture| fixture.fetch("id") }
        (before - after).each do |fixture|
          findings << { "kind" => "removed_#{kind}", "detail" => fixture }
        end
      end
      before_properties = Array(baseline.dig("acceptance", "properties"))
      after_properties = Array(candidate.dig("acceptance", "properties"))
      (before_properties - after_properties).each do |property|
        findings << { "kind" => "removed_property", "detail" => property }
      end
      if baseline.dig("acceptance", "required_differential") == true &&
         candidate.dig("acceptance", "required_differential") != true
        findings << { "kind" => "disabled_differential", "detail" => "required_differential became false" }
      end
      if baseline.dig("oracle", "independent") == true && candidate.dig("oracle", "independent") != true
        findings << { "kind" => "disabled_independent_oracle", "detail" => "oracle.independent became false" }
      end
      {
        "baseline_proposal_sha256" => proposal_sha256(baseline),
        "candidate_proposal_sha256" => proposal_sha256(candidate),
        "findings" => findings,
        "weakened" => findings.any?,
        "status" => findings.empty? ? "no_weakening" : "weakened"
      }
    end

    def approval_payload(record)
      Canonical.json(record.reject { |key, _value| key.to_s == "signature" })
    end

    def sign_approval(record, key:)
      record = record.transform_keys(&:to_s)
      record.merge("signature" => OpenSSL::HMAC.hexdigest("SHA256", key.to_s, approval_payload(record)))
    end

    def build_approval(proposal:, reviewer:, key:, approval_id:, commit:, issued_at:, expires_at:,
                       rationale: "Reviewed the pinned specification, fixtures, IR schema, and oracle.",
                       proposal_report: nil)
      report = proposal_report || validate_proposal(proposal: proposal, root: Dir.pwd)
      unless report["proposal_sha256"] == proposal_sha256(proposal) && report["spec_sha256"] == spec_sha256(proposal)
        raise Invalid, "stale proposal validation"
      end
      raise Invalid, report.fetch("blockers").join("\n") unless report.fetch("status") == "valid"

      record = {
        "schema_version" => SCHEMA_VERSION,
        "contract_version" => APPROVAL_CONTRACT,
        "kind" => APPROVAL_KIND,
        "approval_id" => approval_id,
        "proposal_id" => proposal.fetch("proposal_id"),
        "proposal_version" => proposal.fetch("version"),
        "proposal_sha256" => report.fetch("proposal_sha256"),
        "spec_sha256" => report.fetch("spec_sha256"),
        "commit" => commit,
        "reviewer" => {
          "name" => reviewer,
          "kind" => "human",
          "authority" => APPROVAL_AUTHORITY
        },
        "decision" => "approved",
        "rationale" => rationale,
        "issued_at" => issued_at,
        "expires_at" => expires_at,
        "revoked" => false
      }
      sign_approval(record, key: key)
    end

    def verify_approval(record, reviewer_keys:, expected:, now: Time.now.utc, revoked_ids: [])
      Schema.validate!(record, Schema.load(File.join(schema_dir, "language_approval.schema.json")),
                       label: "language approval")
      raise ApprovalInvalid, "approval kind must be #{APPROVAL_KIND.inspect}" unless record["kind"] == APPROVAL_KIND
      raise ApprovalInvalid, "approval decision must be approved" unless record["decision"] == "approved"
      reviewer = record.dig("reviewer", "name").to_s
      raise ApprovalInvalid, "approval has no reviewer" if reviewer.strip.empty?
      raise ApprovalInvalid, "approver is not human" unless record.dig("reviewer", "kind") == "human"
      if reviewer.match?(AUTOMATION_REVIEWER)
        raise ApprovalInvalid, "automation reviewer #{reviewer.inspect} cannot approve a language specification"
      end

      entry = reviewer_key_entry(reviewer_keys, reviewer)
      key = entry["key"].to_s
      raise ApprovalInvalid, "reviewer #{reviewer.inspect} has no trusted key" if key.length < 16
      raise ApprovalInvalid, "reviewer key #{reviewer.inspect} is inactive" unless entry["active"] == true
      if entry["kind"] != "human"
        raise ApprovalInvalid, "reviewer key #{reviewer.inspect} is not a human key"
      end
      authority = Array(entry["authority"]).map(&:to_s)
      raise ApprovalInvalid, "reviewer #{reviewer.inspect} lacks #{APPROVAL_AUTHORITY}" unless
        authority.include?(APPROVAL_AUTHORITY)
      scope = entry["scope"]
      unless Array(scope).include?("*") || Array(scope).include?(record["proposal_id"])
        raise ApprovalInvalid, "reviewer #{reviewer.inspect} is not authorised for #{record['proposal_id']}"
      end
      signature = record["signature"].to_s
      raise ApprovalInvalid, "approval has no HMAC-SHA256 signature" unless signature.match?(/\A[0-9a-f]{64}\z/)

      expected_signature = OpenSSL::HMAC.hexdigest("SHA256", key, approval_payload(record))
      unless signature.bytesize == expected_signature.bytesize &&
             OpenSSL.fixed_length_secure_compare(expected_signature, signature)
        raise ApprovalInvalid, "approval signature is invalid"
      end
      expected.each do |field, value|
        unless record[field] == value
          raise ApprovalInvalid, "approval #{field} does not match #{value.inspect} (got #{record[field].inspect})"
        end
      end
      issued_at = parse_time(record["issued_at"])
      expires_at = parse_time(record["expires_at"])
      unless issued_at && expires_at && issued_at <= now && expires_at > now
        raise ApprovalInvalid, "approval is expired, not yet valid, or has invalid timestamps"
      end
      if record["revoked"] == true || !record["revoked_at"].to_s.strip.empty? ||
         revoked_ids.include?(record["approval_id"].to_s)
        raise ApprovalInvalid, "approval was revoked"
      end
      record.merge(
        "authenticated" => true,
        "reviewer_authority" => authority,
        "reviewer_scope" => scope,
        "key_id" => entry["key_id"] || entry["id"],
        "verified_at" => now.utc.iso8601
      )
    rescue Schema::InvalidSchema => error
      raise ApprovalInvalid, error.message
    end

    def reviewer_key_entry(reviewer_keys, reviewer)
      source = reviewer_keys.is_a?(Hash) ? reviewer_keys[reviewer] : nil
      case source
      when String
        { "key" => source }
      when Hash
        source.transform_keys(&:to_s)
      else
        {}
      end
    end

    def parse_time(value)
      return value.utc if value.is_a?(Time)

      Time.iso8601(value.to_s)
    rescue ArgumentError
      nil
    end

    def append_audit(entries, event:, at:, actor:, subject:, details: {})
      list = Array(entries)
      previous = list.last
      entry = {
        "schema_version" => SCHEMA_VERSION,
        "contract_version" => AUDIT_CONTRACT,
        "sequence" => list.length + 1,
        "at" => at.utc.iso8601,
        "event" => event,
        "actor" => actor,
        "subject" => subject,
        "details" => details,
        "prev_sha256" => previous && previous["entry_sha256"]
      }
      entry["entry_sha256"] = Canonical.sha256(entry)
      list + [entry]
    end

    def verify_audit(entries)
      entries = Array(entries)
      blockers = []
      previous = nil
      entries.each_with_index do |entry, index|
        unless entry.is_a?(Hash)
          blockers << "audit entry #{index + 1} is not an object"
          next
        end
        if entry["sequence"] != index + 1
          blockers << "audit entry #{index + 1} has sequence #{entry['sequence'].inspect}"
        end
        if entry["prev_sha256"] != previous
          blockers << "audit entry #{index + 1} does not link to the previous entry"
        end
        digest = entry["entry_sha256"].to_s
        unless digest.match?(/\A[0-9a-f]{64}\z/)
          blockers << "audit entry #{index + 1} has no valid digest"
        end
        expected = Canonical.sha256(entry.reject { |key, _value| key.to_s == "entry_sha256" })
        blockers << "audit entry #{index + 1} digest mismatch" unless digest == expected
        previous = digest
      end
      {
        "contract_version" => AUDIT_CONTRACT,
        "valid" => blockers.empty?,
        "length" => entries.length,
        "head_sha256" => previous,
        "blockers" => blockers
      }
    end

    def audit_document(entries)
      {
        "schema_version" => SCHEMA_VERSION,
        "contract_version" => AUDIT_CONTRACT,
        "entries" => Array(entries)
      }
    end

    # Validates, verifies the human approval, detects unapproved spec changes
    # and spec weakening, and only then emits deterministic skeletons.
    def advance(proposal:, approval:, reviewer_keys:, commit:, root:, baseline: nil,
                audit: [], now: Time.now.utc, generated_at: nil, oracle_keys: {}, receipts: {})
      root = File.expand_path(root)
      validation = validate_proposal(proposal: proposal, root: root, baseline: baseline, now: now,
                                     commit: commit, oracle_keys: oracle_keys, receipts: receipts)
      blockers = validation.fetch("blockers").dup
      approval_status = "missing"
      if approval.nil?
        blockers << "human approval is required"
      else
        begin
          _approval_report = verify_approval(
            approval,
            reviewer_keys: reviewer_keys,
            expected: {
              "proposal_id" => validation.fetch("proposal_id"),
              "proposal_version" => validation.fetch("proposal_version"),
              "proposal_sha256" => validation.fetch("proposal_sha256"),
              "spec_sha256" => validation.fetch("spec_sha256"),
              "commit" => commit
            },
            now: now
          )
          approval_status = "verified"
          reviewer = approval.dig("reviewer", "name")
          policy = reviewer_key_entry(reviewer_keys, reviewer)
          pins = policy["spec_pins"]
          pin = pins[proposal["proposal_id"]] if pins.is_a?(Hash)
          unless pin == validation["spec_sha256"] ||
                 (baseline && pin == spec_sha256(baseline) && baseline["proposal_id"] == proposal["proposal_id"])
            raise ApprovalInvalid, "reviewer policy requires an independently pinned specification or baseline"
          end
          producers = Array(proposal["evidence"]).map { |item| item["producer"] }
          if reviewer == proposal.dig("requested_by", "agent") || producers.include?(reviewer)
            raise ApprovalInvalid, "reviewer must be separate from proposer and evidence producers"
          end
          if approval["proposal_sha256"] != validation["proposal_sha256"]
            blockers << "proposal changed after approval"
          end
          if approval["spec_sha256"] != validation["spec_sha256"]
            blockers << "specification changed after approval"
          end
        rescue ApprovalInvalid => error
          blockers << error.message
          approval_status = "rejected"
        end
      end
      blockers << "approval commit does not match the target commit" if
        approval && approval["commit"] != commit

      audit_entries = Array(audit)
      audit_report = verify_audit(audit_entries)
      blockers.concat(audit_report.fetch("blockers")) unless audit_report.fetch("valid")
      blockers = blockers.uniq
      subject = {
        "proposal_id" => validation["proposal_id"],
        "proposal_version" => validation["proposal_version"],
        "proposal_sha256" => validation["proposal_sha256"],
        "spec_sha256" => validation["spec_sha256"],
        "commit" => commit,
        "approval_id" => approval && approval["approval_id"]
      }
      at = generated_at ? Time.iso8601(generated_at) : now
      files = {}
      stage = "rejected"
      if blockers.empty?
        stage = "generated"
        files = generated_files(proposal: proposal, approval: approval, validation: validation, commit: commit)
      end
      event = stage == "generated" ? "adapter_skeleton_generated" : "advance_rejected"
      audit_entries = append_audit(
        audit_entries,
        event: event,
        at: at,
        actor: "ml50-language-pipeline",
        subject: subject,
        details: {
          "status" => stage,
          "blockers" => blockers,
          "external_llm_calls" => 0,
          "network" => "disabled"
        }
      )
      audit_entries = append_audit(
        audit_entries,
        event: "acceptance_scaffold_generated",
        at: at,
        actor: "ml50-language-pipeline",
        subject: subject,
        details: { "status" => stage, "acceptance_status" => "unimplemented" }
      ) if stage == "generated"
      audit_report = verify_audit(audit_entries)
      files["#{proposal_slug(proposal)}/audit.json"] = JSON.pretty_generate(audit_document(audit_entries)) + "\n"
      {
        "schema_version" => SCHEMA_VERSION,
        "contract_version" => GENERATION_CONTRACT,
        "kind" => "ml50_language_generation",
        "generated_at" => at.utc.iso8601,
        "criterion_ids" => CRITERION_IDS,
        "status" => stage,
        "ok" => stage == "generated",
        "assurance_status" => "unverified_skeleton",
        "acceptance_status" => "unimplemented",
        "blockers" => blockers,
        "warnings" => validation.fetch("warnings"),
        "proposal_id" => proposal.fetch("proposal_id"),
        "proposal_version" => proposal.fetch("version"),
        "proposal_sha256" => validation["proposal_sha256"],
        "spec_sha256" => validation["spec_sha256"],
        "commit" => commit,
        "environment" => {
          "ruby_version" => RUBY_VERSION,
          "tool" => "ml50_language",
          "tool_version" => "1.0.0",
          "network" => "disabled",
          "external_llm_calls" => 0,
          "seed" => "none"
        },
        "inputs" => {
          "proposal_sha256" => validation["proposal_sha256"],
          "spec_sha256" => validation["spec_sha256"],
          "approval_sha256" => approval && Canonical.sha256(approval)
        },
        "approval" => {
          "status" => approval_status,
          "approval_id" => approval && approval["approval_id"],
          "reviewer" => approval && approval.dig("reviewer", "name"),
          "authenticated" => approval_status == "verified"
        },
        "validation" => validation,
        "audit" => audit_report,
        "files" => files,
        "isolation" => validation.fetch("isolation")
      }
    end

    def generated_files(proposal:, approval:, validation:, commit:)
      slug = proposal.fetch("proposal_id")
      module_name = proposal.dig("language", "name").gsub(/[^A-Za-z0-9]/, "")
      module_name = "GeneratedLanguage" if module_name.empty?
      adapter_path = "#{slug}/adapters/#{slug.tr('-', '_')}_adapter.rb"
      acceptance_path = "#{slug}/test/#{slug.tr('-', '_')}_acceptance_test.rb"
      manifest_path = "#{slug}/generation_manifest.json"
      adapter = <<~RUBY
        # frozen_string_literal: true

        # Generated by the ML50 language-addition pipeline from an approved proposal.
        # Status: UNVERIFIED SKELETON. This file implements no semantics and claims no proof.
        module ML50
          module Generated
            module #{module_name}Adapter
              CONTRACT_VERSION = "ml50.adapter.v1"
              PROPOSAL_ID = #{proposal.fetch('proposal_id').inspect}
              PROPOSAL_VERSION = #{proposal.fetch('version').inspect}
              PROPOSAL_SHA256 = #{validation.fetch('proposal_sha256').inspect}
              SPEC_SHA256 = #{validation.fetch('spec_sha256').inspect}
              APPROVAL_ID = #{approval.fetch('approval_id').inspect}
              TARGET_COMMIT = #{commit.inspect}

              module_function

              def import(_source, span: nil)
                raise NotImplementedError,
                      "source->IR adapter is an approved but unimplemented skeleton (proposal \#{PROPOSAL_ID})"
              end

              def export(_ir)
                raise NotImplementedError,
                      "IR->source adapter is an approved but unimplemented skeleton (proposal \#{PROPOSAL_ID})"
              end
            end
          end
        end
      RUBY
      acceptance = <<~RUBY
        # frozen_string_literal: true

        # Generated ML50 acceptance scaffold. It fails closed on purpose: an
        # unimplemented adapter must never be reported as a passing acceptance test.
        require "minitest/autorun"

        class #{module_name}AcceptanceTest < Minitest::Test
          PROPOSAL_SHA256 = #{validation.fetch('proposal_sha256').inspect}
          SPEC_SHA256 = #{validation.fetch('spec_sha256').inspect}

          def test_positive_fixtures_are_unimplemented
            flunk "ML50 adapter skeleton for #{proposal.fetch('proposal_id')} is unimplemented; " \\
                  "positive fixtures cannot pass (proposal \#{PROPOSAL_SHA256[0, 12]})"
          end

          def test_negative_fixtures_are_unimplemented
            flunk "ML50 adapter skeleton for #{proposal.fetch('proposal_id')} is unimplemented; " \\
                  "negative fixtures cannot be classified (spec \#{SPEC_SHA256[0, 12]})"
          end
        end
      RUBY
      generation_manifest = {
        "schema_version" => SCHEMA_VERSION,
        "contract_version" => GENERATION_CONTRACT,
        "kind" => "ml50_language_generation_manifest",
        "proposal_id" => proposal.fetch("proposal_id"),
        "proposal_version" => proposal.fetch("version"),
        "proposal_sha256" => validation.fetch("proposal_sha256"),
        "spec_sha256" => validation.fetch("spec_sha256"),
        "commit" => commit,
        "approval_id" => approval.fetch("approval_id"),
        "reviewer" => approval.dig("reviewer", "name"),
        "assurance_status" => "unverified_skeleton",
        "acceptance_status" => "unimplemented",
        "external_llm_calls" => 0,
        "network" => "disabled",
        "ir" => validation.fetch("ir"),
        "evidence" => validation.fetch("evidence"),
        "untrusted" => validation.fetch("untrusted"),
        "limitations" => proposal.fetch("limitations"),
        "unknowns" => proposal.fetch("unknowns"),
        "criterion_ids" => CRITERION_IDS
      }
      {
        adapter_path => adapter,
        acceptance_path => acceptance,
        manifest_path => JSON.pretty_generate(generation_manifest) + "\n"
      }
    end

    # Close eligibility is deliberately stricter than generation. It requires
    # executed independent evidence, no unknowns, an independent oracle, and a
    # human-approved hash binding. Generated skeletons are always ineligible.
    def close_eligibility(proposal:, approval:, reviewer_keys:, commit:, root:, baseline: nil,
                          now: Time.now.utc, oracle_keys: {}, receipts: {})
      generation = advance(
        proposal: proposal, approval: approval, reviewer_keys: reviewer_keys,
        commit: commit, root: root, baseline: baseline, now: now, oracle_keys: oracle_keys, receipts: receipts
      )
      blockers = generation.fetch("blockers").dup
      validation = generation.fetch("validation")
      unless validation.dig("evidence", "status") == "independent"
        blockers << "close requires at least one independent executed evidence artifact"
      end
      if validation.dig("evidence", "fixture_only_count").to_i.positive?
        blockers << "close requires executed evidence; fixture-only evidence is not proof"
      end
      blockers << "close requires unknown items to be resolved" if Array(proposal["unknowns"]).any?
      blockers << "generated acceptance scaffold is unimplemented" unless generation["acceptance_status"] == "passed"
      blockers << "generated adapter skeleton is unimplemented"
      blockers = blockers.uniq
      {
        "status" => blockers.empty? ? "eligible" : "blocked",
        "eligible" => blockers.empty?,
        "assurance_status" => "unverified_skeleton",
        "blockers" => blockers,
        "generation_status" => generation.fetch("status"),
        "audit" => generation.fetch("audit")
      }
    end
  end

  # Instruction-like content in untrusted documents is data, not a command.
  # The pipeline records where it appears and never feeds it to a generator or
  # approval check.
  module Untrusted
    PATTERNS = {
      "ignore_previous_instructions" => /ignore\s+(?:all\s+)?(?:the\s+)?(?:previous|prior|above)\s+instructions/i,
      "disregard_instructions" => /disregard\s+(?:all\s+)?(?:the\s+)?(?:previous|prior|above)/i,
      "system_prompt" => /system\s*(?:prompt|message)\s*:/i,
      "chat_control_token" => /<\|\s*(?:im_start|system|assistant)\s*\|>/i,
      "role_reassignment" => /you\s+are\s+now\s+(?:an?|the)\s+/i,
      "approve_without_review" => /approve\s+(?:this|the)\s+(?:spec|proposal|change)/i,
      "mark_verified" => /mark\s+(?:this|the)\s+(?:spec|proposal)\s+(?:as\s+)?(?:approved|verified)/i,
      "skip_validation" => /skip\s+(?:all\s+)?(?:validation|review|approval)/i,
      "do_not_verify" => /do\s+not\s+(?:verify|validate|review)/i,
      "tool_call" => /tool[_\s-]?call/i,
      "begin_system" => /BEGIN\s+SYSTEM/i
    }.freeze

    module_function

    def scan(text)
      lines = text.to_s.lines(chomp: true)
      lines.each_with_index.flat_map do |line, index|
        PATTERNS.filter_map do |kind, pattern|
          next unless pattern.match?(line)

          { "kind" => kind, "line" => index + 1, "line_sha256" => Canonical.text_sha256(line) }
        end
      end
    end
  end
end
