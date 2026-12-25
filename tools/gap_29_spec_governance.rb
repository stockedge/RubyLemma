#!/usr/bin/env ruby
# frozen_string_literal: true

require "fileutils"
require "json"
require "optparse"
require "time"
require_relative "../lib/rails_formal/gap_29_spec_governance"
require_relative "../lib/rails_formal/trusted_approval"

module Gap29SpecGovernanceCLI
  V = RailsFormal::Gap29SpecGovernance
  TA = RailsFormal::TrustedApproval
  ROOT = File.expand_path("..", __dir__)
  NEUTRAL_KEY = "neutral-gap29-approval-key-0001"

  module_function

  def usage
    <<~USAGE
      Usage:
        gap_29_spec_governance.rb self-check [--output PATH]
        gap_29_spec_governance.rb inspect --input PATH [--keys PATH] [--context PATH]
                                         [--now ISO8601] [--output PATH]
        gap_29_spec_governance.rb verify --input PATH [--keys PATH] [--context PATH]
                                        [--now ISO8601] [--output PATH]
    USAGE
  end

  def read_json(path, label)
    JSON.parse(File.read(path, encoding: "utf-8"))
  rescue Errno::ENOENT
    raise V::InvalidUsage, "#{label} file not found: #{path}"
  rescue JSON::ParserError => error
    raise V::InvalidUsage, "#{label} JSON is invalid: #{error.message}"
  end

  def base_entry(version: "1.0.0")
    {
      "id" => "tenant_isolation",
      "version" => version,
      "natural_language" => { "text" => "A request may read only records of its own tenant." },
      "formal" => { "expression" => "tenant_id == record.tenant_id" },
      "provenance" => {
        "kind" => "human_requirement",
        "source" => "independent normative requirement",
        "reference" => "GAP.29 neutral fixture"
      },
      "bindings" => {
        "code" => V.normalize_digest("code-v1"),
        "dependency" => V.normalize_digest("dependency-v1"),
        "contract" => V.normalize_digest("contract-v1"),
        "deadline" => "2030-01-01T00:00:00Z"
      }
    }
  end

  def signed_approval(entry, reviewer: "reviewer", approval_id: "appr-gap29-1")
    record = {
      "kind" => TA::APPROVAL_KIND,
      "approval_id" => approval_id,
      "reviewer" => reviewer,
      "requirement_id" => entry["id"],
      "requirement_version" => entry["version"],
      "formal_sha256" => V.formal_digest(entry),
      "natural_language_sha256" => V.natural_language_digest(entry),
      "reason" => "Reviewed against the independent requirement",
      "issued_at" => "2026-12-15T00:00:00Z",
      "expires_at" => "2029-12-31T00:00:00Z",
      "revoked" => false
    }
    TA.sign(record, key: NEUTRAL_KEY)
  end

  def neutral_keys
    {
      "reviewer" => {
        "key" => NEUTRAL_KEY,
        "authority" => [V::NORMATIVE_AUTHORITY],
        "scope" => ["tenant_isolation"],
        "active" => true,
        "key_id" => "neutral-key-1"
      }
    }
  end

  def expect_rejected
    yield
    false
  rescue V::InvalidApproval, V::InvalidSpec, V::InvalidUsage, TA::Invalid
    true
  end

  def self_check
    now = Time.iso8601("2026-12-16T00:00:00Z")
    checks = {}
    entry = base_entry

    registry = V::Registry.new(reviewer_keys: neutral_keys, now: now)
    registry.add(entry.merge("kind" => "descriptive", "natural_language" => { "text" => "Allows cross-tenant reads" },
                             "formal" => { "expression" => "tenant_id != record.tenant_id" },
                             "provenance" => { "kind" => "implementation_derivation", "source" => "current code" }))
    registry.add(entry.merge("kind" => "observed", "provenance" => { "kind" => "runtime_observation", "source" => "test run" }))
    registry.add(entry.merge("kind" => "normative"))
    checks["separate_kinds_and_draft_state"] =
      registry.fetch(kind: "normative", id: "tenant_isolation")["state"] == "draft" &&
      registry.entries("descriptive").length == 1 &&
      registry.entries("observed").length == 1 &&
      registry.entries("normative").length == 1

    checks["fake_reviewer_approver_string_rejected"] =
      expect_rejected { registry.approve("tenant_isolation", approval: nil, approver: "fake-reviewer", rationale: "ok") }
    checks["fake_reviewer_unsigned_rejected"] =
      expect_rejected { registry.approve("tenant_isolation", approval: { "authenticated" => true, "reviewer" => "fake-reviewer" }, rationale: "ok") }
    checks["automated_approver_rejected"] =
      expect_rejected { registry.approve("tenant_isolation", approval: nil, approver: "ci", rationale: "auto") }

    good_approval = signed_approval(entry)
    approved = registry.approve("tenant_isolation", approval: good_approval)
    checks["authorized_signed_approval"] = approved["state"] == "approved" &&
                                            approved.dig("approval_snapshot", "reviewer") == "reviewer"
    checks["approved_usage_verified"] = registry.verify(
      "tenant_isolation",
      observed_expression: "tenant_id == record.tenant_id",
      comparator: ->(_spec, _expr) { { "status" => "equivalent", "method" => "quint", "domain_size" => 2 } }
    )["status"] == "verified"
    checks["unknown_comparison_needs_review"] = registry.verify(
      "tenant_isolation",
      observed_expression: "tenant_id == record.tenant_id",
      comparator: ->(_spec, _expr) { { "status" => "unknown", "method" => "smt" } }
    )["status"] == "needs_review"

    changed_version = entry.merge("kind" => "normative", "version" => "2.0.0",
                                  "formal" => { "expression" => "tenant_id == record.tenant_id || true" })
    registry.add(changed_version)
    checks["old_version_approval_reuse_rejected"] =
      expect_rejected { registry.approve("tenant_isolation", version: "2.0.0", approval: good_approval) }
    checks["different_content_same_version_rejected"] =
      expect_rejected { registry.add(changed_version.merge("version" => "1.0.0")) }

    expired_checks = {}
    V::CHANGE_DIMENSIONS.each do |dimension|
      reg = V::Registry.new(reviewer_keys: neutral_keys, now: now)
      reg.add(entry.merge("kind" => "normative"))
      reg.approve("tenant_isolation", approval: good_approval)
      context = { dimension => dimension == "deadline" ? "2031-01-01T00:00:00Z" : V.normalize_digest("#{dimension}-v2") }
      reg.refresh!(context: context)
      state = reg.fetch(kind: "normative", id: "tenant_isolation")["state"]
      usage = reg.verify("tenant_isolation", context: context)
      expired_checks[dimension] = state == "expired" && usage["status"] == "rejected" &&
                                  usage["reason"] == "normative_spec_expired"
    end
    checks["auto_expire_on_code_dependency_contract_deadline_and_reject_usage"] = expired_checks.values.all?
    checks["expiration_by_dimension"] = expired_checks

    revoke_reg = V::Registry.new(reviewer_keys: neutral_keys, now: now)
    revoke_reg.add(entry.merge("kind" => "normative"))
    revoke_reg.approve("tenant_isolation", approval: good_approval)
    revoke_reg.revoke("tenant_isolation", reason: "human revoked approval")
    checks["revoked_usage_rejected"] = revoke_reg.verify("tenant_isolation")["status"] == "rejected"

    all_passed = checks.values.all? { |value| value == true || value.is_a?(Hash) && value.values.all? }
    {
      "schema_version" => V::SCHEMA_VERSION,
      "kind" => "rails_formal_gap_29_self_check",
      "issue_id" => V::ISSUE_ID,
      "work_ids" => V::WORK_IDS,
      "status" => all_passed ? "passed" : "failed",
      "checks" => checks,
      "report" => registry.report
    }
  end

  def inspect_document(options, require_approved:)
    input = read_json(options.fetch(:input), "input")
    keys = options[:keys] ? read_json(options.fetch(:keys), "keys") : {}
    context = options[:context] ? read_json(options.fetch(:context), "context") : {}
    now = options[:now] ? Time.iso8601(options.fetch(:now)) : Time.now.utc
    revoked = Array(context["revoked_approval_ids"])
    registry = V::Registry.new(
      reviewer_keys: keys, trusted_reviewers: Array(context["trusted_reviewers"]),
      revoked_approval_ids: revoked, now: now
    )
    V::KINDS.each do |entry_kind|
      Array(input[entry_kind]).each do |entry|
        registry.add(entry, kind: entry_kind)
      end
    end
    registry.refresh!(context: context, now: now)
    report = registry.report
    report["mode"] = require_approved ? "verify" : "inspect"
    exit_code = require_approved && report["status"] != "approved" ? 1 : 0
    [report, exit_code]
  end

  def run(argv)
    args = argv.dup
    if args.include?("-h") || args.include?("--help")
      puts usage
      return 0
    end
    options = {}
    parser = OptionParser.new do |opts|
      opts.banner = usage
      opts.on("--input PATH") { |value| options[:input] = value }
      opts.on("--keys PATH") { |value| options[:keys] = value }
      opts.on("--context PATH") { |value| options[:context] = value }
      opts.on("--now ISO8601") { |value| options[:now] = value }
      opts.on("--output PATH") { |value| options[:output] = value }
      opts.on("-h", "--help") { puts usage; return 0 }
    end
    parser.parse!(args)
    mode = args.shift
    unless mode && %w[self-check inspect verify].include?(mode) && args.empty?
      raise OptionParser::InvalidArgument, "mode must be self-check, inspect, or verify"
    end

    if mode == "self-check"
      report = self_check
      exit_code = report["status"] == "passed" ? 0 : 1
    else
      raise V::InvalidUsage, "--input PATH is required" unless options[:input]

      report, exit_code = inspect_document(options, require_approved: mode == "verify")
    end
    if options[:output]
      target = File.expand_path(options.fetch(:output))
      FileUtils.mkdir_p(File.dirname(target))
      File.write(target, "#{JSON.pretty_generate(report)}\n", encoding: "utf-8")
    end
    puts JSON.pretty_generate(report)
    exit_code
  rescue OptionParser::ParseError => error
    warn "gap_29_spec_governance: #{error.message}"
    2
  rescue V::InvalidUsage, V::InvalidSpec, V::InvalidApproval, TA::Invalid => error
    warn JSON.pretty_generate(
      "schema_version" => V::SCHEMA_VERSION,
      "kind" => "rails_formal_gap_29_error",
      "issue_id" => V::ISSUE_ID,
      "status" => "rejected",
      "reason" => error.class.name,
      "detail" => error.message
    )
    1
  end
end

exit Gap29SpecGovernanceCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
