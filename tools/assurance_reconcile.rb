#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "open3"
require "optparse"
require_relative "../lib/rails_formal/assurance_reconcile"

root = File.expand_path("..", __dir__)
assurance = File.join(root, "rails_formal/assurance")
options = {
  root: root,
  catalog: File.join(assurance, "issues.json"),
  resolution: File.join(assurance, "resolution.json"),
  contracts: File.join(assurance, "criterion_contracts.json"),
  audit: File.join(assurance, "audit_findings.json"),
  snapshot: File.join(assurance, "github_issue_state.json"),
  repository: nil,
  max_snapshot_age_hours: nil,
  events: nil,
  approvals: nil,
  approve: [],
  approved_by: nil,
  approval: nil,
  reason: nil,
  expires_at: nil,
  apply: false,
  dry_run: true,
  journal: nil,
  json: nil,
  fail_on_unreconciled: false
}

command = ARGV.first
if %w[plan apply].include?(command)
  ARGV.shift
  options[:apply] = command == "apply"
  options[:dry_run] = command != "apply"
end

OptionParser.new do |parser|
  parser.banner = "Usage: assurance_reconcile.rb [plan|apply] [options] (dry-run by default)"
  parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
  parser.on("--catalog PATH") { |value| options[:catalog] = File.expand_path(value) }
  parser.on("--resolution PATH") { |value| options[:resolution] = File.expand_path(value) }
  parser.on("--contracts PATH") { |value| options[:contracts] = File.expand_path(value) }
  parser.on("--audit PATH") { |value| options[:audit] = File.expand_path(value) }
  parser.on("--snapshot PATH") { |value| options[:snapshot] = File.expand_path(value) }
  parser.on("--repository OWNER/REPO") { |value| options[:repository] = value }
  parser.on("--max-snapshot-age-hours HOURS") { |value| options[:max_snapshot_age_hours] = value.to_f }
  parser.on("--events PATH") { |value| options[:events] = File.expand_path(value) }
  parser.on("--approvals PATH") { |value| options[:approvals] = File.expand_path(value) }
  parser.on("--approve NUMBERS") do |value|
    options[:approve].concat(value.split(",").map(&:strip).reject(&:empty?).map(&:to_i))
  end
  parser.on("--approved-by NAME") { |value| options[:approved_by] = value }
  parser.on("--approval TEXT") { |value| options[:approval] = value }
  parser.on("--reason TEXT") { |value| options[:reason] = value }
  parser.on("--expires-at TIMESTAMP") { |value| options[:expires_at] = value }
  parser.on("--apply") do
    options[:apply] = true
    options[:dry_run] = false
  end
  parser.on("--dry-run") do
    options[:dry_run] = true
    options[:apply] = false
  end
  parser.on("--journal PATH") { |value| options[:journal] = File.expand_path(value) }
  parser.on("--json PATH") { |value| options[:json] = File.expand_path(value) }
  parser.on("--fail-on-unreconciled") { options[:fail_on_unreconciled] = true }
end.parse!

if options[:apply]
  if options[:dry_run]
    warn "assurance_reconcile: --apply and --dry-run are mutually exclusive"
    exit 2
  end
  unless options[:journal]
    warn "assurance_reconcile: --apply requires --journal PATH"
    exit 2
  end
  if options[:approve].empty? && options[:approvals].nil?
    warn "assurance_reconcile: --apply requires --approve NUMBER or --approvals PATH"
    exit 2
  end
end

catalog = RailsFormal::AssuranceReconcile.deep_dup(
  RailsFormal::AssuranceSync.catalog_file(options.fetch(:catalog))
)
snapshot = RailsFormal::AssuranceSync.catalog_file(options.fetch(:snapshot))
resolution = RailsFormal::AssuranceSync.catalog_file(options.fetch(:resolution))
contracts = RailsFormal::AssuranceSync.catalog_file(options.fetch(:contracts))
audit = RailsFormal::AssuranceSync.catalog_file(options.fetch(:audit))
repository = options[:repository] ||
             catalog["source"].to_s[/github\.com\/([^\/]+\/[^\/]+)\/issues/, 1] ||
             RailsFormal::AssuranceReconcile::DEFAULT_REPOSITORY

approvals = {}
if options[:approvals]
  parsed = RailsFormal::AssuranceSync.catalog_file(options[:approvals])
  unless parsed.is_a?(Hash) || parsed.is_a?(Array)
    warn "assurance_reconcile: approvals must be a JSON object or array"
    exit 2
  end
  if parsed.is_a?(Array)
    parsed.each do |item|
      next unless item.is_a?(Hash) && item["number"]

      approvals[item["number"].to_i] = item
    end
  else
    parsed.each { |number, item| approvals[number.to_i] = item }
  end
end
unless options[:approve].empty?
  missing = []
  options[:approve].each do |number|
    base = approvals[number] || {}
    record = snapshot.fetch("issues").find { |item| item["number"] == number }
    merged = base.merge(
      "approved_by" => options[:approved_by] || base["approved_by"],
      "approval" => options[:approval] || base["approval"],
      "reason" => options[:reason] || base["reason"],
      "expires_at" => options[:expires_at] || base["expires_at"],
      "issue_revision" => base["issue_revision"] || (record && record["revision"])
    )
    missing << number unless %w[approved_by approval reason].all? do |field|
      merged[field].is_a?(String) && !merged[field].strip.empty?
    end
    approvals[number] = merged
  end
  unless missing.empty?
    warn "assurance_reconcile: --approve #{missing.join(',')} needs --approved-by, --approval, and --reason " \
         "(or a complete --approvals entry)"
    exit 2
  end
end

events = []
if options[:events]
  parsed = RailsFormal::AssuranceSync.catalog_file(options[:events])
  events = parsed.is_a?(Hash) ? Array(parsed["events"]) : Array(parsed)
end

begin
  plan = RailsFormal::AssuranceReconcile.plan(
    snapshot: snapshot, catalog: catalog, resolution: resolution,
    contracts: contracts, audit: audit, events: events, approvals: approvals,
    max_age_hours: options[:max_snapshot_age_hours], expected_repository: repository
  )
rescue RailsFormal::AssuranceSync::InvalidSnapshot,
       RailsFormal::AssuranceReconcile::InvalidReconciliation => error
  warn "assurance_reconcile: #{error.message}"
  exit 1
end

apply_result = nil
if options[:apply]
  reader = lambda do |number|
    repository_id = RailsFormal::AssuranceSync.fetch_repository_id(repository)
    out, _, status = Open3.capture3("gh", "api", "repos/#{repository}/issues/#{number}")
    next nil unless status.success?

    JSON.parse(out).merge("repository_id" => repository_id)
  end
  writer = lambda do |action|
    number = action.fetch("number")
    out, _, status = Open3.capture3(
      "gh", "api", "-X", "PATCH", "repos/#{repository}/issues/#{number}",
      "-f", "state=open"
    )
    issue = JSON.parse(out) if status.success? && !out.strip.empty?
    if RailsFormal::AssuranceReconcile.matching_issue?(issue, action, "OPEN")
      comment = "Reopened by assurance reconciliation for evidence gap: " +
                Array(action["reasons"]).join("; ")
      Open3.capture3(
        "gh", "api", "-X", "POST", "repos/#{repository}/issues/#{number}/comments",
        "-f", "body=#{comment}"
      )
    end
    { "ok" => status.success?, "issue" => issue }
  end
  begin
    apply_result = RailsFormal::AssuranceReconcile.apply(
      plan, reader: reader, writer: writer, journal_path: options.fetch(:journal),
      approved_numbers: options[:approve] + approvals.keys
    )
  rescue RailsFormal::AssuranceReconcile::InvalidReconciliation => error
    warn "assurance_reconcile: #{error.message}"
    exit 1
  end
end

if options[:json]
  payload = apply_result ? { "plan" => plan, "apply" => apply_result } : plan
  File.write(options[:json], JSON.pretty_generate(payload) + "\n")
else
  puts RailsFormal::AssuranceReconcile.render_text(plan)
  if apply_result
    puts "apply: #{apply_result['applied']} applied, #{apply_result['failed']} failed, " \
         "#{apply_result['skipped']} skipped (journal #{apply_result['journal_path']})"
  else
    puts "dry-run: no GitHub state was changed; pass --apply with an explicit approval and --journal to write"
  end
end

if apply_result && apply_result["failed"].positive?
  exit 1
end
if options[:fail_on_unreconciled] &&
   (plan.dig("summary", "unapproved_reopens").positive? || plan["conflicts"].any? ||
    plan.fetch("untracked_closed").any? || (!apply_result && plan["actions"].any?) ||
    (apply_result && apply_result["results"].any? { |entry| entry["result"] == "skipped_loop_guard" }))
  exit 1
end
exit 0
