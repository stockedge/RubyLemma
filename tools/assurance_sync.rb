#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/assurance_sync"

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
  json: nil
}

command = ARGV.shift
case command
when "check", "report", "refresh", nil
  OptionParser.new do |parser|
    parser.banner = "Usage: assurance_sync.rb {check|report|refresh} [--root PATH] " \
                   "[--catalog PATH] [--resolution PATH] [--contracts PATH] [--audit PATH] " \
                   "[--snapshot PATH] [--repository OWNER/REPO] [--max-snapshot-age-hours HOURS] " \
                   "[--json PATH]"
    parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
    parser.on("--catalog PATH") { |value| options[:catalog] = File.expand_path(value) }
    parser.on("--resolution PATH") { |value| options[:resolution] = File.expand_path(value) }
    parser.on("--contracts PATH") { |value| options[:contracts] = File.expand_path(value) }
    parser.on("--audit PATH") { |value| options[:audit] = File.expand_path(value) }
    parser.on("--snapshot PATH") { |value| options[:snapshot] = File.expand_path(value) }
    parser.on("--repository OWNER/REPO") { |value| options[:repository] = value }
    parser.on("--max-snapshot-age-hours HOURS") { |value| options[:max_snapshot_age_hours] = value.to_f }
    parser.on("--json PATH") { |value| options[:json] = File.expand_path(value) }
  end.parse!
else
  warn "Usage: assurance_sync.rb {check|report|refresh} [options]"
  exit 2
end

catalog = RailsFormal::AssuranceSync.catalog_file(options.fetch(:catalog))
repository = options[:repository] ||
             catalog["source"].to_s[/github\.com\/([^\/]+\/[^\/]+)\/issues/, 1] ||
             RailsFormal::AssuranceSync::DEFAULT_REPOSITORY

if command == "refresh"
  begin
    snapshot = RailsFormal::AssuranceSync.fetch_snapshot(repository: repository)
    RailsFormal::AssuranceSync.validate_snapshot!(snapshot, expected_repository: repository)
    RailsFormal::AssuranceSync.write_snapshot(options.fetch(:snapshot), snapshot)
  rescue RailsFormal::AssuranceSync::InvalidSnapshot => error
    warn "assurance_sync: refresh failed: #{error.message}"
    exit 1
  end
  pagination = snapshot.fetch("pagination")
  puts "assurance_sync: wrote #{snapshot.fetch('issues').length} issue records " \
       "(#{pagination.fetch('pages')} page(s), #{pagination.fetch('excluded_pull_requests')} PR records excluded) " \
       "to #{options.fetch(:snapshot)}"
  exit 0
end

snapshot = RailsFormal::AssuranceSync.catalog_file(options.fetch(:snapshot))
resolution = RailsFormal::AssuranceSync.catalog_file(options.fetch(:resolution))
contracts = RailsFormal::AssuranceSync.catalog_file(options.fetch(:contracts))
audit = RailsFormal::AssuranceSync.catalog_file(options.fetch(:audit))
blockers = RailsFormal::AssuranceSync.sync_blockers(
  snapshot: snapshot, catalog: catalog, resolution: resolution,
  contracts: contracts, audit: audit, max_age_hours: options[:max_snapshot_age_hours],
  expected_repository: repository
)
diff = RailsFormal::AssuranceSync.diff_report(
  snapshot: snapshot, catalog: catalog, resolution: resolution,
  contracts: contracts, audit: audit, max_age_hours: options[:max_snapshot_age_hours],
  expected_repository: repository
)
report = {
  "ok" => blockers.empty?,
  "mode" => "offline",
  "close_allowed" => false,
  "repository" => snapshot["repository"],
  "repository_id" => snapshot["repository_id"],
  "captured_at" => snapshot["captured_at"],
  "pagination" => snapshot["pagination"],
  "issue_count" => snapshot.fetch("issues").length,
  "snapshot_counts" => diff.fetch("snapshot_counts"),
  "catalog_issue_count" => diff.fetch("issue_count"),
  "pending_criterion_count" => diff.fetch("pending_criterion_count"),
  "criterion_count" => diff.fetch("criterion_count"),
  "additional_condition_count" => diff.fetch("additional_condition_count"),
  "blockers" => blockers,
  "diff" => diff
}
if options[:json]
  File.write(options[:json], JSON.pretty_generate(report) + "\n")
elsif command == "report"
  puts JSON.pretty_generate(report)
end

if command == "check" && blockers.empty?
  puts "assurance_sync: #{report.fetch('issue_count')} issue records agree with the catalog " \
       "(#{report.dig('pagination', 'pages')} page(s), captured #{report['captured_at']})"
end
if command == "check"
  puts "assurance_sync: offline snapshot scope=#{report['repository']} " \
       "records=#{report.dig('pagination', 'issue_records')} " \
       "prs_excluded=#{report.dig('pagination', 'excluded_pull_requests')} " \
       "catalog_criteria=#{report['criterion_count']} catalog_additional_conditions=#{report['additional_condition_count']} " \
       "pending_criteria=#{report['pending_criterion_count']} " \
       "snapshot_criteria=#{report.dig('snapshot_counts', 'total_criterion_count') || 'incomplete'} " \
       "close_allowed=false (offline; refresh immediately before any close write)"
end
unless blockers.empty?
  warn "assurance_sync blockers:"
  blockers.each { |blocker| warn "  - #{blocker}" }
  exit 1
end
exit 0
