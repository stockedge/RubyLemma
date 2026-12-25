#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "pathname"
require_relative "../lib/rails_formal/assurance_ledger"

root = File.expand_path("..", __dir__)
options = {
  root: root,
  catalog: File.join(root, "rails_formal/assurance/issues.json"),
  resolution: File.join(root, "rails_formal/assurance/resolution.json"),
  audit: File.join(root, "rails_formal/assurance/audit_findings.json"),
  issue_states: File.join(root, "rails_formal/assurance/github_issue_state.json"),
  trust: File.join(root, "rails_formal/assurance/trusted_runners.json"),
  require_resolved: false,
  git: true,
  refresh: false,
  repository: nil,
  max_snapshot_age_hours: nil
}

command = ARGV.shift
case command
when "check", "report", "refresh", nil
  OptionParser.new do |parser|
    parser.banner = "Usage: assurance.rb {check|report|refresh} [--root PATH] [--catalog PATH] " \
                   "[--resolution PATH] [--audit PATH] [--issue-states PATH] [--trust PATH] " \
                   "[--no-git] [--require-resolved] [--refresh] [--repository OWNER/REPO] " \
                   "[--max-snapshot-age-hours HOURS] [--json PATH] [--markdown PATH]"
    parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
    parser.on("--catalog PATH") { |value| options[:catalog] = File.expand_path(value) }
    parser.on("--resolution PATH") { |value| options[:resolution] = File.expand_path(value) }
    parser.on("--audit PATH") { |value| options[:audit] = File.expand_path(value) }
    parser.on("--issue-states PATH") { |value| options[:issue_states] = File.expand_path(value) }
    parser.on("--trust PATH") { |value| options[:trust] = File.expand_path(value) }
    parser.on("--no-git") { options[:git] = false }
    parser.on("--require-resolved") { options[:require_resolved] = true }
    parser.on("--refresh") { options[:refresh] = true }
    parser.on("--repository OWNER/REPO") { |value| options[:repository] = value }
    parser.on("--max-snapshot-age-hours HOURS") { |value| options[:max_snapshot_age_hours] = value.to_f }
    parser.on("--json PATH") { |value| options[:json] = File.expand_path(value) }
    parser.on("--markdown PATH") { |value| options[:markdown] = File.expand_path(value) }
  end.parse!
else
  warn "Usage: assurance.rb {check|report|refresh} [options]"
  exit 2
end

catalog = RailsFormal::Assurance.catalog(options.fetch(:catalog))
repository = options[:repository] ||
             catalog["source"].to_s[/github\.com\/([^\/]+\/[^\/]+)\/issues/, 1] ||
             RailsFormal::AssuranceSync::DEFAULT_REPOSITORY
live_refresh = false

if options[:refresh] || command == "refresh"
  begin
    snapshot = RailsFormal::AssuranceSync.fetch_snapshot(repository: repository)
    RailsFormal::AssuranceSync.validate_snapshot!(snapshot, expected_repository: repository)
    RailsFormal::AssuranceSync.write_snapshot(options.fetch(:issue_states), snapshot)
  rescue RailsFormal::AssuranceSync::InvalidSnapshot => error
    warn "assurance: refresh failed: #{error.message}"
    exit 1
  end
  live_refresh = true
  pagination = snapshot.fetch("pagination")
  puts "assurance: refreshed #{snapshot.fetch('issues').length} issue records " \
       "(#{pagination.fetch('pages')} page(s), #{pagination.fetch('excluded_pull_requests')} PR records excluded) " \
       "to #{options.fetch(:issue_states)}"
  exit 0 if command == "refresh"
end

resolution = RailsFormal::Assurance.resolution(options.fetch(:resolution))
audit_path = options[:audit]
raise "audit findings are required: #{audit_path}" unless audit_path && File.file?(audit_path)

audit = RailsFormal::Assurance.catalog(audit_path)
issue_states = RailsFormal::Assurance.catalog(options.fetch(:issue_states))
trusted_runners = RailsFormal::Assurance.catalog(options.fetch(:trust))
begin
  report = RailsFormal::AssuranceLedger.check(
    catalog: catalog, resolution: resolution, root: options.fetch(:root),
    audit: audit, issue_states: issue_states, trusted_runners: trusted_runners,
    git: options.fetch(:git), max_snapshot_age_hours: options[:max_snapshot_age_hours],
    live: live_refresh,
    refresh_snapshot: -> { RailsFormal::AssuranceSync.fetch_snapshot(repository: repository) }
  )
rescue RailsFormal::Assurance::InvalidAssurance => error
  warn "assurance: #{error.message}"
  exit 1
end
markdown = RailsFormal::Assurance.render_markdown(report)

if options[:json]
  File.write(options[:json], JSON.pretty_generate(report) + "\n")
elsif command == "report"
  puts JSON.pretty_generate(report)
end
if options[:markdown]
  File.write(options[:markdown], markdown + "\n")
else
  puts markdown if command == "report"
end

blockers = Array(report["blockers"])
unless blockers.empty?
  warn "assurance blockers:"
  blockers.each { |blocker| warn "  - #{blocker}" }
  exit 1
end

open_issues = report.fetch("issues").reject { |issue| issue.fetch("status") == "resolved" }
if options[:require_resolved] && !open_issues.empty?
  warn "unresolved issues: #{open_issues.map { |issue| "##{issue.fetch('number')}(#{issue.fetch('status')})" }.join(', ')}"
  exit 1
end
if command == "check"
  snapshot = report.fetch("github_state_snapshot")
  close = report.fetch("close_eligibility")
  puts "assurance: #{report.fetch('issue_count')} issues / #{report.fetch('criterion_count')} criteria validated"
  puts "assurance: GitHub snapshot #{snapshot['repository']} captured=#{snapshot['captured_at']} " \
       "pages=#{snapshot['pagination_pages']} complete=#{snapshot['pagination_complete']} " \
       "age=#{snapshot['snapshot_age_hours']}h"
  puts "assurance: close eligibility mode=#{close['mode']} " \
       "eligible=#{close['eligible_issues'].length} close_allowed=#{close['close_allowed_issues'].length} " \
       "blocked=#{close['blocked_issues'].length}"
end
exit 0
