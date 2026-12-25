#!/usr/bin/env ruby
# frozen_string_literal: true

# ML50 evidence gate CLI.
#
# Examples:
#   ruby scripts/check_ml50_evidence.rb \
#     --ledger ml50/evidence_ledger.json \
#     --contracts ml50/evidence_contracts.json \
#     --head HEAD --output /tmp/ml50-evidence.json
#
#   ruby scripts/check_ml50_evidence.rb ... --changed-file examples/ruby/leave.rb \
#     --snapshot ml50/github_conditions.json --output /tmp/ml50-gate.json
require "json"
require "open3"
require "optparse"
require_relative "../lib/rails_formal/ml50_evidence"

module CheckML50Evidence
  ROOT = File.expand_path("..", __dir__)
  E = RailsFormal::ML50Evidence

  module_function

  def resolve_head(root, head)
    return head if head.to_s.match?(/\A[0-9a-f]{7,40}\z/i)
    raise ArgumentError, "expected HEAD or a commit hash" unless ["", "HEAD"].include?(head)

    out, _err, status = Open3.capture3("git", "rev-parse", "HEAD", chdir: root)
    status.success? ? out.strip : head.to_s
  rescue SystemCallError
    head.to_s
  end

  def run(argv)
    options = {
      root: ROOT,
      contracts: File.join(ROOT, "ml50/evidence_contracts.json"),
      ledger: File.join(ROOT, "ml50/evidence_ledger.json"),
      changed_files: [],
      git: true,
      gate: false,
      allow_incomplete: false
    }
    OptionParser.new do |parser|
      parser.banner = "Usage: scripts/check_ml50_evidence.rb --ledger PATH --contracts PATH " \
                      "[--head REF] [--changed-file PATH] [--snapshot PATH] [--gate] [--output PATH]"
      parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
      parser.on("--ledger PATH") { |value| options[:ledger] = File.expand_path(value) }
      parser.on("--contracts PATH") { |value| options[:contracts] = File.expand_path(value) }
      parser.on("--head REF") { |value| options[:head] = value }
      parser.on("--changed-file PATH", "Repeatable dependency-change input") do |value|
        options[:changed_files] << value
      end
      parser.on("--snapshot PATH", "GitHub condition snapshot") { |value| options[:snapshot] = File.expand_path(value) }
      parser.on("--refresh-snapshot PATH", "Fetch GitHub conditions and exit") { |value| options[:refresh] = value }
      parser.on("--gate", "Run the release gate with live GitHub sync") { options[:gate] = true }
      parser.on("--allow-incomplete", "Request an incomplete review (always blocks release)") do
        options[:allow_incomplete] = true
      end
      parser.on("--no-git", "Do not resolve/check commits against the repository") { options[:git] = false }
      parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
      parser.on("--markdown PATH") { |value| options[:markdown] = File.expand_path(value) }
    end.parse!(argv)

    root = options.fetch(:root)
    if options[:refresh]
      raise ArgumentError, "--refresh-snapshot must run alone" if options[:gate] || options[:snapshot] || options[:changed_files].any?
      projection = E.condition_snapshot(RailsFormal::AssuranceSync.fetch_snapshot)
      File.binwrite(options[:refresh], JSON.pretty_generate(projection) + "\n")
      return 0
    end
    ledger = E.ledger_file(options.fetch(:ledger))
    contracts = E.contracts_file(options.fetch(:contracts))
    head = resolve_head(root, options[:head].to_s.empty? ? "" : options[:head])
    snapshot = options[:snapshot] ? E.snapshot_file(options[:snapshot]) : nil

    report = if options[:gate] || !options.fetch(:changed_files).empty? || snapshot
               E.gate(
                 ledger: ledger, contracts: contracts, root: root, head: head,
                 git: options[:git], changed_paths: options[:changed_files],
                 live_snapshot: options[:git] && snapshot ? RailsFormal::AssuranceSync.fetch_snapshot : nil,
                 snapshot: snapshot, allow_incomplete: options[:allow_incomplete]
               )
             else
               E.check(ledger: ledger, contracts: contracts, root: root, head: head, git: options[:git])
             end

    File.write(options[:output], JSON.pretty_generate(report) + "\n") if options[:output]
    File.write(options[:markdown], E.render_markdown(report) + "\n") if options[:markdown]
    puts JSON.pretty_generate(report) unless options[:output]
    warn "ML50 evidence: #{report.fetch('status')} (#{Array(report['blockers']).length} blockers)"
    %w[verified passed].include?(report.fetch("status")) ? 0 : 1
  rescue OptionParser::ParseError, JSON::ParserError, KeyError, ArgumentError, SystemCallError => error
    warn "check_ml50_evidence: #{error.message}"
    2
  end
end

exit CheckML50Evidence.run(ARGV) if $PROGRAM_NAME == __FILE__
