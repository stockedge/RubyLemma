#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "timeout"
require_relative "../lib/rails_formal/evidence_graph_evidence"

module EvidenceGraphEvidenceCLI
  module_function

  USAGE = <<~TEXT
    Usage: ruby tools/evidence_graph_evidence.rb --root PATH --output REPORT.json [options]

    Issue #41 RF41.W3 / RF.41.C1: bind the single-rule evidence/impact query
    and display (#198/#43), W1-W3 targets, executed commands/exits, input and
    output digests, independent expectations, observations, and proof/assumption/
    unmet boundaries to #84/#95 and related issues.

    Options:
      --root PATH              Repository checkout root (default: current directory)
      --output PATH            Evidence report JSON output path (required)
      --execute                Actually run regression and CLI commands (required for status=valid)
      --timeout SECONDS        Per-command timeout in seconds (default: 120)
      --repository NAME        Repository label recorded in the report
      --artifacts-dir PATH     Directory for query/display/comprehension artifacts
      --expectations PATH      Independent expectations JSON
      -h, --help               Show this help

    Exit codes: 0 valid, 1 invalid/not_executed, 2 invalid input/options, 124 timeout.
    Commands not executed, test failures/skips, unknown/empty/self-declared
    promotions, digest mismatches, and non-valid queries fail closed and are
    never reported as success.
  TEXT

  def run(argv)
    return print_help if argv.empty? || argv.include?("-h") || argv.include?("--help")

    options = {
      root: Dir.pwd,
      output: nil,
      execute: false,
      timeout: 120,
      repository: nil,
      artifacts_dir: nil,
      expectations: nil
    }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/evidence_graph_evidence.rb --root PATH --output REPORT.json [options]"
      opts.on("--root PATH") { |value| options[:root] = value }
      opts.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
      opts.on("--execute") { options[:execute] = true }
      opts.on("--timeout SECONDS", Integer) { |value| options[:timeout] = value }
      opts.on("--repository NAME") { |value| options[:repository] = value }
      opts.on("--artifacts-dir PATH") { |value| options[:artifacts_dir] = value }
      opts.on("--expectations PATH") { |value| options[:expectations] = value }
      opts.on("-h", "--help") { return print_help }
    end
    begin
      parser.parse!(argv)
    rescue OptionParser::ParseError => error
      warn "evidence_graph_evidence: #{error.message}"
      return 2
    end
    unless argv.empty?
      warn "evidence_graph_evidence: unexpected arguments: #{argv.join(' ')}"
      return 2
    end
    unless options[:output]
      warn "evidence_graph_evidence: --output FILE is required"
      return 2
    end
    unless options[:timeout].is_a?(Integer) && options[:timeout].positive?
      warn "evidence_graph_evidence: timeout must be a positive integer"
      return 2
    end
    root = File.expand_path(options.fetch(:root))
    unless File.directory?(root)
      warn "evidence_graph_evidence: repository root does not exist: #{options.fetch(:root)}"
      return 2
    end

    report, exit_code = Timeout.timeout(options.fetch(:timeout) * 2 + 60) do
      RailsFormal::EvidenceGraphEvidence.verify(
        root: root,
        execute: options.fetch(:execute),
        timeout_seconds: options.fetch(:timeout),
        repository: options[:repository],
        artifacts_dir: options[:artifacts_dir],
        expectations_path: options[:expectations]
      )
    end
    File.write(options.fetch(:output), JSON.pretty_generate(report) + "\n")
    puts JSON.generate(report.slice("schema_version", "kind", "status", "reason", "issue_id", "task_id", "feature_id", "related_issues"))
    exit_code
  rescue RailsFormal::EvidenceGraphEvidence::InvalidInput, RailsFormal::EvidenceGraphQuery::InvalidInput,
         ArgumentError, JSON::ParserError => error
    warn "evidence_graph_evidence: #{error.message}"
    2
  rescue Timeout::Error
    warn "evidence_graph_evidence: timed out; no partial result accepted"
    124
  rescue SystemCallError, IOError => error
    warn "evidence_graph_evidence: #{error.class}: #{error.message}"
    2
  end

  def print_help
    puts USAGE
    0
  end
end

exit(EvidenceGraphEvidenceCLI.run(ARGV)) if $PROGRAM_NAME == __FILE__
