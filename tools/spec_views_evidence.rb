#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "rbconfig"
require "timeout"
require_relative "../lib/rails_formal/spec_views_evidence"

module SpecViewsEvidenceCLI
  module_function

  USAGE = <<~TEXT
    Usage: ruby tools/spec_views_evidence.rb --root PATH --output REPORT.json [options]

    Issue #39 RF39.W3 / RF.39.C1: bind canonical JSON rendering, source-linked
    permission/transition Q&A, independent expectations, executed regression and
    CLI commands, input/output digests, and proof/assumption/unmet boundaries to
    #84/#95 and related issues (#198/#43).

    Options:
      --root PATH              Repository checkout root (default: current directory)
      --output PATH            Evidence report JSON output path (required)
      --execute                Actually run regression and CLI commands (required for status=valid)
      --timeout SECONDS        Per-command timeout in seconds (default: 120)
      --repository NAME        Repository label recorded in the report
      --artifacts-dir PATH     Directory for canonical map/render/Q&A artifacts
      --expectations PATH      Independent expectations JSON
      -h, --help               Show this help

    Exit codes: 0 valid, 1 invalid/not_executed, 2 invalid input/options, 124 timeout.
    Commands not executed, test failures/skips, unknown answers, empty domains,
    digest mismatches, and self-declared promotions fail closed and are never success.
  TEXT

  def run(argv)
    original = argv.dup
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
      opts.banner = "Usage: ruby tools/spec_views_evidence.rb --root PATH --output REPORT.json [options]"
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
      warn "spec_views_evidence: #{error.message}"
      return 2
    end
    unless argv.empty?
      warn "spec_views_evidence: unexpected arguments: #{argv.join(' ')}"
      return 2
    end
    unless options[:output]
      warn "spec_views_evidence: --output FILE is required"
      return 2
    end
    unless options[:timeout].is_a?(Integer) && options[:timeout].positive?
      warn "spec_views_evidence: timeout must be a positive integer"
      return 2
    end
    root = File.expand_path(options.fetch(:root))
    unless File.directory?(root)
      warn "spec_views_evidence: repository root does not exist: #{options.fetch(:root)}"
      return 2
    end

    report, exit_code = Timeout.timeout(options.fetch(:timeout) * 2 + 30) do
      RailsFormal::SpecViewsEvidence.verify(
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
  rescue RailsFormal::SpecViewsEvidence::InvalidInput, ArgumentError, JSON::ParserError => error
    warn "spec_views_evidence: #{error.message}"
    2
  rescue Timeout::Error
    warn "spec_views_evidence: timed out; no partial result accepted"
    124
  rescue SystemCallError, IOError => error
    warn "spec_views_evidence: #{error.class}: #{error.message}"
    2
  end

  def print_help
    puts USAGE
    0
  end
end

exit(SpecViewsEvidenceCLI.run(ARGV)) if $PROGRAM_NAME == __FILE__
