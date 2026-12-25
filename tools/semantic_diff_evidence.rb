#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "timeout"
require_relative "../lib/rails_formal/semantic_diff_evidence"
require_relative "../lib/rails_formal/governance"

module SemanticDiffEvidenceCLI
  module_function

  USAGE = <<~TEXT
    Issue #40 RF40.W3 / RF.40.C1 semantic diff PR review evidence.

    Usage:
      ruby tools/semantic_diff_evidence.rb verify --root PATH --output PATH [options]
      ruby tools/semantic_diff_evidence.rb --help

    Commands:
      verify  Run the RF40.W3 neutral base/head semantic diff, resolve old/new
              source spans, execute the real isolated Rails witness, connect
              #198/#200/#84/#95 evidence, run existing regressions, and write
              PR review JSON + Markdown and the evidence JSON report.

    Options:
      --root PATH              Repository root (default: current directory)
      --plan PATH              RF40.W3 plan JSON (default: rails_formal/evidence/rf40_w3_plan.json)
      --output PATH            Evidence report JSON output path (required)
      --pr-json PATH           PR review JSON path (default: pr_review.json beside --output)
      --pr-markdown PATH       PR review Markdown path (default: pr_review.md beside --output)
      --timeout SECONDS        Overall timeout in seconds (default: 300)
      -h, --help               Show this help

    Fail-closed:
      Unresolved spans, missing/stale digests, self-reported witnesses, failed or
      timed-out commands, empty domains, expectation mismatches, skipped-only
      regressions, and unexecuted regressions never produce status "valid".
      No Lean proof is asserted by this task.

    Exit codes: 0 valid, 1 incomplete/rejected, 2 invalid input/options, 124 timeout.
  TEXT

  def run(argv)
    args = argv.dup
    if args.empty? || args.include?("-h") || args.include?("--help")
      puts USAGE
      return args.empty? ? 2 : 0
    end
    command = args.shift
    unless command == "verify"
      warn "semantic_diff_evidence: unknown command #{command.inspect}"
      warn USAGE
      return 2
    end
    verify(args)
  rescue OptionParser::ParseError, RailsFormal::SemanticDiffEvidence::InvalidPlan,
         ArgumentError, JSON::ParserError, SystemCallError => error
    warn "semantic_diff_evidence: #{error.message}"
    2
  rescue Timeout::Error
    warn "semantic_diff_evidence: timed out; no partial result accepted"
    124
  end

  def verify(args)
    options = {
      root: Dir.pwd,
      plan: RailsFormal::SemanticDiffEvidence::DEFAULT_PLAN,
      output: nil,
      pr_json: nil,
      pr_markdown: nil,
      timeout: 300
    }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/semantic_diff_evidence.rb verify --root PATH --output PATH [options]"
      opts.on("--root PATH", "Repository root") { |value| options[:root] = value }
      opts.on("--plan PATH", "RF40.W3 plan JSON") { |value| options[:plan] = value }
      opts.on("--output PATH", "Evidence report JSON output path") { |value| options[:output] = value }
      opts.on("--pr-json PATH", "PR review JSON output path") { |value| options[:pr_json] = value }
      opts.on("--pr-markdown PATH", "PR review Markdown output path") { |value| options[:pr_markdown] = value }
      opts.on("--timeout SECONDS", Integer, "Overall timeout in seconds") { |value| options[:timeout] = value }
      opts.on("-h", "--help", "Show this help") { puts USAGE; return 0 }
    end
    parser.parse!(args)
    raise OptionParser::InvalidArgument, "unexpected arguments: #{args.join(' ')}" unless args.empty?
    raise OptionParser::MissingArgument, "--output PATH is required" unless options[:output]
    unless options[:timeout].is_a?(Integer) && options[:timeout].positive?
      raise OptionParser::InvalidArgument, "timeout must be a positive integer"
    end

    root = File.expand_path(options.fetch(:root))
    plan = if File.expand_path(options.fetch(:plan), root) == File.expand_path(RailsFormal::SemanticDiffEvidence::DEFAULT_PLAN, root)
      File.expand_path(RailsFormal::SemanticDiffEvidence::DEFAULT_PLAN, root)
    else
      File.expand_path(options.fetch(:plan), root)
    end
    report = nil
    Timeout.timeout(options.fetch(:timeout)) do
      report = RailsFormal::SemanticDiffEvidence.verify(root: root, plan_path: plan)
    end

    output_path = File.expand_path(options.fetch(:output))
    pr_json_path = File.expand_path(options[:pr_json] || File.join(File.dirname(output_path), "pr_review.json"))
    pr_markdown_path = File.expand_path(options[:pr_markdown] || File.join(File.dirname(output_path), "pr_review.md"))
    RailsFormal::Governance.write_json(pr_json_path, report.fetch("pr_report"))
    File.binwrite(pr_markdown_path, report.fetch("pr_markdown") + "\n")
    RailsFormal::Governance.write_json(output_path, report)
    puts JSON.pretty_generate(
      "schema_version" => 1,
      "kind" => report.fetch("kind"),
      "status" => report.fetch("status"),
      "reason" => report.fetch("reason"),
      "output" => File.basename(output_path),
      "pr_json" => File.basename(pr_json_path),
      "pr_markdown" => File.basename(pr_markdown_path)
    )
    report.fetch("status") == "valid" ? 0 : 1
  end
end

exit SemanticDiffEvidenceCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
