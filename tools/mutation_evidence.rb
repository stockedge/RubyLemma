#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "time"
require_relative "../lib/rails_formal/mutation_evidence"

module MutationEvidenceCLI
  module_function

  USAGE = <<~TEXT
    Usage:
      ruby tools/mutation_evidence.rb verify [--root PATH] [--plan PATH]
                                             [--output PATH] [--timeout SECONDS]
      ruby tools/mutation_evidence.rb --help

    Commands:
      verify   Execute the RF38.W3 neutral mutation plan, independent approved
               expectation probe, and MutationCohort, then verify per-method
               incremental detection, extracted minimal witnesses, #199/#47
               bindings, and #84/#95 evidence fields. Exit codes: 0 valid,
               2 rejected/invalid, 3 incomplete, 1 unexpected error.

    The plan is repository-relative and contains no absolute workstation paths.
    Neutral fixtures only; no GitHub mutation or customer data.
  TEXT

  def run(argv)
    args = argv.dup
    command = args.shift
    if command.nil?
      warn USAGE
      return 2
    end
    if %w[-h --help help].include?(command)
      puts USAGE
      return 0
    end
    unless command == "verify"
      warn "mutation_evidence: unknown command #{command.inspect}"
      warn USAGE
      return 2
    end

    options = {
      root: Dir.pwd,
      plan: RailsFormal::MutationEvidence::DEFAULT_PLAN || "rails_formal/evidence/rf38_w3_plan.json",
      output: nil,
      timeout: nil,
      help: false
    }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/mutation_evidence.rb verify [--root PATH] [--plan PATH] [--output PATH] [--timeout SECONDS]"
      opts.on("--root PATH", "Repository root (default: current directory)") { |value| options[:root] = File.expand_path(value) }
      opts.on("--plan PATH", "RF38.W3 plan path relative to root or absolute") { |value| options[:plan] = value }
      opts.on("--output PATH", "Write the evidence JSON to this path") { |value| options[:output] = value }
      opts.on("--timeout SECONDS", Integer, "Per-command timeout in seconds") { |value| options[:timeout] = value }
      opts.on("-h", "--help", "Show this help") { options[:help] = true }
    end
    parser.parse!(args)
    if options[:help]
      puts parser
      return 0
    end
    raise OptionParser::InvalidArgument, "unexpected positional arguments: #{args.join(' ')}" unless args.empty?
    raise OptionParser::InvalidArgument, "--timeout must be positive" if options[:timeout] && !options[:timeout].positive?

    root = File.expand_path(options.fetch(:root))
    plan_path = absolute_from(options.fetch(:plan), root)
    report = RailsFormal::MutationEvidence.verify(
      root: root,
      plan_path: plan_path,
      timeout_seconds: options[:timeout],
      now: Time.now.utc
    )
    json = JSON.pretty_generate(report) + "\n"
    if options[:output]
      output = absolute_from(options.fetch(:output), root)
      File.write(output, json)
    else
      puts json
    end
    case report.fetch("status")
    when "valid"
      0
    when "incomplete"
      warn "mutation_evidence: incomplete: #{report.fetch('reason')}"
      3
    else
      warn "mutation_evidence: rejected: #{report.fetch('reason')}"
      2
    end
  rescue OptionParser::ParseError => error
    warn "mutation_evidence: #{error.message}"
    warn USAGE
    2
  rescue RailsFormal::MutationEvidence::InvalidPlan => error
    puts JSON.generate(
      "schema_version" => 1,
      "kind" => RailsFormal::MutationEvidence::KIND,
      "status" => "rejected",
      "reason" => error.message,
      "blockers" => [error.message]
    )
    warn "mutation_evidence: #{error.message}"
    2
  rescue StandardError => error
    warn "mutation_evidence: unexpected error: #{error.class}: #{error.message}"
    1
  end

  def absolute_from(path, root)
    return File.expand_path(path) if File.absolute_path?(path)

    File.expand_path(path, root)
  end
end

exit(MutationEvidenceCLI.run(ARGV)) if $PROGRAM_NAME == __FILE__
