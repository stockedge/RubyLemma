#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "time"

module DefectEvaluationCLI
  module_function

  USAGE = <<~TEXT
    Usage:
      ruby tools/defect_evaluation.rb verify [--root PATH] [--plan PATH]
                                             [--execute] [--timeout SECONDS]
                                             [--seed N] [--trials N]
                                             [--output PATH]
      ruby tools/defect_evaluation.rb --help

    Commands:
      verify   Validate the W-RF02.4 fixed/holdout defect evaluation plan,
               catalog digests, cohort separation, method independence, and
               #47/#185 bindings. --execute runs both independent detection
               methods against fixed and unknown holdout cohorts, measures
               recall/false positives/unknown/recurrence prevention/fix time,
               and runs generated RSpec recurrence checks.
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
      warn "defect_evaluation: unknown command #{command.inspect}"
      warn USAGE
      return 2
    end

    options = {
      root: Dir.pwd,
      plan: "rails_formal/evidence/rf02_w4_plan.json",
      execute: false,
      timeout: 120,
      seed: nil,
      trials: nil,
      output: nil,
      help: false
    }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/defect_evaluation.rb verify [--root PATH] [--plan PATH] [--execute] [--timeout SECONDS] [--seed N] [--trials N] [--output PATH]"
      opts.on("--root PATH", "Repository root (default: current directory)") { |value| options[:root] = File.expand_path(value) }
      opts.on("--plan PATH", "Evaluation plan path relative to root or absolute") { |value| options[:plan] = value }
      opts.on("--execute", "Execute independent methods and recurrence checks") { options[:execute] = true }
      opts.on("--timeout SECONDS", Integer, "Per-subprocess timeout in seconds") { |value| options[:timeout] = value }
      opts.on("--seed N", Integer, "Deterministic PBT seed override") { |value| options[:seed] = value }
      opts.on("--trials N", Integer, "Seeded PBT trials per defect (minimum 100)") { |value| options[:trials] = value }
      opts.on("--output PATH", "Write JSON report to this path") { |value| options[:output] = value }
      opts.on("-h", "--help", "Show this help") { options[:help] = true }
    end
    parser.parse!(args)
    if options[:help]
      puts parser
      return 0
    end
    raise OptionParser::InvalidArgument, "unexpected positional arguments: #{args.join(' ')}" unless args.empty?

    require_relative "../lib/rails_formal/defect_evaluation"
    root = File.expand_path(options.fetch(:root))
    plan_path = options.fetch(:plan)
    plan_abs = if File.absolute_path?(plan_path)
      File.expand_path(plan_path)
    else
      File.expand_path(plan_path, root)
    end
    report = RailsFormal::DefectEvaluation.verify(
      root: root,
      plan_path: plan_abs,
      execute: options.fetch(:execute),
      timeout: options.fetch(:timeout),
      seed: options[:seed],
      trials: options[:trials],
      output_path: options[:output]
    )
    puts JSON.pretty_generate(report)
    %w[validated valid].include?(report.fetch("status")) ? 0 : 1
  rescue OptionParser::ParseError => error
    warn "defect_evaluation: #{error.message}"
    warn USAGE
    2
  rescue RailsFormal::DefectEvaluation::InvalidPlan => error
    puts JSON.generate(
      "schema_version" => 1,
      "kind" => "rails_formal_defect_evaluation",
      "status" => "invalid",
      "error" => error.message
    )
    warn "defect_evaluation: #{error.message}"
    1
  rescue ArgumentError => error
    warn "defect_evaluation: invalid option value: #{error.message}"
    warn USAGE
    2
  end
end

exit(DefectEvaluationCLI.run(ARGV)) if $PROGRAM_NAME == __FILE__
