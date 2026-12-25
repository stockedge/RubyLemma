#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/shared_misconception"

# AXON-03 CLI for recording evidence, inspecting dependency independence, and
# running the standalone proof oracle.
module SharedMisconceptionCLI
  SM = RailsFormal::SharedMisconception
  ROOT = File.expand_path("..", __dir__)

  module_function

  def usage(parser)
    parser.banner = <<~USAGE
      Usage:
        shared_misconception.rb verify --plan PATH [--timeout SECONDS] [--output PATH]
        shared_misconception.rb graph --plan PATH [--output PATH]
        shared_misconception.rb proof-check --plan PATH [--output PATH]
    USAGE
  end

  def run(argv)
    options = {}
    parser = OptionParser.new do |opts|
      usage(opts)
      opts.on("--plan PATH") { |value| options[:plan] = value }
      opts.on("--timeout SECONDS", Integer) { |value| options[:timeout] = value }
      opts.on("--output PATH") { |value| options[:output] = value }
      opts.on("-h", "--help") do
        puts opts
        return 0
      end
    end
    parser.parse!(argv)
    mode = argv.shift
    raise OptionParser::MissingArgument, "mode (verify|graph|proof-check) is required" unless mode

    result = dispatch(mode, options)
    text = JSON.pretty_generate(result) + "\n"
    if options[:output]
      File.write(options.fetch(:output), text, encoding: "utf-8")
    else
      puts text
    end
    success?(mode, result) ? 0 : 1
  rescue OptionParser::ParseError, SM::Error, Errno::ENOENT, JSON::ParserError => error
    warn "shared_misconception: #{error.message}"
    2
  end

  def dispatch(mode, options)
    raise OptionParser::MissingArgument, "--plan is required" unless options[:plan]

    plan_abs = File.expand_path(options.fetch(:plan), ROOT)
    plan = SM.load_json(plan_abs, "AXON-03 plan")
    case mode
    when "verify"
      SM.verify(root: ROOT, plan_path: plan_abs, plan: plan, timeout_seconds: options[:timeout])
    when "graph"
      SM.validate_plan_shape!(plan)
      {
        "schema_version" => SM::SCHEMA_VERSION,
        "kind" => "axon03_dependency_graph_report",
        "issue_id" => plan.fetch("issue_id"),
        "task_id" => plan.fetch("task_id"),
        "dependency_graph" => SM.dependency_graph(ROOT, plan)
      }
    when "proof-check"
      SM.proof_check(ROOT, plan)
    else
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end
  end

  def success?(mode, result)
    case mode
    when "graph"
      result.dig("dependency_graph", "expectation_independence", "independent") == true
    when "proof-check"
      result.fetch("status") == "passed"
    else
      result["status"] != "rejected" && Array(result["blockers"]).empty?
    end
  end
end

exit SharedMisconceptionCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
