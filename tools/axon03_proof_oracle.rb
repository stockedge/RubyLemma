#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/shared_misconception"

# AXON-03 proof oracle adapter. It checks the current specification,
# implementation predicate, precondition satisfiability, and required
# observation set, then emits the structured pbt_json shape consumed by the
# #38 MutationRunner.
module Axon03ProofOracle
  SM = RailsFormal::SharedMisconception

  module_function

  def usage(parser)
    parser.banner = <<~USAGE
      Usage:
        axon03_proof_oracle.rb --plan PATH
    USAGE
  end

  def run(argv)
    options = {}
    parser = OptionParser.new do |opts|
      usage(opts)
      opts.on("--plan PATH") { |value| options[:plan] = value }
      opts.on("--output PATH") { |value| options[:output] = value }
      opts.on("-h", "--help") do
        puts opts
        return 0
      end
    end
    parser.parse!(argv)
    raise OptionParser::MissingArgument, "--plan is required" unless options[:plan]

    root = File.expand_path("..", __dir__)
    plan_abs = File.expand_path(options.fetch(:plan), root)
    plan = SM.load_json(plan_abs, "AXON-03 plan")
    document = SM.proof_check(root, plan)
    text = JSON.pretty_generate(document) + "\n"
    if options[:output]
      File.write(options.fetch(:output), text, encoding: "utf-8")
    else
      puts text
    end
    document["status"] == "passed" ? 0 : 1
  rescue OptionParser::ParseError, SM::Error, Errno::ENOENT, JSON::ParserError => error
    warn "axon03_proof_oracle: #{error.message}"
    2
  end
end

exit Axon03ProofOracle.run(ARGV) if $PROGRAM_NAME == __FILE__
