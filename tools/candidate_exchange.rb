#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/candidate_exchange"

# AXON-04 CLI for replaying recorded candidate providers through the fixed
# AXON-01 checker and retry runner.
module CandidateExchangeCLI
  CE = RailsFormal::CandidateExchange

  module_function

  def usage(parser)
    parser.banner = <<~USAGE
      Usage:
        candidate_exchange.rb replay --plan PATH --responses PATH --scenario ID --provider-id ID [--output PATH]
        candidate_exchange.rb suite --plan PATH --responses PATH --scenario ID [--output PATH]
    USAGE
  end

  def run(argv)
    options = {}
    parser = OptionParser.new do |opts|
      usage(opts)
      opts.on("--plan PATH") { |value| options[:plan] = value }
      opts.on("--responses PATH") { |value| options[:responses] = value }
      opts.on("--scenario ID") { |value| options[:scenario] = value }
      opts.on("--provider-id ID") { |value| options[:provider_id] = value }
      opts.on("--output PATH") { |value| options[:output] = value }
      opts.on("-h", "--help") do
        puts opts
        return 0
      end
    end
    parser.parse!(argv)
    mode = argv.shift
    raise OptionParser::MissingArgument, "mode (replay|suite) is required" unless mode
    unless %w[replay suite].include?(mode)
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end

    raise OptionParser::MissingArgument, "--plan is required" unless options[:plan]
    raise OptionParser::MissingArgument, "--responses is required" unless options[:responses]
    raise OptionParser::MissingArgument, "--scenario is required" unless options[:scenario]
    if mode == "replay"
      raise OptionParser::MissingArgument, "--provider-id is required for replay" unless options[:provider_id]
    elsif options[:provider_id]
      raise OptionParser::InvalidArgument, "--provider-id is only valid for replay"
    end

    plan = CE.load_plan(options.fetch(:plan))
    responses = CE.load_recorded_document(options.fetch(:responses))
    result = CE.replay_plan(
      plan: plan,
      recorded_document: responses,
      scenario_id: options.fetch(:scenario),
      provider_id: options[:provider_id]
    )
    text = JSON.pretty_generate(result) + "\n"
    if options[:output]
      File.write(options.fetch(:output), text, encoding: "utf-8")
    else
      puts text
    end
    accepted?(mode, result) ? 0 : 1
  rescue OptionParser::ParseError, Errno::ENOENT, JSON::ParserError, CE::Error => error
    warn "candidate_exchange: #{error.message}"
    2
  end

  def accepted?(mode, result)
    if mode == "replay"
      result.fetch("status") == "accepted"
    else
      result.fetch("status") == "accepted" &&
        result.fetch("sessions").all? { |session| session.fetch("status") == "accepted" }
    end
  end
end

exit CandidateExchangeCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
