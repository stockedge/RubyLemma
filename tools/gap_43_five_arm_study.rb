#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "time"
require_relative "../lib/rails_formal/gap_43_five_arm_study"

# Issue #43 CLI: five-arm study protocol, honest unverified status when human
# study has not run, and raw human-data evaluation that rejects synthetic or
# AI-only promotion.
module Gap43FiveArmStudyCLI
  V = RailsFormal::Gap43FiveArmStudy
  ROOT = File.expand_path("..", __dir__)

  module_function

  def usage(parser)
    parser.banner = <<~USAGE
      Usage:
        gap_43_five_arm_study.rb protocol [--output PATH]
        gap_43_five_arm_study.rb status [--output PATH]
        gap_43_five_arm_study.rb evaluate --input PATH [--now ISO8601] [--output PATH]
    USAGE
  end

  def parse_now(options)
    return Time.now.utc unless options[:now]

    parsed = V.parse_time(options[:now])
    raise OptionParser::InvalidArgument, "--now must be an ISO8601 timestamp" if parsed.nil?

    parsed
  end

  def load_dataset(path)
    unless File.file?(path)
      raise V::CheckError.new("missing_file", "dataset not found: #{path}")
    end

    JSON.parse(File.read(path, encoding: "utf-8"))
  rescue JSON::ParserError => error
    raise V::CheckError.new("invalid_json", "dataset is invalid JSON: #{error.message}")
  end

  def run(argv)
    options = {}
    parser = OptionParser.new do |opts|
      usage(opts)
      opts.on("--input PATH") { |value| options[:input] = value }
      opts.on("--output PATH") { |value| options[:output] = value }
      opts.on("--now ISO8601") { |value| options[:now] = value }
      opts.on("-h", "--help") do
        puts opts
        return 0
      end
    end
    parser.parse!(argv)
    mode = argv.shift
    raise OptionParser::MissingArgument, "mode (protocol|status|evaluate) is required" unless mode

    result = dispatch(mode, options)
    text = "#{JSON.pretty_generate(result)}\n"
    if options[:output]
      File.write(options.fetch(:output), text, encoding: "utf-8")
    else
      puts text
    end
    if %w[verified evaluated].include?(result["status"])
      0
    elsif result["status"] == "unverified"
      0
    else
      1
    end
  rescue OptionParser::ParseError => error
    warn "gap_43_five_arm_study: #{error.message}"
    2
  rescue V::CheckError => error
    warn "gap_43_five_arm_study: #{error.reason}: #{error.message}"
    2
  end

  def dispatch(mode, options)
    case mode
    when "protocol"
      protocol = V.default_protocol
      V.validate_protocol!(protocol)
      {
        "schema_version" => V::SCHEMA_VERSION,
        "kind" => "rails_formal_gap43_protocol_check",
        "status" => "verified",
        "issue_id" => V::ISSUE_ID,
        "protocol_version" => protocol.fetch("protocol_version"),
        "protocol_sha256" => V.digest_json(protocol),
        "arm_count" => protocol.fetch("arms").length,
        "arm_ids" => protocol.fetch("arms").map { |entry| entry.fetch("id") },
        "primary_comparison" => protocol.fetch("primary_comparison"),
        "outcomes" => protocol.fetch("outcomes").keys,
        "non_claims" => protocol.fetch("non_claims"),
        "protocol" => protocol
      }
    when "status"
      V.unverified_report
    when "evaluate"
      raise OptionParser::MissingArgument, "--input PATH is required for evaluate" unless options[:input]

      dataset = load_dataset(options.fetch(:input))
      V.evaluate(dataset, now: parse_now(options))
    else
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end
  end
end

exit Gap43FiveArmStudyCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
