#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "time"
require_relative "../lib/rails_formal/gap_50_release_gate"
require_relative "../lib/rails_formal/g4_release_readiness"

# Issue #50 CLI: GAP.50.1-GAP.50.4 release criteria validation, reproducible
# raw-data evaluation, and same-version report regeneration checks.
module Gap50ReleaseGateCLI
  V = RailsFormal::Gap50ReleaseGate
  ROOT = File.expand_path("..", __dir__)

  module_function

  def usage(parser)
    parser.banner = <<~USAGE
      Usage:
        gap_50_release_gate.rb criteria [--criteria PATH] [--output PATH]
        gap_50_release_gate.rb evaluate --input PATH [--criteria PATH] [--now ISO8601]
                                        [--separate-artificial-mutations] [--output PATH]
        gap_50_release_gate.rb verify-report --input PATH --report PATH [--criteria PATH]
                                             [--output PATH]
        gap_50_release_gate.rb release-readiness [--root PATH] [--output PATH]
    USAGE
  end

  def parse_now(options)
    return Time.now.utc unless options[:now]

    parsed = V.parse_time(options[:now])
    raise OptionParser::InvalidArgument, "--now must be an ISO8601 timestamp" if parsed.nil?

    parsed
  end

  def run(argv)
    options = {}
    parser = OptionParser.new do |opts|
      usage(opts)
      opts.on("--input PATH") { |value| options[:input] = value }
      opts.on("--report PATH") { |value| options[:report] = value }
      opts.on("--criteria PATH") { |value| options[:criteria] = value }
      opts.on("--output PATH") { |value| options[:output] = value }
      opts.on("--now ISO8601") { |value| options[:now] = value }
      opts.on("--root PATH") { |value| options[:root] = value }
      opts.on("--separate-artificial-mutations") { options[:separate] = true }
      opts.on("-h", "--help") do
        puts opts
        return 0
      end
    end
    parser.parse!(argv)
    mode = argv.shift
    raise OptionParser::MissingArgument, "mode (criteria|evaluate|verify-report|release-readiness) is required" unless mode

    result = dispatch(mode, options)
    if %w[missing_file invalid_json].include?(result["reason"])
      warn "gap_50_release_gate: #{result['reason']}: #{result['detail']}"
      return 2
    end

    text = "#{JSON.pretty_generate(result)}\n"
    if options[:output]
      File.write(options.fetch(:output), text, encoding: "utf-8")
    else
      puts text
    end
    %w[verified evaluated passed].include?(result["status"]) ? 0 : 1
  rescue OptionParser::ParseError => error
    warn "gap_50_release_gate: #{error.message}"
    2
  rescue V::CheckError => error
    warn "gap_50_release_gate: #{error.reason}: #{error.message}"
    2
  end

  def dispatch(mode, options)
    case mode
    when "criteria"
      criteria = V.load_criteria(root: ROOT, criteria_path: options[:criteria])
      {
        "schema_version" => V::SCHEMA_VERSION,
        "kind" => "rails_formal_gap50_criteria_check",
        "status" => "verified",
        "issue_id" => V::ISSUE_ID,
        "criteria_version" => criteria.fetch("criteria_version"),
        "criteria_sha256" => V.digest_json(criteria),
        "area_count" => criteria.fetch("areas").length,
        "area_ids" => criteria.fetch("areas").map { |area| area.fetch("id") },
        "work_ids" => criteria.fetch("work_ids"),
        "metric_count" => criteria.fetch("criteria").values.sum { |entry| entry.fetch("metrics").length },
        "non_claims" => criteria.fetch("non_claims")
      }
    when "evaluate"
      raise OptionParser::MissingArgument, "--input PATH is required for evaluate" unless options[:input]

      V.evaluate_file(
        options.fetch(:input),
        root: ROOT,
        criteria_path: options[:criteria],
        now: parse_now(options),
        separate_artificial_mutations: options[:separate] == true
      )
    when "verify-report"
      raise OptionParser::MissingArgument, "--input PATH is required for verify-report" unless options[:input]
      raise OptionParser::MissingArgument, "--report PATH is required for verify-report" unless options[:report]

      V.verify_regeneration_files(
        options.fetch(:input),
        options.fetch(:report),
        root: ROOT,
        criteria_path: options[:criteria]
      )
    when "release-readiness"
      RailsFormal::G4ReleaseReadiness.evaluate(root: options[:root] || ROOT)
    else
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end
  end
end

exit Gap50ReleaseGateCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
