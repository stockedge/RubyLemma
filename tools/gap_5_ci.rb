#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/gap_5_ci_recovery"

# Issue #5 CLI:
#   classify  - GAP.5.1 run/job failure classification
#   reconcile - GAP.5.2 required-job manifest-vs-execution reconciliation
#   stability - GAP.5.3 flaky/retry/cacheless aggregation and #84 expiry report
module Gap5CiCLI
  V = RailsFormal::Gap5CiRecovery
  ROOT = File.expand_path("..", __dir__)

  module_function

  def usage(parser)
    parser.banner = <<~USAGE
      Usage:
        gap_5_ci.rb classify  [--snapshot PATH] [--sha HEX] [--event NAME]
                              [--diagnostic PATH] [--output PATH]
        gap_5_ci.rb reconcile [--input PATH] [--snapshot PATH] [--sha HEX]
                              [--required-job ID]... [--optional-job ID]...
                              [--output PATH]
        gap_5_ci.rb stability [--input PATH] [--sha HEX] [--seed INTEGER]
                              [--assurance] [--output PATH]
    USAGE
  end

  def resolve_path(path, default_relative = nil)
    return File.expand_path(default_relative, ROOT) if path.nil? && default_relative
    return nil if path.nil?

    File.expand_path(path.to_s)
  end

  def parse_seed(value)
    return nil if value.nil? || value.to_s.strip.empty?
    raise OptionParser::InvalidArgument, "--seed must be an integer" unless value.to_s.strip.match?(/\A-?\d+\z/)

    Integer(value)
  end

  def emit(result, output_path)
    text = "#{JSON.pretty_generate(result)}\n"
    if output_path
      File.write(output_path, text, encoding: "utf-8")
    else
      puts text
    end
  end

  def run(argv)
    options = { required_jobs: [], optional_jobs: [] }
    parser = OptionParser.new do |opts|
      usage(opts)
      opts.on("--snapshot PATH") { |value| options[:snapshot] = value }
      opts.on("--input PATH") { |value| options[:input] = value }
      opts.on("--sha HEX") { |value| options[:sha] = value }
      opts.on("--event NAME") { |value| options[:event] = value }
      opts.on("--seed INTEGER") { |value| options[:seed] = value }
      opts.on("--diagnostic PATH") { |value| options[:diagnostic] = value }
      opts.on("--required-job ID") { |value| options[:required_jobs] << value }
      opts.on("--optional-job ID") { |value| options[:optional_jobs] << value }
      opts.on("--assurance") { options[:assurance] = true }
      opts.on("--output PATH") { |value| options[:output] = value }
      opts.on("-h", "--help") do
        puts opts
        return 0
      end
    end
    parser.parse!(argv)
    mode = argv.shift
    raise OptionParser::MissingArgument, "mode (classify|reconcile|stability) is required" unless mode

    result = dispatch(mode, options)
    emit(result, options[:output])
    passing = case mode
              when "classify" then result["status"] == "verified"
              when "reconcile" then result["status"] == "passed"
              when "stability" then result["status"] == "verified"
              else false
              end
    passing ? 0 : 1
  rescue OptionParser::ParseError => error
    warn "gap_5_ci: #{error.message}"
    2
  rescue V::InvalidInput => error
    warn "gap_5_ci: #{error.message}"
    2
  end

  def dispatch(mode, options)
    case mode
    when "classify"
      snapshot_path = resolve_path(options[:snapshot], V::DEFAULT_SNAPSHOT_PATH)
      snapshot = V.load_json(snapshot_path, "CI run snapshot")
      diagnostic = if options[:diagnostic]
                     V.load_json(resolve_path(options[:diagnostic]), "diagnostic run")
                   end
      result = V.classify_snapshot(
        snapshot,
        sha: options[:sha] || V::DEFAULT_SHA,
        event: options[:event] || V::DEFAULT_EVENT,
        diagnostic_run: diagnostic
      )
      if diagnostic && result.dig("diagnostic_run", "status") == "rejected"
        result = result.merge(
          "status" => "rejected",
          "reason" => "diagnostic run record is incomplete: #{result.dig('diagnostic_run', 'reason')}"
        )
      end
      result
    when "reconcile"
      input_path = resolve_path(options[:input])
      snapshot_path = resolve_path(options[:snapshot], options[:input] ? nil : V::DEFAULT_SNAPSHOT_PATH)
      path = input_path || snapshot_path
      raise OptionParser::MissingArgument, "--input or --snapshot is required" unless path

      document = V.load_json(path, "reconciliation input")
      sha = options[:sha]
      if sha.nil? && !options[:input]
        sha = V::DEFAULT_SHA
      end
      required = options[:required_jobs].empty? ? nil : options[:required_jobs]
      optional = options[:optional_jobs].empty? ? nil : options[:optional_jobs]
      V.reconcile_required_jobs(
        document,
        expected_sha: sha,
        required_jobs: required,
        optional_jobs: optional
      )
    when "stability"
      path = resolve_path(options[:input])
      raise OptionParser::MissingArgument, "--input is required" unless path

      document = V.load_json(path, "stability input")
      V.analyze_stability(
        document,
        target_sha: options[:sha],
        target_seed: parse_seed(options[:seed]),
        root: ROOT,
        include_assurance: options[:assurance] == true
      )
    else
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end
  end
end

exit Gap5CiCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
