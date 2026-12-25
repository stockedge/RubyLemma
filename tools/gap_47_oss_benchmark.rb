#!/usr/bin/env ruby
# frozen_string_literal: true

require "fileutils"
require "json"
require "optparse"
require_relative "../lib/rails_formal/gap_47_oss_benchmark"

# Issue #47 CLI: GAP.47 independent OSS benchmark registry and same-target /
# same-budget method comparison. External OSS acquisition is never fabricated;
# the default status report is honestly unmeasured/not_run.
module Gap47OssBenchmarkCLI
  V = RailsFormal::Gap47OssBenchmark

  module_function

  def usage
    <<~USAGE
      Usage:
        gap_47_oss_benchmark.rb --help
        gap_47_oss_benchmark.rb status [options]
          --registry PATH           Real OSS registry JSON (default: honest not_run registry)
          --neutral-fixtures        Include deterministic neutral fixture regression comparison
          --require-target          Exit 1 unless real OSS 5 apps / 100 items target is actually met
          --output PATH             Write JSON report to PATH
        gap_47_oss_benchmark.rb registry --input PATH [options]
          --input PATH              Registry JSON to validate
          --require-target          Exit 1 unless real OSS 5 apps / 100 items target is actually met
          --output PATH             Write JSON report to PATH
        gap_47_oss_benchmark.rb compare (--input PATH | --fixture) [options]
          --input PATH              JSON with targets, rows, budget, optional scope and registry
          --fixture                 Use the explicit neutral_fixture regression dataset (never real OSS)
          --registry PATH           Optional registry JSON for target claim assessment
          --require-target          Exit 1 unless real OSS 5 apps / 100 items target is actually met
          --output PATH             Write JSON report to PATH
      Exit codes: 0 report produced, 1 --require-target unmet, 2 invalid input/contamination.
    USAGE
  end

  def read_json(path)
    expanded = File.expand_path(path.to_s)
    parsed = JSON.parse(File.binread(expanded))
    unless parsed.is_a?(Hash)
      raise V::InvalidInput, "input JSON must be an object"
    end

    parsed
  rescue Errno::ENOENT, Errno::EACCES, IOError => error
    raise V::InvalidInput, "cannot read input: #{error.class}: #{error.message}"
  rescue JSON::ParserError => error
    raise V::InvalidInput, "invalid JSON input: #{error.message}"
  end

  def emit_report(report, output_path)
    text = "#{JSON.pretty_generate(report)}\n"
    if output_path
      expanded = File.expand_path(output_path.to_s)
      FileUtils.mkdir_p(File.dirname(expanded))
      File.write(expanded, text, encoding: "utf-8")
    else
      puts text
    end
  end

  def build_parser(mode, options)
    OptionParser.new do |opts|
      opts.banner = usage
      opts.on("--registry PATH", "Registry JSON path") { |value| options[:registry] = value }
      opts.on("--input PATH", "Input JSON path") { |value| options[:input] = value }
      opts.on("--fixture", "Use neutral fixture dataset") { options[:fixture] = true }
      opts.on("--neutral-fixtures", "Include neutral fixture comparison in status") do
        options[:neutral_fixtures] = true
      end
      opts.on("--require-target", "Exit 1 when real OSS target is not actually met") do
        options[:require_target] = true
      end
      opts.on("--output PATH", "JSON output path") { |value| options[:output] = value }
      opts.on("-h", "--help", "Show this help") { options[:help] = true }
    end
  end

  def run(argv)
    argv = argv.dup
    if argv.empty?
      warn usage
      return 2
    end
    if %w[-h --help help].include?(argv.first)
      puts usage
      return 0
    end

    mode = argv.shift
    unless %w[status registry compare].include?(mode)
      warn "gap_47_oss_benchmark: unknown mode #{mode.inspect}"
      warn usage
      return 2
    end

    options = { mode: mode }
    parser = build_parser(mode, options)
    begin
      parser.parse!(argv)
    rescue OptionParser::ParseError => error
      warn "gap_47_oss_benchmark: #{error.message}"
      return 2
    end
    if options[:help]
      puts parser
      return 0
    end
    unless argv.empty?
      warn "gap_47_oss_benchmark: unexpected arguments: #{argv.join(' ')}"
      return 2
    end

    report = case mode
    when "status"
      if options[:input]
        raise V::InvalidInput, "status does not accept --input; use --registry"
      end
      if options[:fixture]
        raise V::InvalidInput, "status does not accept --fixture; use --neutral-fixtures"
      end
      registry = options[:registry] ? read_json(options.fetch(:registry)) : V.default_external_registry
      fixture_comparison = options[:neutral_fixtures] ? V.neutral_fixture_comparison : nil
      V.build_report(registry: registry, neutral_fixture: fixture_comparison)
    when "registry"
      raise V::InvalidInput, "registry requires --input PATH" unless options[:input]
      if options[:fixture] || options[:neutral_fixtures]
        raise V::InvalidInput, "registry does not accept fixture options"
      end
      registry = read_json(options.fetch(:input))
      V.build_report(registry: registry)
    when "compare"
      if options[:fixture] && options[:input]
        raise V::InvalidInput, "compare accepts either --input or --fixture, not both"
      end
      if !options[:fixture] && !options[:input]
        raise V::InvalidInput, "compare requires --input PATH or --fixture"
      end
      if options[:neutral_fixtures]
        raise V::InvalidInput, "compare does not accept --neutral-fixtures; use --fixture"
      end

      payload = if options[:fixture]
        V.neutral_fixture_payload
      else
        read_json(options.fetch(:input))
      end
      scope = payload["scope"] || "real_oss"
      budget = payload["budget"]
      raise V::InvalidInput, "input JSON missing budget" if budget.nil?

      comparison = V.compare(
        rows: payload["rows"],
        targets: payload["targets"],
        budget: budget,
        scope: scope
      )
      registry = if options[:registry]
        read_json(options.fetch(:registry))
      elsif payload["registry"].is_a?(Hash)
        payload["registry"]
      else
        V.default_external_registry
      end
      V.build_report(registry: registry, comparison: comparison)
    end

    emit_report(report, options[:output])
    if options[:require_target] && report["real_oss_target_claim"] != true
      1
    else
      0
    end
  rescue V::InvalidInput => error
    warn "gap_47_oss_benchmark: #{error.message}"
    2
  rescue SystemCallError, IOError => error
    warn "gap_47_oss_benchmark: #{error.class}: #{error.message}"
    2
  end
end

exit Gap47OssBenchmarkCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
