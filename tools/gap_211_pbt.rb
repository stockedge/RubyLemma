#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/gap_211_pbt_reliability"

# Issue #211 CLI for PBT distribution audit, coverage-guided generation,
# metamorphic relation checks, generated regression execution, and replay
# stability / flaky isolation.
module Gap211PbtCLI
  V = RailsFormal::Gap211PbtReliability
  ROOT = File.expand_path("..", __dir__)

  module_function

  def usage(parser)
    parser.banner = <<~USAGE
      Usage:
        gap_211_pbt.rb audit [--domain NAME] [--trials N] [--seed N] [--output PATH]
        gap_211_pbt.rb coverage [--budget N] [--seed N] [--output PATH]
        gap_211_pbt.rb metamorphic [--seed N] [--output PATH]
        gap_211_pbt.rb regression [--seed N] [--replay-count N] [--output PATH]
        gap_211_pbt.rb verify [--seed N] [--trials N] [--budget N] [--replay-count N]
                              [--output PATH]
        gap_211_pbt.rb --help
      Domains: #{RailsFormal::Gap211PbtReliability::DOMAIN_NAMES.join(', ')}
    USAGE
  end

  def positive_integer!(value, name)
    raise OptionParser::InvalidArgument, "#{name} must be a positive integer" unless
      value.is_a?(Integer) && value.positive?

    value
  end

  def run(argv)
    options = { seed: V::DEFAULT_SEED, budget: 60, replay_count: V::DEFAULT_REPLAY_COUNT }
    parser = OptionParser.new do |opts|
      usage(opts)
      opts.on("--domain NAME", String) { |value| options[:domain] = value }
      opts.on("--trials N", Integer) { |value| options[:trials] = positive_integer!(value, "--trials") }
      opts.on("--budget N", Integer) { |value| options[:budget] = positive_integer!(value, "--budget") }
      opts.on("--seed N", Integer) { |value| options[:seed] = value }
      opts.on("--replay-count N", Integer) do |value|
        options[:replay_count] = positive_integer!(value, "--replay-count")
      end
      opts.on("--output PATH", String) { |value| options[:output] = value }
      opts.on("-h", "--help") do
        puts opts
        return 0
      end
    end
    parser.parse!(argv)
    mode = argv.shift
    raise OptionParser::MissingArgument, "mode (audit|coverage|metamorphic|regression|verify) is required" unless mode
    raise OptionParser::InvalidArgument, "unexpected argument #{argv.first.inspect}" unless argv.empty?

    if options[:domain] && mode != "audit"
      raise OptionParser::InvalidArgument, "--domain is only valid with audit"
    end
    if options[:domain] && !V::DOMAIN_NAMES.include?(options[:domain])
      raise OptionParser::InvalidArgument,
            "unknown domain #{options[:domain].inspect}; expected #{V::DOMAIN_NAMES.join(', ')}"
    end

    result = dispatch(mode, options)
    text = "#{JSON.pretty_generate(result)}\n"
    if options[:output]
      File.write(options.fetch(:output), text, encoding: "utf-8")
    else
      puts text
    end
    result["status"] == "verified" ? 0 : 1
  rescue OptionParser::ParseError => error
    warn "gap_211_pbt: #{error.message}"
    2
  rescue ArgumentError => error
    warn "gap_211_pbt: invalid argument: #{error.message}"
    2
  end

  def dispatch(mode, options)
    case mode
    when "audit"
      if options[:domain]
        report = V.audit_domain(options[:domain], trials: options[:trials], seed: options.fetch(:seed))
        report.merge("issue_id" => V::ISSUE_ID, "feature_id" => V::WORK_IDS.first)
      else
        V.generation_audit_suite(seed: options.fetch(:seed), trials: options[:trials])
      end
    when "coverage"
      V.coverage_comparison(budget: options.fetch(:budget), seed: options.fetch(:seed))
    when "metamorphic"
      V.metamorphic_verification(seed: options.fetch(:seed), root: ROOT)
    when "regression"
      V.regression_verification(seed: options.fetch(:seed),
                                replay_count: options.fetch(:replay_count))
    when "verify"
      V.verify(seed: options.fetch(:seed), trials: options[:trials],
               budget: options.fetch(:budget), replay_count: options.fetch(:replay_count),
               root: ROOT)
    else
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end
  end
end

exit Gap211PbtCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
