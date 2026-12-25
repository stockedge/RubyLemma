#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "time"
require_relative "../lib/rails_formal/defect_regression"

module DefectRegressionCLI
  module_function

  USAGE = <<~TEXT
    Usage:
      ruby tools/defect_regression.rb verify [--root PATH] [--catalog PATH]
                                             [--execute] [--timeout SECONDS]
                                             [--pbt-trials N] [--seed N]
                                             [--max-attempts N] [--rspec-dir PATH]
      ruby tools/defect_regression.rb --help

    Commands:
      verify   Validate the versioned W-RF02.3 neutral buggy/fixed defect
               regression catalog, digest bindings, environment pins, and
               priority catalog linkage. --execute additionally runs every
               pair through buggy/fixed oracle replay, independent normal
               controls, RF37 counterexample minimization, generated failing
               RSpec on buggy/fixed modes, and seeded fixed-mode PBT.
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
      warn "defect_regression: unknown command #{command.inspect}"
      warn USAGE
      return 2
    end

    options = {
      root: Dir.pwd,
      catalog: RailsFormal::DefectRegression::DEFAULT_CATALOG,
      execute: false,
      timeout: 120,
      pbt_trials: 120,
      seed: 20261215,
      max_attempts: 500,
      rspec_dir: nil,
      help: false
    }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/defect_regression.rb verify [--root PATH] [--catalog PATH] [--execute] [--timeout SECONDS] [--pbt-trials N] [--seed N] [--max-attempts N] [--rspec-dir PATH]"
      opts.on("--root PATH", "Repository root (default: current directory)") { |value| options[:root] = File.expand_path(value) }
      opts.on("--catalog PATH", "Catalog path relative to root or absolute") { |value| options[:catalog] = value }
      opts.on("--execute", "Execute every buggy/fixed regression pipeline") { options[:execute] = true }
      opts.on("--timeout SECONDS", Integer, "Per-subprocess execution timeout in seconds") { |value| options[:timeout] = value }
      opts.on("--pbt-trials N", Integer, "Seeded PBT trials per pair (minimum 100)") { |value| options[:pbt_trials] = value }
      opts.on("--seed N", Integer, "Deterministic PBT/minimization seed") { |value| options[:seed] = value }
      opts.on("--max-attempts N", Integer, "RF37 minimization attempt budget") { |value| options[:max_attempts] = value }
      opts.on("--rspec-dir PATH", "Persist generated RSpec files under this directory") { |value| options[:rspec_dir] = value }
      opts.on("-h", "--help", "Show this help") { options[:help] = true }
    end
    parser.parse!(args)
    if options[:help]
      puts parser
      return 0
    end
    raise OptionParser::InvalidArgument, "unexpected positional arguments: #{args.join(' ')}" unless args.empty?

    root = File.expand_path(options.fetch(:root))
    catalog_path = options.fetch(:catalog)
    catalog_abs = if File.absolute_path?(catalog_path)
      File.expand_path(catalog_path)
    else
      File.expand_path(catalog_path, root)
    end
    report = RailsFormal::DefectRegression.verify(
      root: root,
      catalog_path: catalog_abs,
      execute: options.fetch(:execute),
      timeout: options.fetch(:timeout),
      pbt_trials: options.fetch(:pbt_trials),
      pbt_seed: options.fetch(:seed),
      max_attempts: options.fetch(:max_attempts),
      rspec_dir: options[:rspec_dir]
    )
    puts JSON.pretty_generate(report)
    0
  rescue OptionParser::ParseError => error
    warn "defect_regression: #{error.message}"
    warn USAGE
    2
  rescue RailsFormal::DefectRegression::InvalidCatalog => error
    puts JSON.generate(
      "schema_version" => 1,
      "kind" => "rails_formal_defect_regression_verification",
      "status" => "invalid",
      "error" => error.message
    )
    warn "defect_regression: #{error.message}"
    1
  rescue ArgumentError => error
    warn "defect_regression: invalid option value: #{error.message}"
    warn USAGE
    2
  end
end

exit(DefectRegressionCLI.run(ARGV)) if $PROGRAM_NAME == __FILE__
