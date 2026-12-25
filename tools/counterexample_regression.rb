#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/counterexample_regression"

module CounterexampleRegressionCLI
  module_function

  USAGE = <<~TEXT
    Usage:
      ruby tools/counterexample_regression.rb verify [--root PATH] [--catalog PATH]
                                                     [--execute] [--timeout SECONDS]
                                                     [--output PATH]
      ruby tools/counterexample_regression.rb --help

    Issue #37 RF37.W3: validate the saved neutral counterexample records in the
    Issue #199 defect portfolio, and with --execute replay the saved SQLite DB
    states through the independent RSpec regression and subprocess oracle plus
    the existing RF37.W1/RF37.W2 regressions. The report binds RF.37.C1 to
    #84/#95 and the related issues without claiming a kernel proof or close
    eligibility.

    Exit codes: 0 valid/verified, 1 invalid or failed execution, 2 invalid options, 124 timeout.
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
      warn "counterexample_regression: unknown command #{command.inspect}"
      warn USAGE
      return 2
    end

    options = {
      root: Dir.pwd,
      catalog: nil,
      execute: false,
      timeout: 120,
      output: nil
    }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/counterexample_regression.rb verify [--root PATH] [--catalog PATH] [--execute] [--timeout SECONDS] [--output PATH]"
      opts.on("--root PATH", "Repository root (default: current directory)") { |value| options[:root] = File.expand_path(value) }
      opts.on("--catalog PATH", "Catalog path relative to root or absolute") { |value| options[:catalog] = value }
      opts.on("--execute", "Run independent RSpec, DB replay, and RF37.W1/W2 regressions") { options[:execute] = true }
      opts.on("--timeout SECONDS", Integer, "Per-command timeout in seconds") do |value|
        raise OptionParser::InvalidArgument, "timeout must be a positive integer" unless value.positive?

        options[:timeout] = value
      end
      opts.on("--output PATH", "Write the JSON report to PATH") { |value| options[:output] = File.expand_path(value) }
      opts.on("-h", "--help", "Show this help") do
        puts opts
        return 0
      end
    end
    parser.parse!(args)
    raise OptionParser::InvalidArgument, "unexpected positional arguments: #{args.join(' ')}" unless args.empty?

    report = RailsFormal::CounterexampleRegression.verify(
      root: options.fetch(:root),
      catalog_path: options[:catalog],
      execute: options.fetch(:execute),
      timeout_seconds: options.fetch(:timeout)
    )
    if options[:output]
      File.write(options[:output], JSON.pretty_generate(report) + "\n")
    end
    puts JSON.generate(report)
    0
  rescue OptionParser::ParseError => error
    warn "counterexample_regression: #{error.message}"
    warn USAGE
    2
  rescue RailsFormal::CounterexampleRegression::InvalidCatalog => error
    puts JSON.generate(
      "schema_version" => 1,
      "kind" => "rails_formal_counterexample_regression_verification",
      "status" => "invalid",
      "error" => error.message
    )
    warn "counterexample_regression: #{error.message}"
    1
  end
end

exit(CounterexampleRegressionCLI.run(ARGV)) if $PROGRAM_NAME == __FILE__
