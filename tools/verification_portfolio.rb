#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/verification_portfolio"

module VerificationPortfolioCLI
  module_function

  def run(argv)
    command = argv.shift
    case command
    when "request-run" then request_run(argv)
    when "plan" then plan(argv)
    when "ci" then ci(argv)
    when "pbt" then pbt(argv)
    when "regress" then regress(argv)
    when "oracles" then oracles(argv)
    when "exploration" then exploration(argv)
    when "mutate" then mutate(argv)
    when "mutants" then mutants(argv)
    when "cohort" then cohort(argv)
    when "verify-test" then verify_test(argv)
    else
      warn "Usage: verification_portfolio.rb {request-run|plan|ci|pbt|regress|oracles|exploration|mutate|mutants|cohort|verify-test} [options]"
      2
    end
  rescue OptionParser::ParseError, ArgumentError, KeyError, JSON::ParserError => error
    warn "verification_portfolio: #{error.message}"
    2
  end

  def parse(argv, banner)
    values = { root: Dir.pwd }
    parser = OptionParser.new do |options|
      options.banner = banner
      options.on("--root PATH") { |value| values[:root] = File.expand_path(value) }
      options.on("--input PATH") { |value| values[:input] = File.expand_path(value) }
      options.on("--contract PATH") { |value| values[:contract] = File.expand_path(value) }
      options.on("--output PATH") { |value| values[:output] = File.expand_path(value) }
      options.on("--mutant PATH") { |value| values[:mutant] = File.expand_path(value) }
      options.on("--methods PATH", "JSON object method -> argv array") { |value| values[:methods] = File.expand_path(value) }
      options.on("--markdown PATH") { |value| values[:markdown] = File.expand_path(value) }
      options.on("--strict") { values[:strict] = true }
      options.on("--live-external-certificate", "run the fixed RF33 Lean certificate check") do
        values[:live_external_certificate] = true
      end
      options.on("--property ID") { |value| values[:property] = value }
      options.on("--timeout SECONDS", Float) { |value| values[:timeout] = value }
    end
    parser.parse!(argv)
    raise ArgumentError, "unexpected arguments: #{argv.join(' ')}" unless argv.empty?

    values
  end

  def load(path, label)
    raise ArgumentError, "--#{label} is required" unless path
    raise ArgumentError, "#{label} does not exist: #{path}" unless File.file?(path)

    JSON.parse(File.read(path, encoding: "utf-8"))
  end

  def write(path, value)
    File.write(path, JSON.pretty_generate(value) + "\n") if path
    puts JSON.pretty_generate(value) unless path
  end

  def request_run(argv)
    output = nil
    OptionParser.new { |opts| opts.on("--output PATH") { |value| output = value } }.parse!(argv)
    raise ArgumentError, "request-run takes only --output PATH" unless argv.empty?

    require_relative "../lib/rails_formal/request_portfolio"
    portfolio = RailsFormal::VerificationPortfolio
    root = File.expand_path("..", __dir__)
    registry = portfolio.run_request_portfolio
    report = portfolio.verification_plan(registry, root: root)
    write(output, report)
    report.dig("ci", "strict_exit_code")
  rescue Timeout::Error, SystemCallError => error
    warn "request-run incomplete: #{error.message}"
    2
  end

  def plan(argv)
    options = parse(argv, "Usage: verification_portfolio.rb plan --input REGISTRY.json [--live-external-certificate] [--output PLAN.json]")
    report = RailsFormal::VerificationPortfolio.verification_plan(
      load(options[:input], :input), root: options[:root],
      allow_live_external_certificate: options[:live_external_certificate]
    )
    write(options[:output], report)
    %w[complete complete_with_declared_gaps].include?(report.fetch("status")) ? 0 : 1
  end

  def pbt(argv)
    options = parse(argv, "Usage: verification_portfolio.rb pbt --contract CONTRACT.json --output TEST.rb")
    contract = load(options[:contract], :contract)
    source = RailsFormal::VerificationPortfolio.generate_property_test(contract)
    raise ArgumentError, "--output is required" unless options[:output]

    File.binwrite(options[:output], source)
    puts options[:output]
    0
  end

  def ci(argv)
    options = parse(argv, "Usage: verification_portfolio.rb ci --input REGISTRY.json [--strict] [--live-external-certificate] [--output REPORT.json]")
    report = RailsFormal::VerificationPortfolio.verification_ci(
      load(options[:input], :input), root: options[:root], strict: options[:strict],
      allow_live_external_certificate: options[:live_external_certificate]
    )
    write(options[:output], report)
    report.fetch("exit_code")
  end

  def regress(argv)
    options = parse(argv, "Usage: verification_portfolio.rb regress --contract CONTRACT.json --input REPORT.json --output SPEC.rb")
    contract = load(options[:contract], :contract)
    report = load(options[:input], :input)
    failures = report.fetch("failures")
    raise ArgumentError, "--output is required" unless options[:output]

    File.binwrite(options[:output], RailsFormal::VerificationPortfolio.generate_regression_spec(contract, failures))
    puts options[:output]
    0
  end

  def oracles(argv)
    options = parse(argv, "Usage: verification_portfolio.rb oracles --input ORACLES.json [--output REPORT.json]")
    report = RailsFormal::VerificationPortfolio.oracle_report(load(options[:input], :input))
    write(options[:output], report)
    { "agree" => 0, "incomplete" => 3, "disagree" => 1 }.fetch(report.fetch("status"), 2)
  end

  def exploration(argv)
    options = parse(argv, "Usage: verification_portfolio.rb exploration --input REPORT.json [--output REPORT.json]")
    report = RailsFormal::VerificationPortfolio.exploration_report(load(options[:input], :input))
    write(options[:output], report)
    %w[exhaustively_safe inductively_safe bounded_safe].include?(report.fetch("status")) ? 0 : 1
  end

  def mutate(argv)
    options = parse(argv, "Usage: verification_portfolio.rb mutate --root PATH --mutant MUTANT.json --methods METHODS.json [--output REPORT.json]")
    mutant = load(options[:mutant], :mutant)
    methods = load(options[:methods], :methods)
    report = RailsFormal::VerificationPortfolio::MutationRunner.new(options.fetch(:root)).run(mutant, methods: methods)
    write(options[:output], report)
    report.fetch("status") == "all_killed" ? 0 : 1
  end

  def mutants(argv)
    options = parse(argv, "Usage: verification_portfolio.rb mutants --input CATALOG.json [--output CATALOG.json]")
    report = RailsFormal::VerificationPortfolio::MutationCatalog.expand(load(options[:input], :input))
    write(options[:output], report)
    report.fetch("status") == "complete" ? 0 : 1
  end

  def cohort(argv)
    options = parse(argv, "Usage: verification_portfolio.rb cohort --root PATH --input CATALOG.json --methods METHODS.json [--output REPORT.json]")
    catalog = load(options[:input], :input)
    methods = load(options[:methods], :methods)
    report = RailsFormal::VerificationPortfolio::MutationCohort.new(options.fetch(:root)).run(
      mutants: catalog.fetch("mutants"), methods: methods
    )
    write(options[:output], report)
    report.fetch("status") == "complete" ? 0 : 1
  end

  def verify_test(argv)
    options = parse(argv, "Usage: verification_portfolio.rb verify-test --root PATH --input REGISTRY.json --property ID [--timeout SECONDS] [--output REPORT.json]")
    raise ArgumentError, "--property is required" unless options[:property]
    report = RailsFormal::VerificationPortfolio.run_normal_test_evidence(
      load(options[:input], :input), property_id: options[:property],
      root: options[:root], timeout_seconds: options.fetch(:timeout, 30)
    )
    write(options[:output], report)
    report.fetch("ci").fetch("exit_code")
  end
end

exit VerificationPortfolioCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
