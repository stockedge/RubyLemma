#!/usr/bin/env ruby
# frozen_string_literal: true

# Compares a clean-checkout cache miss with a cache hit and requires the same
# semantic evidence. Run IDs, timestamps, and cache mode are not part of the
# comparison.
require "json"
require "optparse"
require_relative "../lib/rails_formal/ml50_ci"

module CompareML50Reproducibility
  C = RailsFormal::ML50CI

  module_function

  def run(argv)
    options = {}
    OptionParser.new do |parser|
      parser.banner = "Usage: scripts/compare_ml50_reproducibility.rb --cold PATH --warm PATH [--output PATH]"
      parser.on("--cold PATH") { |value| options[:cold] = File.expand_path(value) }
      parser.on("--warm PATH") { |value| options[:warm] = File.expand_path(value) }
      parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
    end.parse!(argv)
    raise OptionParser::MissingArgument, "--cold and --warm are required" unless
      options[:cold] && options[:warm]

    cold = C.run_file(options.fetch(:cold))
    warm = C.run_file(options.fetch(:warm))
    report = C.reproducibility_report(cold: cold, warm: warm)
    if options[:output]
      File.write(options[:output], JSON.pretty_generate(report) + "\n", encoding: "utf-8")
    else
      puts JSON.pretty_generate(report)
    end
    warn "ML50 reproducibility: #{report.fetch('status')}"
    report.fetch("status") == "reproduced" ? 0 : 1
  rescue OptionParser::ParseError, JSON::ParserError, KeyError, ArgumentError => error
    warn "compare_ml50_reproducibility: #{error.message}"
    2
  end
end

exit CompareML50Reproducibility.run(ARGV) if $PROGRAM_NAME == __FILE__
