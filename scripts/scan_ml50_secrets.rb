#!/usr/bin/env ruby
# frozen_string_literal: true

# Secret scan for the ML50 release gate. Findings never print the secret value.
require "json"
require "optparse"
require_relative "../lib/rails_formal/ml50_ci"

module ScanML50Secrets
  ROOT = File.expand_path("..", __dir__)
  C = RailsFormal::ML50CI

  module_function

  def run(argv)
    options = { root: ROOT, files: [], texts: [] }
    OptionParser.new do |parser|
      parser.banner = "Usage: scripts/scan_ml50_secrets.rb [--file PATH] [--text TEXT] [--output PATH]"
      parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
      parser.on("--file PATH", "Repeatable file to scan") { |value| options[:files] << value }
      parser.on("--text TEXT", "Repeatable inline text to scan") { |value| options[:texts] << value }
      parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
    end.parse!(argv)

    report = C.scan_secrets(
      texts: options.fetch(:texts), paths: options.fetch(:files), root: options.fetch(:root)
    )
    if options[:output]
      File.write(options[:output], JSON.pretty_generate(report) + "\n", encoding: "utf-8")
    else
      puts JSON.pretty_generate(report)
    end
    warn "ML50 secret scan: #{report.fetch('status')} (#{report.fetch('finding_count')} findings)"
    report.fetch("status") == "passed" ? 0 : 1
  rescue OptionParser::ParseError, JSON::ParserError, KeyError, ArgumentError => error
    warn "scan_ml50_secrets: #{error.message}"
    2
  end
end

exit ScanML50Secrets.run(ARGV) if $PROGRAM_NAME == __FILE__
