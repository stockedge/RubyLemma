#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/gap_178_verifier"

# Issue #178 CLI: GAP.178.1 rejection mapping and pinned negative replay,
# GAP.178.2 non-vacuity and non-trivial checker checks.
module Gap178CLI
  V = RailsFormal::Gap178Verifier
  ROOT = File.expand_path("..", __dir__)

  module_function

  def usage(parser)
    parser.banner = <<~USAGE
      Usage:
        gap_178.rb verify [--mapping PATH] [--catalog PATH] [--catalog-sha256 HEX]
                          [--override-expectations JSON] [--output PATH]
        gap_178.rb mapping [--mapping PATH] [--catalog PATH] [--output PATH]
        gap_178.rb replay [--catalog PATH] [--catalog-sha256 HEX]
                          [--override-expectations JSON] [--output PATH]
        gap_178.rb non-vacuity [--catalog PATH] [--output PATH]
    USAGE
  end

  def parse_overrides(text)
    return {} if text.nil? || text.to_s.strip.empty?

    parsed = JSON.parse(text)
    raise OptionParser::InvalidArgument, "--override-expectations must be a JSON object" unless parsed.is_a?(Hash)

    parsed
  rescue JSON::ParserError => error
    raise OptionParser::InvalidArgument, "--override-expectations is invalid JSON: #{error.message}"
  end

  def run(argv)
    options = {}
    parser = OptionParser.new do |opts|
      usage(opts)
      opts.on("--mapping PATH") { |value| options[:mapping] = value }
      opts.on("--catalog PATH") { |value| options[:catalog] = value }
      opts.on("--catalog-sha256 HEX") { |value| options[:catalog_sha256] = value }
      opts.on("--override-expectations JSON") { |value| options[:overrides] = value }
      opts.on("--output PATH") { |value| options[:output] = value }
      opts.on("-h", "--help") do
        puts opts
        return 0
      end
    end
    parser.parse!(argv)
    mode = argv.shift
    raise OptionParser::MissingArgument, "mode (verify|mapping|replay|non-vacuity) is required" unless mode

    result = dispatch(mode, options)
    if result["status"] == "rejected" && result["reason"] == "missing_file"
      warn "gap_178: missing_file: #{result['detail']}"
      return 2
    end
    text = "#{JSON.pretty_generate(result)}\n"
    if options[:output]
      File.write(options.fetch(:output), text, encoding: "utf-8")
    else
      puts text
    end
    result.fetch("status") == "verified" ? 0 : 1
  rescue OptionParser::ParseError => error
    warn "gap_178: #{error.message}"
    2
  rescue V::CheckError => error
    warn "gap_178: #{error.reason}: #{error.message}"
    2
  end

  def dispatch(mode, options)
    case mode
    when "verify"
      V.verify(
        root: ROOT,
        mapping_path: options[:mapping],
        catalog_path: options[:catalog],
        expected_catalog_sha256: options[:catalog_sha256] || V::PINNED_CATALOG_SHA256
      )
    when "mapping"
      V.verify_rejection_mapping(
        root: ROOT,
        mapping_path: options[:mapping],
        catalog_path: options[:catalog]
      )
    when "replay"
      V.verify_pinned_catalog(
        root: ROOT,
        catalog_path: options[:catalog],
        expected_catalog_sha256: options[:catalog_sha256] || V::PINNED_CATALOG_SHA256,
        current_expectation_overrides: parse_overrides(options[:overrides])
      )
    when "non-vacuity"
      V.verify_non_vacuity(root: ROOT, catalog_path: options[:catalog])
    else
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end
  end
end

exit Gap178CLI.run(ARGV) if $PROGRAM_NAME == __FILE__
