#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/axon05_verification_comparison"
require_relative "../lib/rails_formal/axon05_economics"

# AXON-05 CLI:
# - compare: regenerate the JSON/Markdown method comparison from raw data;
# - economics: produce GAP.209.1 cost attribution and GAP.209.2 sensitivity.
module Axon05CLI
  VC = RailsFormal::Axon05VerificationComparison
  EC = RailsFormal::Axon05Economics

  module_function

  def banner
    <<~USAGE
      Usage:
        axon05.rb compare --raw PATH [--output PATH] [--json-out PATH] [--markdown PATH]
        axon05.rb economics --input PATH [--output PATH] [--raw PATH] [--markdown PATH]
        axon05.rb --help
    USAGE
  end

  def write_or_print(document, output)
    text = JSON.pretty_generate(document) + "\n"
    if output
      File.write(output, text, encoding: "utf-8")
    else
      puts text
    end
  end

  def write_markdown(markdown, path)
    File.write(path, markdown, encoding: "utf-8") if path
  end

  def run(argv)
    if argv.empty? || %w[-h --help].include?(argv.first)
      puts banner
      return 0
    end

    mode = argv.shift
    unless %w[compare economics].include?(mode)
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end

    options = {}
    parser = OptionParser.new do |opts|
      opts.banner = banner
      opts.on("--raw PATH") { |value| options[:raw] = value }
      opts.on("--input PATH") { |value| options[:input] = value }
      opts.on("--output PATH") { |value| options[:output] = value }
      opts.on("--json-out PATH") { |value| options[:json_out] = value }
      opts.on("--markdown PATH") { |value| options[:markdown] = value }
      opts.on("--markdown-out PATH") { |value| options[:markdown_out] = value }
      opts.on("-h", "--help") do
        puts opts
        return 0
      end
    end
    parser.parse!(argv)
    raise OptionParser::InvalidArgument, "unexpected argument(s): #{argv.join(' ')}" unless argv.empty?

    case mode
    when "compare"
      raw_path = options[:raw] || options[:input]
      raise OptionParser::MissingArgument, "--raw is required for compare" unless raw_path

      raw = VC.load_json(raw_path, "AXON-05 comparison raw")
      report = VC.compare(raw)
      output = options[:json_out] || options[:output]
      write_or_print(report, output)
      markdown = options[:markdown_out] || options[:markdown]
      write_markdown(VC.render_markdown(report), markdown)
      0
    when "economics"
      input_path = options[:input] || options[:raw]
      raise OptionParser::MissingArgument, "--input is required for economics" unless input_path

      raw = EC.load_json(input_path, "AXON-05 economics raw")
      report = EC.sensitivity(raw)
      output = options[:output] || options[:json_out]
      write_or_print(report, output)
      markdown = options[:markdown_out] || options[:markdown]
      write_markdown(EC.render_markdown(report), markdown)
      0
    end
  rescue OptionParser::ParseError, Errno::ENOENT, JSON::ParserError,
         VC::InvalidComparison, EC::InvalidInput => error
    warn "axon05: #{error.message}"
    2
  end
end

exit Axon05CLI.run(ARGV) if $PROGRAM_NAME == __FILE__
