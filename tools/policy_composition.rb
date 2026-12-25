#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/policy_composition"

# AXON-02 CLI for building, checking, and invalidating composed Policy IR
# normalization -> Ruby target AST conversion evidence.
module PolicyCompositionCLI
  COMP = RailsFormal::PolicyComposition

  module_function

  def usage(parser)
    parser.banner = <<~USAGE
      Usage:
        policy_composition.rb generate --expr EXPR --types JSON [--stage2-direction DIR] [--output PATH]
        policy_composition.rb check --document PATH [--lean] [--output PATH]
        policy_composition.rb invalidate --bundle PATH [--changed JSON] [--output PATH]
    USAGE
  end

  def parse_types(options)
    return options[:types] if options[:types]

    JSON.parse(options.fetch(:types_file))
  rescue KeyError
    raise OptionParser::MissingArgument, "--types or --types-file is required"
  end

  def run(argv)
    options = {}
    parser = OptionParser.new do |opts|
      usage(opts)
      opts.on("--expr EXPR") { |value| options[:expr] = value }
      opts.on("--types JSON") { |value| options[:types] = JSON.parse(value) }
      opts.on("--types-file PATH") { |value| options[:types_file] = value }
      opts.on("--stage2-direction DIR") { |value| options[:stage2_direction] = value }
      opts.on("--document PATH") { |value| options[:document] = value }
      opts.on("--bundle PATH") { |value| options[:bundle] = value }
      opts.on("--changed JSON") { |value| options[:changed] = JSON.parse(value) }
      opts.on("--lean", "Also execute the Lean kernel checker") { options[:lean] = true }
      opts.on("--output PATH") { |value| options[:output] = value }
      opts.on("-h", "--help") do
        puts opts
        return 0
      end
    end
    parser.parse!(argv)
    mode = argv.shift
    raise OptionParser::MissingArgument, "mode (generate|check|invalidate) is required" unless mode

    result = dispatch(mode, options)
    text = JSON.pretty_generate(result) + "\n"
    if options[:output]
      File.write(options.fetch(:output), text, encoding: "utf-8")
    else
      puts text
    end
    success?(mode, result) ? 0 : 1
  rescue OptionParser::ParseError, Errno::ENOENT, JSON::ParserError,
         COMP::CheckError => error
    warn "policy_composition: #{error.message}"
    2
  end

  def dispatch(mode, options)
    case mode
    when "generate"
      raise OptionParser::MissingArgument, "--expr is required" unless options[:expr]

      COMP.build_path(options.fetch(:expr), types: parse_types(options),
                      stage2_direction: options.fetch(:stage2_direction, "equiv"))
    when "check"
      raise OptionParser::MissingArgument, "--document is required" unless options[:document]

      document = JSON.parse(File.read(options.fetch(:document), encoding: "utf-8"))
      report = COMP.check_document(document)
      if options[:lean] && report.fetch("status") == "accepted"
        lean = COMP.check_with_lean(document)
        report = report.merge("lean" => lean)
        report["check"] = lean.fetch("status") == "checked"
        report["status"] = lean.fetch("status") == "checked" ? "accepted" : "rejected"
      end
      report
    when "invalidate"
      raise OptionParser::MissingArgument, "--bundle is required" unless options[:bundle]

      bundle = JSON.parse(File.read(options.fetch(:bundle), encoding: "utf-8"))
      COMP.invalidate_evidence(bundle, changed_artifacts: options.fetch(:changed, {}))
    else
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end
  end

  def success?(mode, result)
    case mode
    when "generate" then result.fetch("kind") == COMP::PATH_KIND
    when "invalidate" then result.fetch("status") == "evaluated"
    else result.fetch("status") == "accepted" && result.fetch("check", false)
    end
  end
end

exit PolicyCompositionCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
