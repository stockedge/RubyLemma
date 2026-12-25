#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/policy_certificate"

# AXON-01 CLI for generating, independently checking, and binding Policy IR ->
# Ruby target AST translation certificates.
module PolicyCertificateCLI
  PC = RailsFormal::PolicyCertificate
  PE = RailsFormal::PolicyExpression

  module_function

  def usage(parser)
    parser.banner = <<~USAGE
      Usage:
        policy_certificate.rb generate --expr EXPR --types JSON [--output PATH]
        policy_certificate.rb check --certificate PATH [--expr EXPR] [--types JSON] [--lean] [--output PATH]
        policy_certificate.rb verify --expr EXPR --types JSON [--ruby-source PATH] [--lean] [--output PATH]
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
      opts.on("--certificate PATH") { |value| options[:certificate] = value }
      opts.on("--types JSON") { |value| options[:types] = JSON.parse(value) }
      opts.on("--types-file PATH") { |value| options[:types_file] = value }
      opts.on("--ruby-source PATH") { |value| options[:ruby_source] = value }
      opts.on("--lean", "Also execute the Lean kernel checker") { options[:lean] = true }
      opts.on("--output PATH") { |value| options[:output] = value }
      opts.on("-h", "--help") do
        puts opts
        return 0
      end
    end
    parser.parse!(argv)
    mode = argv.shift
    raise OptionParser::MissingArgument, "mode (generate|check|verify) is required" unless mode

    result = dispatch(mode, options)
    text = JSON.pretty_generate(result) + "\n"
    if options[:output]
      File.write(options.fetch(:output), text, encoding: "utf-8")
    else
      puts text
    end
    success?(mode, result) ? 0 : 1
  rescue OptionParser::ParseError, Errno::ENOENT, JSON::ParserError, PC::CheckError => error
    warn "policy_certificate: #{error.message}"
    2
  end

  def dispatch(mode, options)
    case mode
    when "generate"
      raise OptionParser::MissingArgument, "--expr is required" unless options[:expr]

      PC.build(options.fetch(:expr), types: parse_types(options))
    when "check"
      raise OptionParser::MissingArgument, "--certificate is required" unless options[:certificate]

      document = JSON.parse(File.read(options.fetch(:certificate), encoding: "utf-8"))
      expected = expected_bindings(options)
      report = PC.check_document(document, **expected)
      if options[:lean] && report.fetch("status") == "accepted"
        lean = PC.check_with_lean(document)
        report = report.merge("lean" => lean)
        report["check"] = lean.fetch("status") == "checked"
        report["status"] = lean.fetch("status") == "checked" ? "accepted" : "rejected"
      end
      report
    when "verify"
      raise OptionParser::MissingArgument, "--expr is required" unless options[:expr]

      node = PE.parse(options.fetch(:expr))
      types = parse_types(options)
      artifact = options[:ruby_source] ? File.read(options.fetch(:ruby_source), encoding: "utf-8") : nil
      report = PC.bind_artifact(node, types: types, artifact: artifact)
      if options[:lean] && report.fetch("status") == "accepted"
        document = PC.build(node, types: types)
        lean = PC.check_with_lean(document)
        report = report.merge("lean" => lean)
        report["status"] = lean.fetch("status") == "checked" ? "accepted" : "rejected"
      end
      report
    else
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end
  end

  def expected_bindings(options)
    return {} unless options[:expr]
    raise OptionParser::MissingArgument, "--types or --types-file is required with --expr" unless options[:types] || options[:types_file]

    node = PE.parse(options.fetch(:expr))
    input = PC.input_ast_json(node)
    types = parse_types(options)
    {
      expected_input: input,
      expected_output: PC.target_ast_json(input),
      expected_types: types
    }
  end

  def success?(mode, result)
    case mode
    when "generate" then result.fetch("kind") == PC::CERTIFICATE_KIND
    when "verify" then result.fetch("status") == "accepted" && result.dig("certificate", "check") == true
    else result.fetch("status") == "accepted" && result.fetch("check", false)
    end
  end
end

exit PolicyCertificateCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
