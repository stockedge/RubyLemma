#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/defect_registry"

module DefectRegistryCLI
  module_function

  USAGE = <<~TEXT
    Usage:
      ruby tools/defect_registry.rb verify [--root PATH] [--registry PATH] [--execute] [--timeout SECONDS]
      ruby tools/defect_registry.rb --help

    Commands:
      verify   Validate the versioned defect registry and its bound counterexample evidence.
               --execute additionally runs the allowlisted buggy and fixed replay oracles.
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
      warn "defect_registry: unknown command #{command.inspect}"
      warn USAGE
      return 2
    end

    options = {
      root: Dir.pwd,
      registry: RailsFormal::DefectRegistry::DEFAULT_REGISTRY,
      execute: false,
      timeout: 120,
      help: false
    }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/defect_registry.rb verify [--root PATH] [--registry PATH] [--execute] [--timeout SECONDS]"
      opts.on("--root PATH", "Repository root (default: current directory)") { |value| options[:root] = File.expand_path(value) }
      opts.on("--registry PATH", "Registry path relative to root or absolute") { |value| options[:registry] = value }
      opts.on("--execute", "Execute buggy and fixed allowlisted replay oracles") { options[:execute] = true }
      opts.on("--timeout SECONDS", Integer, "Per-oracle execution timeout in seconds") { |value| options[:timeout] = value }
      opts.on("-h", "--help", "Show this help") { options[:help] = true }
    end
    parser.parse!(args)
    if options[:help]
      puts parser
      return 0
    end
    raise OptionParser::InvalidArgument, "unexpected positional arguments: #{args.join(' ')}" unless args.empty?

    root = File.expand_path(options.fetch(:root))
    registry_path = File.absolute_path?(options.fetch(:registry)) ? options.fetch(:registry) : File.expand_path(options.fetch(:registry), root)
    report = RailsFormal::DefectRegistry.verify(
      root: root,
      registry_path: registry_path,
      execute: options.fetch(:execute),
      timeout: options.fetch(:timeout)
    )
    puts JSON.pretty_generate(report)
    0
  rescue OptionParser::ParseError => error
    warn "defect_registry: #{error.message}"
    warn USAGE
    2
  rescue RailsFormal::DefectRegistry::InvalidRegistry => error
    puts JSON.generate(
      "schema_version" => 1,
      "kind" => "rails_formal_defect_registry_verification",
      "status" => "invalid",
      "error" => error.message
    )
    warn "defect_registry: #{error.message}"
    1
  end
end

exit(DefectRegistryCLI.run(ARGV)) if $PROGRAM_NAME == __FILE__
