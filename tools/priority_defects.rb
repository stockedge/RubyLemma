#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "time"
require_relative "../lib/rails_formal/priority_defects"

module PriorityDefectsCLI
  module_function

  USAGE = <<~TEXT
    Usage:
      ruby tools/priority_defects.rb verify [--root PATH] [--catalog PATH]
                                           [--reviewer-keys PATH] [--now ISO8601]
                                           [--execute] [--timeout SECONDS]
      ruby tools/priority_defects.rb --help

    Commands:
      verify   Validate the versioned W-RF02.2 priority defect catalog, signed
               normative approvals, independent test bindings, and neutral
               example coverage. --execute additionally runs every bound
               independent Minitest test and requires exactly one passing run.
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
      warn "priority_defects: unknown command #{command.inspect}"
      warn USAGE
      return 2
    end

    options = {
      root: Dir.pwd,
      catalog: RailsFormal::PriorityDefects::DEFAULT_CATALOG,
      reviewer_keys: RailsFormal::PriorityDefects::DEFAULT_REVIEWER_KEYS,
      now: nil,
      execute: false,
      timeout: 120,
      help: false
    }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/priority_defects.rb verify [--root PATH] [--catalog PATH] [--reviewer-keys PATH] [--now ISO8601] [--execute] [--timeout SECONDS]"
      opts.on("--root PATH", "Repository root (default: current directory)") { |value| options[:root] = File.expand_path(value) }
      opts.on("--catalog PATH", "Catalog path relative to root or absolute") { |value| options[:catalog] = value }
      opts.on("--reviewer-keys PATH", "Reviewer keys path relative to root or absolute") { |value| options[:reviewer_keys] = value }
      opts.on("--now ISO8601", "Verification time for approval validity windows") { |value| options[:now] = value }
      opts.on("--execute", "Execute every bound independent Minitest test") { options[:execute] = true }
      opts.on("--timeout SECONDS", Integer, "Per-test execution timeout in seconds") { |value| options[:timeout] = value }
      opts.on("-h", "--help", "Show this help") { options[:help] = true }
    end
    parser.parse!(args)
    if options[:help]
      puts parser
      return 0
    end
    raise OptionParser::InvalidArgument, "unexpected positional arguments: #{args.join(' ')}" unless args.empty?

    root = File.expand_path(options.fetch(:root))
    catalog_path = absolute_from(options.fetch(:catalog), root)
    reviewer_keys_path = absolute_from(options.fetch(:reviewer_keys), root)
    now = if options[:now]
      Time.iso8601(options.fetch(:now))
    else
      Time.now.utc
    end
    report = RailsFormal::PriorityDefects.verify(
      root: root,
      catalog_path: catalog_path,
      reviewer_keys_path: reviewer_keys_path,
      now: now,
      execute: options.fetch(:execute),
      timeout: options.fetch(:timeout)
    )
    puts JSON.pretty_generate(report)
    0
  rescue OptionParser::ParseError => error
    warn "priority_defects: #{error.message}"
    warn USAGE
    2
  rescue RailsFormal::PriorityDefects::InvalidCatalog => error
    puts JSON.generate(
      "schema_version" => 1,
      "kind" => "rails_formal_priority_defect_catalog_verification",
      "status" => "invalid",
      "error" => error.message
    )
    warn "priority_defects: #{error.message}"
    1
  rescue ArgumentError => error
    warn "priority_defects: invalid option value: #{error.message}"
    warn USAGE
    2
  end

  def absolute_from(path, root)
    return File.exist?(path) ? File.expand_path(path) : File.expand_path(path, root) if File.absolute_path?(path)

    File.expand_path(path, root)
  end
end

exit(PriorityDefectsCLI.run(ARGV)) if $PROGRAM_NAME == __FILE__
