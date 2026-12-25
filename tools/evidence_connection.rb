#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "rbconfig"
require "timeout"
require_relative "../lib/rails_formal/evidence_connection"
require_relative "../lib/rails_formal/governance"

module RailsFormalEvidenceConnectionCLI
  module_function

  BANNER = "Usage: ruby tools/evidence_connection.rb --root PATH --output PATH [options]"

  def run(argv)
    original = argv.dup
    return print_help if argv.empty? || argv.include?("-h") || argv.include?("--help")

    options = {
      root: Dir.pwd,
      output: nil,
      expectations: RailsFormal::EvidenceConnection::EXPECTATIONS_PATH,
      evidence_input: nil,
      evidence_output: nil,
      repository: nil,
      timeout: 120,
      verify_git_blobs: true
    }
    parser = build_parser(options)
    begin
      parser.parse!(argv)
    rescue OptionParser::ParseError => error
      warn "evidence_connection: #{error.message}"
      return 2
    end
    unless argv.empty?
      warn "evidence_connection: unexpected arguments: #{argv.join(' ')}"
      return 2
    end
    unless options[:output]
      warn "evidence_connection: --output FILE is required"
      return 2
    end
    unless options.fetch(:timeout).is_a?(Integer) && options.fetch(:timeout).positive?
      warn "evidence_connection: timeout must be a positive integer"
      return 2
    end

    root = File.expand_path(options.fetch(:root))
    evidence_document =
      if options[:evidence_input]
        path = File.expand_path(options.fetch(:evidence_input))
        unless File.file?(path)
          warn "evidence_connection: evidence input does not exist: #{options.fetch(:evidence_input)}"
          return 2
        end
        JSON.parse(File.binread(path))
      end
    command = portable_command(original, root: root)
    report, exit_code, = Timeout.timeout(options.fetch(:timeout)) do
      RailsFormal::EvidenceConnection.verify(
        root: root,
        expectations_path: options.fetch(:expectations),
        evidence_document: evidence_document,
        repository: options[:repository],
        evidence_output: options[:evidence_output],
        command: command,
        timeout: options.fetch(:timeout),
        verify_git_blobs: options.fetch(:verify_git_blobs)
      )
    end
    output = File.expand_path(options.fetch(:output))
    RailsFormal::Governance.write_json(output, report)
    puts JSON.pretty_generate(report)
    exit_code
  rescue RailsFormal::EvidenceConnection::InvalidInput, ArgumentError, JSON::ParserError => error
    warn "evidence_connection: #{error.message}"
    2
  rescue Timeout::Error
    warn "evidence_connection: timed out; no partial result accepted"
    124
  rescue SystemCallError, IOError => error
    warn "evidence_connection: #{error.class}: #{error.message}"
    2
  end

  def portable_command(argv, root:)
    path_flags = %w[--root --output --expectations --evidence-input --evidence-output]
    sanitized = []
    index = 0
    while index < argv.length
      argument = argv[index]
      if path_flags.include?(argument) && index + 1 < argv.length
        value = argv[index + 1]
        label =
          if argument == "--root"
            "<root>"
          else
            expanded_root = File.expand_path(root)
            expanded = File.expand_path(value)
            normalized_root = expanded_root.tr("\\", "/")
            normalized = expanded.tr("\\", "/")
            if normalized.start_with?("#{normalized_root}/")
              normalized.delete_prefix("#{normalized_root}/")
            else
              File.basename(value)
            end
          end
        sanitized << argument << label
        index += 2
      else
        sanitized << argument
        index += 1
      end
    end
    [RbConfig.ruby, "tools/evidence_connection.rb", *sanitized]
  end

  def build_parser(options)
    OptionParser.new do |parser|
      parser.banner = BANNER
      parser.on("--root PATH", "Repository or fixture checkout path") { |value| options[:root] = value }
      parser.on("--output PATH", "Report JSON output path (required)") { |value| options[:output] = value }
      parser.on("--expectations PATH", "Independent connection expectations JSON") do |value|
        options[:expectations] = File.expand_path(value)
      end
      parser.on("--evidence-input PATH", "Verify an existing Evidence IR bundle instead of extracting fresh") do |value|
        options[:evidence_input] = value
      end
      parser.on("--evidence-output PATH", "Write the verified/extracted Evidence IR bundle") do |value|
        options[:evidence_output] = value
      end
      parser.on("--repository NAME", "Repository label recorded in the report") { |value| options[:repository] = value }
      parser.on("--timeout SECONDS", Integer, "Timeout in seconds (default: 120)") { |value| options[:timeout] = value }
      parser.on("--verify-git-blobs", "Verify source hashes against Git blobs (default: true)") do
        options[:verify_git_blobs] = true
      end
      parser.on("--no-verify-git-blobs", "Disable Git blob hash verification for non-committed checkouts") do
        options[:verify_git_blobs] = false
      end
      parser.on("-h", "--help", "Show this help") { return print_help }
    end
  end

  def print_help
    puts BANNER
    puts ""
    puts "Evidence connection verification (Issue #13 RF13.W3, RF.13.C1)."
    puts "Binds the Evidence IR to independent route -> controller -> policy -> database source spans,"
    puts "fixed file scope, helper resolution, commit/hash checks, and denominator reports for #198/#84/#95."
    puts ""
    puts "Options:"
    puts "  --root PATH               Repository or fixture checkout path (default: current directory)"
    puts "  --output PATH             Report JSON output path (required)"
    puts "  --expectations PATH       Independent expectations JSON (default: checked-in RF13.W3 manifest)"
    puts "  --evidence-input PATH     Verify an existing Evidence IR bundle"
    puts "  --evidence-output PATH    Write the extracted/verified Evidence IR bundle"
    puts "  --repository NAME         Repository label recorded in the report"
    puts "  --timeout SECONDS         Timeout in seconds (default: 120)"
    puts "  --verify-git-blobs        Verify source hashes against Git blobs (default)"
    puts "  --no-verify-git-blobs     Skip Git blob hash verification"
    puts "  -h, --help                Show this help"
    puts ""
    puts "Static inspection only; target Ruby code is never executed. Missing/added files, altered hashes,"
    puts "fabricated commits, unresolved helpers, and omitted assertions fail closed."
    puts "Exit codes: 0 valid, 1 invalid/counterexample, 2 invalid input/options, 124 timeout."
    0
  end
end

exit RailsFormalEvidenceConnectionCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
