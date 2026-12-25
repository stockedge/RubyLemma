#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "optparse"
require_relative "../lib/rails_formal/business_rule_inventory"
require_relative "../lib/rails_formal/governance"
require_relative "../lib/rails_formal/validation"

module BusinessRuleInventoryCLI
  module_function

  KIND = RailsFormal::BusinessRuleInventory::KIND

  USAGE = <<~TEXT
    Usage:
      ruby tools/business_rule_inventory.rb scan --root PATH [--rules PATH] [--repository NAME] [--output PATH] [--format json|text] [--timeout SECONDS]
      ruby tools/business_rule_inventory.rb validate --input PATH
      ruby tools/business_rule_inventory.rb --help

    Commands:
      scan      Statically inventory business rules (authorization/calculation/approval),
                source spans, dependencies, state/effects, duplicates, contradictions,
                unconfirmed items, misidentification risks, and unresolved dynamic calls.
      validate  Validate an inventory JSON document against the versioned schema and
                balanced denominator invariants.

    Safety:
      Never loads/executes target Ruby code, never calls an external LLM/network,
      and never promotes descriptions/test expectations to normative specifications.
  TEXT

  FORBIDDEN_OPTIONS = {
    "--llm" => "external LLM transmission is forbidden; LLM summaries are never normative specifications",
    "--provider NAME" => "external LLM providers are forbidden in W-RF03.1",
    "--model NAME" => "external LLM models are forbidden in W-RF03.1",
    "--openai" => "external LLM providers are forbidden in W-RF03.1",
    "--gemini" => "external LLM providers are forbidden in W-RF03.1",
    "--send-to-llm" => "external LLM transmission is forbidden in W-RF03.1",
    "--execute" => "target Ruby execution is forbidden in static inventory mode",
    "--run" => "target Ruby execution is forbidden in static inventory mode"
  }.freeze

  class ForbiddenOption < StandardError; end

  def run(argv)
    args = argv.dup
    if args.include?("-h") || args.include?("--help")
      puts USAGE
      return 0
    end
    command = args.shift
    if command.nil?
      warn USAGE
      return 2
    end
    case command
    when "scan" then scan(args)
    when "validate" then validate(args)
    else
      warn "business_rule_inventory: unknown command #{command.inspect}"
      warn USAGE
      2
    end
  rescue ForbiddenOption => error
    warn "business_rule_inventory: #{error.message}"
    3
  rescue OptionParser::ParseError, RailsFormal::BusinessRuleInventory::InvalidInput,
         RailsFormal::BusinessRuleInventory::InvalidCatalog, ArgumentError => error
    warn "business_rule_inventory: #{error.message}"
    2
  rescue JSON::ParserError => error
    warn "business_rule_inventory: invalid JSON: #{error.message}"
    2
  end

  def scan(args)
    options = {
      root: Dir.pwd, rules: nil, repository: nil, output: nil, format: "json", timeout: 60
    }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/business_rule_inventory.rb scan --root PATH [options]"
      opts.on("--root PATH", "Rails checkout/fixture root to scan statically") { |value| options[:root] = File.expand_path(value) }
      opts.on("--rules PATH", "Versioned descriptive rule catalog JSON") { |value| options[:rules] = value }
      opts.on("--repository NAME", "Neutral repository label for the report") { |value| options[:repository] = value }
      opts.on("--output PATH", "Write full JSON inventory to PATH") { |value| options[:output] = value }
      opts.on("--format NAME", "stdout format: json (default) or text") { |value| options[:format] = value }
      opts.on("--timeout SECONDS", Integer, "Scan timeout in seconds (default: 60)") { |value| options[:timeout] = value }
      FORBIDDEN_OPTIONS.each do |flag, message|
        opts.on(flag) { raise ForbiddenOption, message }
      end
    end
    parser.parse!(args)
    raise OptionParser::InvalidArgument, "unexpected arguments: #{args.join(' ')}" unless args.empty?
    raise RailsFormal::BusinessRuleInventory::InvalidInput, "unknown format #{options[:format].inspect}" unless %w[json text].include?(options[:format])
    raise RailsFormal::BusinessRuleInventory::InvalidInput, "timeout must be a positive integer" unless options[:timeout].is_a?(Integer) && options[:timeout].positive?

    root = File.expand_path(options.fetch(:root))
    rules_path = if options[:rules]
      File.expand_path(options[:rules])
    elsif File.file?(RailsFormal::BusinessRuleInventory::DEFAULT_CATALOG)
      RailsFormal::BusinessRuleInventory::DEFAULT_CATALOG
    end
    document = RailsFormal::BusinessRuleInventory.scan(
      root: root, rules_path: rules_path, repository: options[:repository], timeout: options[:timeout]
    )
    RailsFormal::Validation.business_rule_inventory!(document)

    if options[:output]
      output = File.expand_path(options[:output])
      RailsFormal::Governance.write_json(output, document)
      summary = {
        "schema_version" => 1,
        "kind" => KIND,
        "status" => document.fetch("status"),
        "mode" => document.fetch("mode"),
        "repository" => document.fetch("repository"),
        "scan" => { "display" => document.dig("scan", "display") },
        "output" => File.basename(output),
        "output_sha256" => Digest::SHA256.file(output).hexdigest
      }
      if options.fetch(:format) == "text"
        puts text_summary(summary)
      else
        puts JSON.pretty_generate(summary)
      end
    elsif options.fetch(:format) == "text"
      puts text_report(document)
    else
      puts JSON.pretty_generate(document)
    end
    0
  end

  def validate(args)
    options = { input: nil }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/business_rule_inventory.rb validate --input PATH"
      opts.on("--input PATH", "Inventory JSON document to validate") { |value| options[:input] = value }
      FORBIDDEN_OPTIONS.each do |flag, message|
        opts.on(flag) { raise ForbiddenOption, message }
      end
    end
    parser.parse!(args)
    raise OptionParser::InvalidArgument, "unexpected arguments: #{args.join(' ')}" unless args.empty?
    raise OptionParser::InvalidArgument, "--input PATH is required" unless options[:input]

    document = JSON.parse(File.read(File.expand_path(options.fetch(:input)), encoding: "utf-8"))
    RailsFormal::Validation.business_rule_inventory!(document)
    puts JSON.pretty_generate(
      "schema_version" => 1,
      "kind" => KIND,
      "status" => "valid",
      "inventory_status" => document.fetch("status"),
      "scan" => document.dig("scan", "display")
    )
    0
  rescue RailsFormal::BusinessRuleInventory::InvalidInput, ArgumentError, SystemCallError => error
    puts JSON.generate("schema_version" => 1, "kind" => KIND, "status" => "invalid", "error" => error.message)
    warn "business_rule_inventory: #{error.message}"
    1
  end

  def text_summary(summary)
    [
      "mode: #{summary.fetch('mode')}",
      "status: #{summary.fetch('status')}",
      "repository: #{summary.dig('repository', 'name')} commit=#{summary.dig('repository', 'commit')} dirty=#{summary.dig('repository', 'dirty')}",
      "scan: #{summary.dig('scan', 'display')}",
      "output: #{summary.fetch('output')}",
      "output_sha256: #{summary.fetch('output_sha256')}"
    ].join("\n")
  end

  def text_report(document)
    lines = [
      "mode: #{document.fetch('mode')}",
      "status: #{document.fetch('status')}",
      "repository: #{document.dig('repository', 'name')} commit=#{document.dig('repository', 'commit')}",
      "scan: #{document.dig('scan', 'display')}"
    ]
    document.fetch("rules").each do |rule|
      lines << "rule #{rule.fetch('id')} (#{rule.fetch('kind')}): sites=#{rule.fetch('site_count')} scattered=#{rule.fetch('scattered')} categories=#{rule.fetch('categories').join(',')}"
    end
    lines.join("\n")
  end
end

exit(BusinessRuleInventoryCLI.run(ARGV)) if $PROGRAM_NAME == __FILE__
