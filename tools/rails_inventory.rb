#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "optparse"
require_relative "../lib/rails_formal/governance"
require_relative "../lib/rails_formal/read_only_inventory"
require_relative "../lib/rails_formal/validation"

module RailsFormalInventoryCLI
  module_function

  BANNER = "Usage: ruby tools/rails_inventory.rb --root CHECKOUT [options]"

  def run(argv)
    argv = argv.dup
    return print_help if argv.include?("-h") || argv.include?("--help")

    options = { root: Dir.pwd, format: "json", timeout: 60, require_revision: false }
    parser = build_parser(options)
    begin
      parser.parse!(argv)
    rescue OptionParser::ParseError => error
      warn "rails_inventory: #{error.message}"
      return 2
    end
    unless argv.empty?
      warn "rails_inventory: unexpected arguments: #{argv.join(' ')}"
      return 2
    end
    raise RailsFormal::ReadOnlyInventory::InvalidInput, "unknown format #{options[:format].inspect}" unless
      %w[json text].include?(options[:format])

    root = File.expand_path(options.fetch(:root))
    if options[:output]
      output = File.expand_path(options.fetch(:output))
      if inside_root?(output, root)
        raise RailsFormal::ReadOnlyInventory::PolicyViolation.new(
          "output path must be outside the scanned checkout so the target remains read-only",
          code: "output_inside_target", path: File.basename(output), rule: "static_read_only"
        )
      end
      options[:output] = output
    end

    document = RailsFormal::ReadOnlyInventory.scan(
      root: root, repository: options[:repository], revision: options[:revision],
      require_revision: options.fetch(:require_revision, false), timeout: options.fetch(:timeout)
    )
    RailsFormal::Validation.read_only_inventory!(document)

    if options[:output]
      RailsFormal::Governance.write_json(options.fetch(:output), document)
      summary = {
        "schema_version" => 1,
        "kind" => document.fetch("kind"),
        "status" => document.fetch("status"),
        "mode" => document.fetch("mode"),
        "repository" => document.fetch("repository"),
        "denominators" => document.fetch("denominators"),
        "output" => options.fetch(:output),
        "output_sha256" => Digest::SHA256.file(options.fetch(:output)).hexdigest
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
  rescue OptionParser::ParseError => error
    warn "rails_inventory: #{error.message}"
    2
  rescue RailsFormal::ReadOnlyInventory::InvalidInput => error
    warn "rails_inventory: #{error.message}"
    2
  rescue RailsFormal::ReadOnlyInventory::PolicyViolation => error
    warn JSON.pretty_generate(
      "schema_version" => 1, "kind" => RailsFormal::ReadOnlyInventory::KIND, "status" => "rejected",
      "mode" => "static_read_only", "violations" => [error.to_h]
    )
    3
  rescue Timeout::Error
    warn "rails_inventory: static inventory timed out; no partial result accepted"
    124
  rescue SystemCallError, IOError => error
    warn "rails_inventory: #{error.class}: #{error.message}"
    2
  end

  def build_parser(options)
    OptionParser.new do |parser|
      parser.banner = BANNER
      parser.on("--root PATH", "External Rails checkout directory to inventory (default: current directory)") do |value|
        options[:root] = value
      end
      parser.on("--output PATH", "Write full JSON inventory outside the scanned checkout") do |value|
        options[:output] = value
      end
      parser.on("--repository NAME", "Neutral repository label written to the report") do |value|
        options[:repository] = value
      end
      parser.on("--revision SHA", "Require checkout HEAD to equal SHA") { |value| options[:revision] = value }
      parser.on("--require-revision", "Require --revision SHA") { options[:require_revision] = true }
      parser.on("--timeout SECONDS", Integer, "Static scan timeout in seconds (default: 60)") do |value|
        options[:timeout] = value
      end
      parser.on("--format NAME", "stdout format: json (default) or text") { |value| options[:format] = value }
      parser.on("-h", "--help", "Show this help") { return print_help }

      forbidden_option(parser, "--llm", "external LLM transmission is forbidden in W-RF01.1")
      forbidden_option(parser, "--provider NAME", "external LLM transmission is forbidden in W-RF01.1")
      forbidden_option(parser, "--model NAME", "external LLM transmission is forbidden in W-RF01.1")
      forbidden_option(parser, "--openai", "external LLM transmission is forbidden in W-RF01.1")
      forbidden_option(parser, "--gemini", "external LLM transmission is forbidden in W-RF01.1")
      forbidden_option(parser, "--send-to-llm", "external LLM transmission is forbidden in W-RF01.1")
      forbidden_option(parser, "--execute", "target Ruby execution is forbidden in read-only mode")
      forbidden_option(parser, "--run", "target Ruby execution is forbidden in read-only mode")
      forbidden_option(parser, "--run-tests", "target Ruby execution is forbidden in read-only mode")
      forbidden_option(parser, "--connect", "production/network connection is forbidden in read-only mode")
      forbidden_option(parser, "--url URL", "production/network connection is forbidden in read-only mode")
      forbidden_option(parser, "--database-url URL", "production/network connection is forbidden in read-only mode")
      forbidden_option(parser, "--production", "production connection is forbidden in read-only mode")
    end
  end

  def forbidden_option(parser, flag, message)
    parser.on(flag) do
      raise RailsFormal::ReadOnlyInventory::PolicyViolation.new(
        message, code: "forbidden_option", rule: flag.split(/[ =]/).first
      )
    end
  end

  def inside_root?(path, root)
    candidate = path.tr("\\", "/").sub(%r{/\z}, "")
    base = root.tr("\\", "/").sub(%r{/\z}, "")
    if Gem.win_platform?
      candidate = candidate.downcase
      base = base.downcase
    end
    candidate == base || candidate.start_with?("#{base}/")
  end

  def print_help
    puts BANNER
    puts ""
    puts "Static, read-only Rails repository inventory (Issue #198 W-RF01.1)."
    puts ""
    puts "Options:"
    puts "  --root PATH                 External Rails checkout to inventory (default: cwd)"
    puts "  --output PATH               Write full JSON report outside the checkout"
    puts "  --repository NAME           Neutral repository label"
    puts "  --revision SHA              Require HEAD == SHA"
    puts "  --require-revision          Require --revision"
    puts "  --timeout SECONDS           Static scan timeout (default: 60)"
    puts "  --format json|text          stdout format (default: json)"
    puts "  -h, --help                  Show this help"
    puts ""
    puts "Safety: never executes target Ruby code, never connects to production/network,"
    puts "rejects symlinks/root escapes/secret material, and never calls an external LLM."
    puts "Exit codes: 0 success, 2 invalid input/options, 3 policy rejection, 124 timeout."
    0
  end

  def text_summary(summary)
    lines = [
      "mode: #{summary.fetch('mode')}",
      "status: #{summary.fetch('status')}",
      "repository: #{summary.dig('repository', 'name')} commit=#{summary.dig('repository', 'commit')} " \
        "dirty=#{summary.dig('repository', 'dirty')} (#{summary.dig('repository', 'dirty_state')})",
      "denominators: #{summary.dig('denominators', 'display')}",
      "output: #{summary.fetch('output')}",
      "output_sha256: #{summary.fetch('output_sha256')}"
    ]
    lines.join("\n")
  end

  def text_report(document)
    lines = [
      "mode: #{document.fetch('mode')}",
      "status: #{document.fetch('status')}",
      "repository: #{document.dig('repository', 'name')} commit=#{document.dig('repository', 'commit')} " \
        "dirty=#{document.dig('repository', 'dirty')} (#{document.dig('repository', 'dirty_state')})",
      "denominators: #{document.dig('denominators', 'display')}",
      "categories:"
    ]
    document.dig("inventory", "categories").each do |category, entry|
      counts = document.dig("denominators", "files", "categories", category)
      lines << "  #{category}: files=#{counts.fetch('total')} analyzed=#{counts.fetch('analyzed')} " \
               "unparsed=#{counts.fetch('unparsed')} dynamic=#{counts.fetch('dynamic')} " \
               "declarations=#{entry.fetch('declarations').length}"
    end
    out_of_scope = document.dig("denominators", "files", "categories", "out_of_scope")
    lines << "  out_of_scope: files=#{out_of_scope.fetch('total')}"
    lines.join("\n")
  end
end

exit RailsFormalInventoryCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
