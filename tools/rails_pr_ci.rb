#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/pr_ci"

module RailsFormalPrCiCLI
  module_function

  BANNER = "Usage: ruby tools/rails_pr_ci.rb verify --base-checkout PATH --head-checkout PATH --workspace DIR [options]"

  def run(argv)
    argv = argv.dup
    command = if argv.first && !argv.first.start_with?("-")
      argv.shift
    else
      "verify"
    end
    if %w[help -h --help].include?(command)
      return print_help
    end
    unless command == "verify"
      warn "rails_pr_ci: unknown command #{command.inspect}"
      warn BANNER
      return 2
    end
    return print_help if argv.include?("-h") || argv.include?("--help")

    options = {
      timeout: 60,
      required_gates: [],
      format: "json",
      stdout: "anonymous",
      smt: false
    }
    parser = build_parser(options)
    begin
      parser.parse!(argv)
    rescue OptionParser::ParseError => error
      warn "rails_pr_ci: #{error.message}"
      return 2
    end
    unless argv.empty?
      warn "rails_pr_ci: unexpected arguments: #{argv.join(' ')}"
      return 2
    end
    unless %w[json text].include?(options.fetch(:format))
      warn "rails_pr_ci: unknown format #{options.fetch(:format).inspect}"
      return 2
    end
    unless %w[anonymous private].include?(options.fetch(:stdout))
      warn "rails_pr_ci: unknown --stdout target #{options.fetch(:stdout).inspect}"
      return 2
    end

    runner = RailsFormal::PrCi::Runner.new(
      base_checkout: options[:base_checkout],
      head_checkout: options[:head_checkout],
      workspace: options[:workspace],
      timeout: options.fetch(:timeout),
      input_path: options[:input],
      contract_path: options[:contract],
      domains_path: options[:domains],
      properties_path: options[:properties],
      dependencies_path: options[:dependencies],
      replay_path: options[:replay],
      gates_path: options[:gates],
      required_gates: options.fetch(:required_gates),
      base_revision: options[:base_revision],
      head_revision: options[:head_revision],
      smt: options.fetch(:smt),
      private_output_path: options[:output_private],
      anonymous_output_path: options[:output_anonymous]
    )
    report, anonymous, exit_code = runner.run(write_files: true)
    selected = options.fetch(:stdout) == "private" ? report : anonymous
    if options.fetch(:format) == "text"
      puts render_text(selected, options.fetch(:stdout))
    else
      puts JSON.pretty_generate(selected)
    end
    exit_code
  rescue OptionParser::ParseError, RailsFormal::PrCi::InvalidInput, JSON::ParserError, ArgumentError => error
    warn "rails_pr_ci: #{error.message}"
    2
  rescue RailsFormal::PrCi::PolicyViolation => error
    warn "rails_pr_ci: rejected: #{error.code}: #{error.message}"
    3
  rescue Timeout::Error
    warn "rails_pr_ci: timed out; no partial result accepted"
    124
  rescue SystemCallError, IOError => error
    warn "rails_pr_ci: #{error.class}: #{error.message}"
    2
  end

  def build_parser(options)
    OptionParser.new do |parser|
      parser.banner = BANNER
      parser.on("--base-checkout PATH", "Independent base checkout directory") { |value| options[:base_checkout] = value }
      parser.on("--head-checkout PATH", "Independent head checkout directory") { |value| options[:head_checkout] = value }
      parser.on("--workspace DIR", "Local output workspace outside both checkouts") { |value| options[:workspace] = value }
      parser.on("--input PATH", "Versioned PR CI input JSON (contract, domains, properties, dependencies, gates)") do |value|
        options[:input] = value
      end
      parser.on("--contract REL_PATH", "Contract JSON path relative to both checkouts") { |value| options[:contract] = value }
      parser.on("--domains PATH", "Finite domains JSON for semantic diff") { |value| options[:domains] = value }
      parser.on("--properties PATH", "Changed path -> property mapping JSON") { |value| options[:properties] = value }
      parser.on("--dependencies PATH", "Dependency verification records JSON") { |value| options[:dependencies] = value }
      parser.on("--replay PATH", "Implementation replay evidence JSON") { |value| options[:replay] = value }
      parser.on("--gates PATH", "Supplied external gate evidence JSON") { |value| options[:gates] = value }
      parser.on("--required-gate ID", "Require an additional gate id (repeatable/comma-separated)") do |value|
        options[:required_gates] << value
      end
      parser.on("--base-revision SHA", "Require base checkout HEAD == SHA") { |value| options[:base_revision] = value }
      parser.on("--head-revision SHA", "Require head checkout HEAD == SHA") { |value| options[:head_revision] = value }
      parser.on("--smt", "Request optional SMT support status in semantic diff") { options[:smt] = true }
      parser.on("--timeout SECONDS", Integer, "Overall static verification timeout in seconds (default: 60)") do |value|
        options[:timeout] = value
      end
      parser.on("--output-private PATH", "Local private report output path (default: WORKSPACE/private-report.json)") do |value|
        options[:output_private] = value
      end
      parser.on("--output-anonymous PATH", "Anonymous aggregate output path (default: WORKSPACE/anonymous-summary.json)") do |value|
        options[:output_anonymous] = value
      end
      parser.on("--stdout TARGET", "stdout target: anonymous (default) or private") { |value| options[:stdout] = value }
      parser.on("--format NAME", "stdout format: json (default) or text") { |value| options[:format] = value }
      parser.on("-h", "--help", "Show this help") { return print_help }

      forbidden(parser, "--llm", "external LLM transmission is forbidden")
      forbidden(parser, "--send-to-llm", "external LLM transmission is forbidden")
      forbidden(parser, "--openai", "external LLM transmission is forbidden")
      forbidden(parser, "--gemini", "external LLM transmission is forbidden")
      forbidden(parser, "--provider NAME", "external LLM transmission is forbidden")
      forbidden(parser, "--model NAME", "external LLM transmission is forbidden")
      forbidden(parser, "--production", "production connection is forbidden")
      forbidden(parser, "--connect URL", "production/network connection is forbidden")
      forbidden(parser, "--database-url URL", "production connection is forbidden")
      forbidden(parser, "--url URL", "network connection is forbidden")
      forbidden(parser, "--execute", "target execution is forbidden in static PR verification")
      forbidden(parser, "--run-tests", "target execution is forbidden in static PR verification")
    end
  end

  def forbidden(parser, flag, message)
    parser.on(flag) do
      raise RailsFormal::PrCi::PolicyViolation.new(
        "#{message} (#{flag.split(/[ =]/).first})", code: "forbidden_option"
      )
    end
  end

  def render_text(document, target)
    if target == "private"
      lines = [
        "classification: #{document['classification']}",
        "merge_safe: #{document['merge_safe']}",
        "gate_decision: #{document['gate_decision']}",
        "base: #{document.dig('base', 'revision')} head: #{document.dig('head', 'revision')}",
        "changed_files: #{document['changed_files'].length}",
        "affected_properties: #{document['affected_properties'].map { |row| row['id'] }.join(', ')}",
        "permission_changes: #{document['permission_changes'].map { |row| "#{row['change']}:#{row['property']}" }.join(', ')}",
        "state_changes: #{document['state_changes'].length} effect_changes: #{document['effect_changes'].length}",
        "unverified_dependencies: #{document['unverified_dependencies'].map { |row| row['id'] }.join(', ')}",
        "analysis_blockers: #{document['analysis_blockers'].map { |row| row['code'] }.join(', ')}"
      ]
      lines.join("\n")
    else
      counts = document.fetch("counts")
      [
        "classification: #{document['classification']}",
        "merge_safe: #{document['merge_safe']}",
        "gate_decision: #{document['gate_decision']}",
        "counts: changed_files=#{counts['changed_files']} affected_properties=#{counts['affected_properties']} " \
          "permission_changes=#{counts['permission_changes']} state_changes=#{counts['state_changes']} " \
          "effect_changes=#{counts['effect_changes']} unverified_dependencies=#{counts['unverified_dependencies']} " \
          "analysis_blockers=#{counts['analysis_blockers']}"
      ].join("\n")
    end
  end

  def print_help
    puts BANNER
    puts ""
    puts "Static PR verification (Issue #198 W-RF01.4, RF01.C3)."
    puts "Compares two independent base/head checkouts, reuses the #40 semantic diff PR report,"
    puts "reports affected properties, allow<->deny, state/effect changes, unverified dependencies,"
    puts "reproduction commands, and required gate outcomes. Missing/failed gates are never merge safe."
    puts ""
    puts "Options:"
    puts "  --base-checkout PATH        Independent base checkout"
    puts "  --head-checkout PATH        Independent head checkout"
    puts "  --workspace DIR             Local output workspace outside both checkouts"
    puts "  --input PATH                Versioned PR CI input JSON"
    puts "  --contract REL_PATH         Contract JSON path relative to both checkouts"
    puts "  --domains PATH              Finite domains JSON"
    puts "  --properties PATH           Changed path -> property mapping JSON"
    puts "  --dependencies PATH         Dependency verification records JSON"
    puts "  --replay PATH               Implementation replay evidence JSON"
    puts "  --gates PATH                Supplied external gate evidence JSON"
    puts "  --required-gate ID          Additional required gate id (repeatable)"
    puts "  --base-revision/--head-revision SHA  Verify checkout revisions"
    puts "  --smt                       Request optional SMT status"
    puts "  --timeout SECONDS           Overall timeout in seconds (default: 60)"
    puts "  --output-private PATH       Local private report path (default: WORKSPACE/private-report.json)"
    puts "  --output-anonymous PATH     Anonymous aggregate path (default: WORKSPACE/anonymous-summary.json)"
    puts "  --stdout anonymous|private  stdout target (default: anonymous)"
    puts "  --format json|text          stdout format (default: json)"
    puts "  -h, --help                  Show this help"
    puts ""
    puts "Privacy: the local private report contains paths, commits, identifiers, and reproduction commands;"
    puts "the anonymous summary contains only aggregate counts and statuses. Neither output is uploaded."
    puts "Safety: target Ruby code is not executed; production/network/LLM options are rejected."
    puts "Exit codes: 0 merge safe, 2 invalid input/options, 3 not merge safe/rejected, 124 timeout."
    0
  end
end

exit RailsFormalPrCiCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
