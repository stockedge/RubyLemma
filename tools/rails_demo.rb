#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "time"
require_relative "../lib/rails_formal/neutral_rails_demo"

module RailsFormalDemoCLI
  module_function

  BANNER = "Usage: ruby tools/rails_demo.rb [options]"

  def run(argv)
    argv = argv.dup
    return print_help if argv.empty? || argv.include?("-h") || argv.include?("--help")

    options = {
      roots: RailsFormal::NeutralRailsDemo.default_roots,
      timeout: 60,
      format: "json",
      selected: [],
      allow_execution: false,
      expectations: RailsFormal::NeutralRailsDemo::EXPECTATIONS_PATH,
      rule_changed_paths: [],
      rule_revoked: []
    }
    parser = build_parser(options)
    begin
      parser.parse!(argv)
    rescue OptionParser::ParseError => error
      warn "rails_demo: #{error.message}"
      return 2
    end
    unless argv.empty?
      warn "rails_demo: unexpected arguments: #{argv.join(' ')}"
      return 2
    end
    unless %w[json text].include?(options.fetch(:format))
      warn "rails_demo: unknown format #{options.fetch(:format).inspect}"
      return 2
    end
    unless options[:workspace]
      warn "rails_demo: --workspace DIR is required"
      return 2
    end

    rule_provenance = options[:rule_provenance] ? JSON.parse(File.read(File.expand_path(options[:rule_provenance]), encoding: "utf-8")) : nil
    rule_reviewer_keys = options[:rule_reviewer_keys] ? JSON.parse(File.read(File.expand_path(options[:rule_reviewer_keys]), encoding: "utf-8")) : {}
    rule_now = options[:rule_now] ? Time.iso8601(options[:rule_now].to_s) : nil
    runner = RailsFormal::NeutralRailsDemo::Runner.new(
      roots: options.fetch(:roots),
      workspace: options.fetch(:workspace),
      real_rails: options.fetch(:real_rails, false),
      timeout: options.fetch(:timeout),
      expectations_path: options.fetch(:expectations),
      selected_ids: options.fetch(:selected),
      spec_model: options[:spec_model],
      refinement: options[:refinement],
      verification_plan_registry: options[:verification_plan_registry],
      quint: options[:quint],
      rule_provenance: rule_provenance,
      rule_id: options[:rule_id],
      rule_changed_paths: options.fetch(:rule_changed_paths),
      rule_root: options[:rule_root],
      rule_reviewer_keys: rule_reviewer_keys,
      rule_trusted_reviewers: options[:rule_trusted_reviewers] || [],
      rule_revoked_approval_ids: options.fetch(:rule_revoked),
      rule_now: rule_now,
      rule_expected_commit: options[:rule_expected_commit]
    )
    report, exit_code = runner.run(allow_execution: options.fetch(:allow_execution))
    if options.fetch(:format) == "text"
      puts RailsFormal::NeutralRailsDemo.render_text(report)
    else
      puts JSON.pretty_generate(report)
    end
    exit_code
  rescue RailsFormal::NeutralRailsDemo::PolicyViolation => error
    warn "rails_demo: rejected: #{error.code}: #{error.message}"
    3
  rescue RailsFormal::NeutralRailsDemo::InvalidInput, ArgumentError, JSON::ParserError => error
    warn "rails_demo: #{error.message}"
    2
  rescue Timeout::Error
    warn "rails_demo: timed out; no partial result accepted"
    124
  rescue SystemCallError, IOError => error
    warn "rails_demo: #{error.class}: #{error.message}"
    2
  end

  def build_parser(options)
    OptionParser.new do |parser|
      parser.banner = BANNER
      parser.on("--workspace DIR", "Output workspace outside both scanned checkouts (required)") do |value|
        options[:workspace] = value
      end
      parser.on("--rails-example PATH", "neutral rails_example checkout") do |value|
        options[:roots]["rails_example"] = value
      end
      parser.on("--consumer PATH", "independent neutral Rails consumer checkout") do |value|
        options[:roots]["neutral_consumer"] = value
      end
      parser.on("--consumer-root PATH", "Alias for --consumer PATH") do |value|
        options[:roots]["neutral_consumer"] = value
      end
      parser.on("--expectations PATH", "Independent expectations JSON") do |value|
        options[:expectations] = File.expand_path(value)
      end
      parser.on("--real-rails", "Use Rails and SQLite for the neutral consumer") { options[:real_rails] = true }
      parser.on("--allow-execution", "Explicit consent to execute target Ruby in an isolated copy") do
        options[:allow_execution] = true
      end
      parser.on("--select ID", "Selected path id (repeatable; at least 6 required)") do |value|
        options[:selected] << value
      end
      parser.on("--timeout SECONDS", Integer, "Per-command timeout in seconds (default: 60)") do |value|
        options[:timeout] = value
      end
      parser.on("--format NAME", "stdout format: json (default) or text") do |value|
        options[:format] = value
      end
      parser.on("--spec-model PATH", "Specification map model document") { |value| options[:spec_model] = value }
      parser.on("--refinement PATH", "Specification map refinement document") { |value| options[:refinement] = value }
      parser.on("--verification-plan-registry PATH", "Verification plan registry document") do |value|
        options[:verification_plan_registry] = value
      end
      parser.on("--quint PATH", "Quint model included in the specification map") { |value| options[:quint] = value }
      parser.on("--rule-provenance PATH", "Issue #41 RF41.W3 v3 rule provenance JSON to attach as evidence query/display") do |value|
        options[:rule_provenance] = value
      end
      parser.on("--rule-id ID", "Business rule id to query from --rule-provenance") { |value| options[:rule_id] = value }
      parser.on("--rule-changed-path PATH", "Repository-relative changed path for rule impact query (repeatable)") do |value|
        options[:rule_changed_paths] << value
      end
      parser.on("--rule-root PATH", "Root for rule provenance paths (default: engine root)") { |value| options[:rule_root] = value }
      parser.on("--rule-reviewer-keys PATH", "Reviewer keys JSON for rule approval verification") do |value|
        options[:rule_reviewer_keys] = value
      end
      parser.on("--rule-trusted-reviewers LIST", "Comma-separated trusted reviewers for rule approval verification") do |value|
        options[:rule_trusted_reviewers] = value.split(",").map(&:strip)
      end
      parser.on("--rule-revoked-approval ID", "Revoked approval id for rule evidence query") do |value|
        options[:rule_revoked] << value
      end
      parser.on("--rule-now ISO8601", "Evaluation time for rule approval validity") { |value| options[:rule_now] = value }
      parser.on("--rule-expected-commit COMMIT", "Target commit for rule evidence binding") do |value|
        options[:rule_expected_commit] = value
      end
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
      forbidden(parser, "--execute", "use --allow-execution with the isolated demo runner")
      forbidden(parser, "--run-tests", "direct target test execution is forbidden; use isolated demo paths")
    end
  end

  def forbidden(parser, flag, message)
    parser.on(flag) do
      raise RailsFormal::NeutralRailsDemo::PolicyViolation.new(
        "#{message} (#{flag.split(/[ =]/).first})", code: "forbidden_option"
      )
    end
  end

  def print_help
    puts BANNER
    puts ""
    puts "Neutral Rails demonstration (Issue #198 W-RF01.3, RF01.C2)."
    puts "Executes rails_example and an independent neutral Rails consumer in isolated copies,"
    puts "compares independent expectations, captures source spans, and reuses tools/spec_views.rb map."
    puts ""
    puts "Options:"
    puts "  --workspace DIR             Output workspace outside both checkouts (required)"
    puts "  --rails-example PATH        rails_example checkout (default: repo rails_example)"
    puts "  --consumer PATH             neutral consumer checkout (default: repo fixture)"
    puts "  --expectations PATH         independent expectations JSON (versioned schema)"
    puts "  --real-rails                Boot the neutral consumer with Rails and SQLite"
    puts "  --allow-execution           Explicit consent to execute target Ruby in an isolated copy"
    puts "  --select ID                 Selected path id (repeatable; at least 6 paths required)"
    puts "  --timeout SECONDS           Per-command timeout in seconds (default: 60)"
    puts "  --format json|text          stdout format (default: json; includes expected/observed/spans)"
    puts "  --spec-model/--refinement/--verification-plan-registry/--quint PATH"
    puts "  --rule-provenance PATH --rule-id ID [--rule-changed-path PATH] [--rule-reviewer-keys PATH]"
    puts "                              Attach Issue #41 RF41.W3 single-rule evidence/impact query + display (#198)"
    puts "  -h, --help                  Show this help"
    puts ""
    puts "Safety: static inventory rejects symlinks/root escapes/secrets; target Ruby runs only with"
    puts "--allow-execution in a temporary checkout copy with an isolated database, sanitized environment,"
    puts "network denied by default, and explicit timeout. Production, LLM, and network options are rejected."
    puts "Unverified requirements, unknowns, and counterexamples are never promoted to proofs."
    puts "Exit codes: 0 passed, 1 failed/counterexample, 2 invalid input/options, 3 policy/blocked, 124 timeout."
    0
  end
end

exit RailsFormalDemoCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
