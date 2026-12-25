#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "optparse"
require_relative "../lib/rails_formal/extraction_effectiveness"
require_relative "../lib/rails_formal/validation"

module ExtractionEffectivenessCLI
  module_function

  KIND = RailsFormal::ExtractionEffectiveness::KIND
  E = RailsFormal::ExtractionEffectiveness

  USAGE = <<~TEXT
    Usage:
      ruby tools/extraction_effectiveness.rb measure --root PATH [--workspace DIR] [--candidates PATH] [--equivalence PATH] [--study PATH] [--study-root PATH] [--rules PATH] [--output PATH] [--timeout SECONDS]
      ruby tools/extraction_effectiveness.rb validate --input PATH
      ruby tools/extraction_effectiveness.rb --help

    Issue #200 / W-RF03.4 / RF03.C3.

    measure   Measure before/after rule duplication, source-to-spec traceability,
              and optional #43 comprehension metrics on an isolated copy of the
              neutral Rails fixture. Binds optional W-RF03.3 proof/replay
              evidence and never applies a refactoring to the scanned checkout.
              Without a completed human study the status is unverified and
              makes no comprehension claim. LOC is auxiliary only.

    validate  Validate an effectiveness measurement JSON document against the
              versioned schema and semantic consistency invariants.

    Exit codes:
      0  measured (semantic preservation bound and independent #43 study verified)
      1  rejected / invalid evidence
      2  invalid CLI input
      3  unverified / incomplete (human evaluation absent or explicit gaps)
      124 timeout
  TEXT

  FORBIDDEN_OPTIONS = {
    "--apply" => "automatic refactoring/application is forbidden; only isolated temporary copies are measured",
    "--write-source" => "target source modification is forbidden",
    "--modify" => "target source modification is forbidden",
    "--llm" => "external LLM transmission is forbidden",
    "--send-to-llm" => "external LLM transmission is forbidden",
    "--provider NAME" => "external LLM providers are forbidden",
    "--model NAME" => "external LLM models are forbidden",
    "--openai" => "external LLM providers are forbidden",
    "--gemini" => "external LLM providers are forbidden",
    "--production" => "production application is forbidden without approval",
    "--deploy" => "deployment/application is forbidden without approval",
    "--close-issue" => "Issue closing is forbidden without independent review and #84 gates"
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
    when "measure" then measure(args)
    when "validate" then validate(args)
    else
      warn "extraction_effectiveness: unknown command #{command.inspect}"
      warn USAGE
      2
    end
  rescue ForbiddenOption => error
    warn "extraction_effectiveness: #{error.message}"
    3
  rescue OptionParser::ParseError, RailsFormal::ExtractionEffectiveness::InvalidInput,
         RailsFormal::ExtractionCandidates::InvalidInput, ArgumentError => error
    warn "extraction_effectiveness: #{error.message}"
    2
  rescue JSON::ParserError => error
    warn "extraction_effectiveness: invalid JSON: #{error.message}"
    2
  end

  def measure(args)
    options = {
      root: Dir.pwd, workspace: nil, candidates: nil, equivalence: nil,
      study: nil, study_root: nil, rules: nil, output: nil, timeout: 120
    }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/extraction_effectiveness.rb measure --root PATH [options]"
      opts.on("--root PATH", "Neutral Rails checkout/fixture root") { |value| options[:root] = File.expand_path(value) }
      opts.on("--workspace DIR", "Workspace outside the scanned checkout") { |value| options[:workspace] = File.expand_path(value) }
      opts.on("--candidates PATH", "W-RF03.2 candidates JSON (default: generate statically)") { |value| options[:candidates] = File.expand_path(value) }
      opts.on("--equivalence PATH", "W-RF03.3 equivalence evidence JSON") { |value| options[:equivalence] = File.expand_path(value) }
      opts.on("--study PATH", "#43 comprehension study JSON") { |value| options[:study] = File.expand_path(value) }
      opts.on("--study-root PATH", "Root for resolving study raw-response artifacts") { |value| options[:study_root] = File.expand_path(value) }
      opts.on("--rules PATH", "Versioned descriptive rule catalog JSON") { |value| options[:rules] = File.expand_path(value) }
      opts.on("--output PATH", "Write full effectiveness JSON to PATH") { |value| options[:output] = File.expand_path(value) }
      opts.on("--timeout SECONDS", Integer, "Per-command timeout in seconds (default: 120)") { |value| options[:timeout] = value }
      FORBIDDEN_OPTIONS.each do |flag, message|
        opts.on(flag) { raise ForbiddenOption, message }
      end
    end
    parser.parse!(args)
    raise OptionParser::InvalidArgument, "unexpected arguments: #{args.join(' ')}" unless args.empty?
    raise RailsFormal::ExtractionEffectiveness::InvalidInput, "timeout must be a positive integer" unless options[:timeout].is_a?(Integer) && options[:timeout].positive?

    document = E.measure(
      root: options.fetch(:root),
      workspace: options[:workspace],
      candidates_path: options[:candidates],
      equivalence_path: options[:equivalence],
      study_path: options[:study],
      study_root: options[:study_root],
      rules_path: options[:rules],
      timeout: options.fetch(:timeout)
    )
    exit_code = case document.fetch("status")
                when "measured" then 0
                when "rejected" then 1
                else 3
                end
    if options[:output]
      output = File.expand_path(options.fetch(:output))
      File.binwrite(output, JSON.pretty_generate(document) + "\n")
      summary = {
        "schema_version" => 1,
        "kind" => KIND,
        "status" => document.fetch("status"),
        "reason" => document["reason"],
        "output" => File.basename(output),
        "output_sha256" => Digest::SHA256.file(output).hexdigest,
        "test_counts" => document["test_counts"],
        "comprehension_status" => document.dig("metrics", "comprehension", "status"),
        "human_results_claimed" => document.dig("governance", "human_results_claimed"),
        "duplicate_groups_before" => document.dig("metrics", "rule_duplication", "before", "duplicate_group_count"),
        "duplicate_groups_after" => document.dig("metrics", "rule_duplication", "after", "duplicate_group_count"),
        "traceability_before" => document.dig("metrics", "source_to_spec_traceability", "before", "traceable_to_spec_rate"),
        "traceability_after" => document.dig("metrics", "source_to_spec_traceability", "after", "traceable_to_spec_rate")
      }
      puts JSON.pretty_generate(summary)
    else
      puts JSON.pretty_generate(document)
    end
    exit_code
  rescue RailsFormal::ExtractionEffectiveness::InvalidInput => error
    if error.message.include?("timed out")
      warn "extraction_effectiveness: #{error.message}"
      return 124
    end
    raise
  end

  def validate(args)
    options = { input: nil }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/extraction_effectiveness.rb validate --input PATH"
      opts.on("--input PATH", "Effectiveness measurement JSON document") { |value| options[:input] = File.expand_path(value) }
      FORBIDDEN_OPTIONS.each do |flag, message|
        opts.on(flag) { raise ForbiddenOption, message }
      end
    end
    parser.parse!(args)
    raise OptionParser::InvalidArgument, "unexpected arguments: #{args.join(' ')}" unless args.empty?
    raise OptionParser::InvalidArgument, "--input PATH is required" unless options[:input]

    document = JSON.parse(File.binread(options.fetch(:input)))
    RailsFormal::Validation.extraction_effectiveness!(document)
    puts JSON.pretty_generate(
      "schema_version" => 1,
      "kind" => KIND,
      "status" => "valid",
      "document_status" => document.fetch("status"),
      "candidates" => document.dig("test_counts", "candidates"),
      "duplicate_groups_before" => document.dig("metrics", "rule_duplication", "before", "duplicate_group_count"),
      "duplicate_groups_after" => document.dig("metrics", "rule_duplication", "after", "duplicate_group_count"),
      "human_results_claimed" => document.dig("governance", "human_results_claimed")
    )
    0
  rescue ArgumentError, SystemCallError => error
    puts JSON.generate("schema_version" => 1, "kind" => KIND, "status" => "invalid", "error" => error.message)
    warn "extraction_effectiveness: #{error.message}"
    1
  end
end

exit(ExtractionEffectivenessCLI.run(ARGV)) if $PROGRAM_NAME == __FILE__
