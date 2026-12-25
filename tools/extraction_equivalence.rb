#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "optparse"
require_relative "../lib/rails_formal/extraction_equivalence"
require_relative "../lib/rails_formal/governance"
require_relative "../lib/rails_formal/validation"

module ExtractionEquivalenceCLI
  module_function

  KIND = RailsFormal::ExtractionEquivalence::KIND
  E = RailsFormal::ExtractionEquivalence

  USAGE = <<~TEXT
    Usage:
      ruby tools/extraction_equivalence.rb verify --root PATH [--candidates PATH] [--plan PATH] [--workspace DIR] [--output PATH] [--seed N] [--extended-samples N] [--timeout SECONDS] [--runtime-ruby PATH] [--rails-ruby PATH] [--quint-bin PATH]
      ruby tools/extraction_equivalence.rb validate --input PATH
      ruby tools/extraction_equivalence.rb --help

    Issue #200 / W-RF03.3 / RF03.C2.

    verify    Bind W-RF03.2 extraction candidates to Lean equivalence/refinement
              theorems, run an independent CRuby exhaustive/PBT oracle, replay a
              Quint trace against CRuby, and execute isolated real CRuby/Rails
              before/after replay on temporary copies. Never edits the scanned
              checkout. Missing contracts/types/assumptions yield proposal_only,
              missing tools yield blocked; intended specification changes are
              rejected as non-equivalent.

    validate  Validate an extraction-equivalence evidence JSON document against
              the versioned schema and semantic consistency invariants.

    Exit codes:
      0  proved_under_contract
      1  failed / counterexample_found
      2  invalid CLI input
      3  proposal_only / blocked / unsupported
      124 timeout
  TEXT

  FORBIDDEN_OPTIONS = {
    "--apply" => "automatic refactoring/application is forbidden; only isolated temporary copies are replayed",
    "--write-source" => "target source modification is forbidden",
    "--modify" => "target source modification is forbidden",
    "--llm" => "external LLM transmission is forbidden",
    "--send-to-llm" => "external LLM transmission is forbidden",
    "--provider NAME" => "external LLM providers are forbidden",
    "--model NAME" => "external LLM models are forbidden",
    "--openai" => "external LLM providers are forbidden",
    "--gemini" => "external LLM providers are forbidden",
    "--production" => "production application is forbidden without approval",
    "--deploy" => "deployment/application is forbidden without approval"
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
    when "verify" then verify(args)
    when "validate" then validate(args)
    else
      warn "extraction_equivalence: unknown command #{command.inspect}"
      warn USAGE
      2
    end
  rescue ForbiddenOption => error
    warn "extraction_equivalence: #{error.message}"
    3
  rescue OptionParser::ParseError, RailsFormal::ExtractionEquivalence::InvalidInput,
         RailsFormal::ExtractionEquivalence::InvalidPlan, ArgumentError => error
    warn "extraction_equivalence: #{error.message}"
    2
  rescue JSON::ParserError => error
    warn "extraction_equivalence: invalid JSON: #{error.message}"
    2
  end

  def verify(args)
    options = {
      root: Dir.pwd, candidates: nil, plan: nil, workspace: nil, output: nil,
      seed: 1, extended_samples: E::DEFAULT_EXTENDED_SAMPLES, timeout: 120,
      runtime_ruby: nil, rails_ruby: nil, quint_bin: nil
    }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/extraction_equivalence.rb verify --root PATH [options]"
      opts.on("--root PATH", "Neutral Rails checkout/fixture root") { |value| options[:root] = File.expand_path(value) }
      opts.on("--candidates PATH", "W-RF03.2 candidates JSON (default: generate statically)") { |value| options[:candidates] = File.expand_path(value) }
      opts.on("--plan PATH", "Independent equivalence plan JSON (default: formal/equivalence_plan.json)") { |value| options[:plan] = File.expand_path(value) }
      opts.on("--workspace DIR", "Workspace outside the scanned checkout for isolated artifacts") { |value| options[:workspace] = File.expand_path(value) }
      opts.on("--output PATH", "Write evidence JSON to PATH") { |value| options[:output] = File.expand_path(value) }
      opts.on("--seed N", Integer, "Deterministic PBT seed (default: 1)") { |value| options[:seed] = value }
      opts.on("--extended-samples N", Integer, "Seeded PBT samples per candidate (default: 128)") { |value| options[:extended_samples] = value }
      opts.on("--timeout SECONDS", Integer, "Per-command timeout in seconds (default: 120)") { |value| options[:timeout] = value }
      opts.on("--runtime-ruby PATH", "CRuby executable for PBT runtime") { |value| options[:runtime_ruby] = File.expand_path(value) }
      opts.on("--rails-ruby PATH", "Rails-capable Ruby executable") { |value| options[:rails_ruby] = File.expand_path(value) }
      opts.on("--quint-bin PATH", "Quint executable") { |value| options[:quint_bin] = File.expand_path(value) }
      FORBIDDEN_OPTIONS.each do |flag, message|
        opts.on(flag) { raise ForbiddenOption, message }
      end
    end
    parser.parse!(args)
    raise OptionParser::InvalidArgument, "unexpected arguments: #{args.join(' ')}" unless args.empty?
    raise RailsFormal::ExtractionEquivalence::InvalidInput, "timeout must be a positive integer" unless options[:timeout].is_a?(Integer) && options[:timeout].positive?
    raise RailsFormal::ExtractionEquivalence::InvalidInput, "extended-samples must be a positive integer" unless options[:extended_samples].is_a?(Integer) && options[:extended_samples].positive?

    document = E.verify(
      root: options.fetch(:root),
      candidates_path: options[:candidates],
      plan_path: options[:plan],
      workspace: options[:workspace],
      seed: options.fetch(:seed),
      extended_samples: options.fetch(:extended_samples),
      timeout: options.fetch(:timeout),
      runtime_ruby: options[:runtime_ruby],
      rails_ruby: options[:rails_ruby],
      quint_bin: options[:quint_bin]
    )
    status = document.fetch("status")
    exit_code = case status
                when "proved_under_contract" then 0
                when "failed", "counterexample_found" then 1
                when "timeout" then 124
                else 3
                end
    if options[:output]
      output = File.expand_path(options.fetch(:output))
      RailsFormal::Governance.write_json(output, document)
      summary = {
        "schema_version" => 1,
        "kind" => KIND,
        "status" => status,
        "reason" => document["reason"],
        "output" => File.basename(output),
        "output_sha256" => Digest::SHA256.file(output).hexdigest,
        "test_counts" => document["test_counts"],
        "candidate_statuses" => Array(document["candidates"]).to_h { |candidate| [candidate["function_name"], candidate["status"]] }
      }
      puts JSON.pretty_generate(summary)
    else
      puts JSON.pretty_generate(document)
    end
    exit_code
  end

  def validate(args)
    options = { input: nil }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/extraction_equivalence.rb validate --input PATH"
      opts.on("--input PATH", "Extraction equivalence evidence JSON") { |value| options[:input] = File.expand_path(value) }
      FORBIDDEN_OPTIONS.each do |flag, message|
        opts.on(flag) { raise ForbiddenOption, message }
      end
    end
    parser.parse!(args)
    raise OptionParser::InvalidArgument, "unexpected arguments: #{args.join(' ')}" unless args.empty?
    raise OptionParser::InvalidArgument, "--input PATH is required" unless options[:input]

    document = JSON.parse(File.binread(options.fetch(:input)))
    RailsFormal::Validation.extraction_equivalence!(document)
    puts JSON.pretty_generate(
      "schema_version" => 1,
      "kind" => KIND,
      "status" => "valid",
      "document_status" => document.fetch("status"),
      "candidate_count" => Array(document["candidates"]).length,
      "test_counts" => document.fetch("test_counts")
    )
    0
  rescue ArgumentError, SystemCallError => error
    puts JSON.generate("schema_version" => 1, "kind" => KIND, "status" => "invalid", "error" => error.message)
    warn "extraction_equivalence: #{error.message}"
    1
  end
end

exit(ExtractionEquivalenceCLI.run(ARGV)) if $PROGRAM_NAME == __FILE__
