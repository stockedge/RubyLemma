#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "optparse"
require_relative "../lib/rails_formal/extraction_candidates"
require_relative "../lib/rails_formal/governance"
require_relative "../lib/rails_formal/validation"

module ExtractionCandidatesCLI
  module_function

  KIND = RailsFormal::ExtractionCandidates::KIND

  USAGE = <<~TEXT
    Usage:
      ruby tools/extraction_candidates.rb generate --root PATH [--rules PATH] [--contract PATH] [--repository NAME] [--output PATH] [--format json|text] [--timeout SECONDS]
      ruby tools/extraction_candidates.rb validate --input PATH
      ruby tools/extraction_candidates.rb --help

    Commands:
      generate  Statically generate safe extraction candidates for duplicated
                authorization/calculation/approval guards in a neutral Rails
                checkout, with typed pure-function proposals, explicit
                DB/effect boundaries, before/after independent contracts, and
                rejected call-order/lazy-eval/callback/transaction negative examples.
      validate  Validate a generated JSON document against the versioned schema
                and semantic validation invariants.

    Safety:
      Never loads or executes target Ruby code, never calls an external LLM/network,
      never edits target source or applies refactoring automatically. Candidate
      status is never a normative specification or proof claim.
  TEXT

  FORBIDDEN_OPTIONS = {
    "--llm" => "external LLM transmission is forbidden; LLM summaries are never normative specifications",
    "--provider NAME" => "external LLM providers are forbidden in W-RF03.2",
    "--model NAME" => "external LLM models are forbidden in W-RF03.2",
    "--openai" => "external LLM providers are forbidden in W-RF03.2",
    "--gemini" => "external LLM providers are forbidden in W-RF03.2",
    "--send-to-llm" => "external LLM transmission is forbidden in W-RF03.2",
    "--apply" => "automatic refactoring/application is forbidden without human review and W-RF03.3 proof/replay",
    "--write-source" => "target source modification is forbidden in candidate generation mode",
    "--modify" => "target source modification is forbidden in candidate generation mode",
    "--execute" => "target Ruby execution is forbidden in static candidate mode",
    "--run" => "target Ruby execution is forbidden in static candidate mode"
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
    when "generate" then generate(args)
    when "validate" then validate(args)
    else
      warn "extraction_candidates: unknown command #{command.inspect}"
      warn USAGE
      2
    end
  rescue ForbiddenOption => error
    warn "extraction_candidates: #{error.message}"
    3
  rescue OptionParser::ParseError, RailsFormal::ExtractionCandidates::InvalidInput,
         RailsFormal::ExtractionCandidates::InvalidContract, ArgumentError => error
    warn "extraction_candidates: #{error.message}"
    2
  rescue JSON::ParserError => error
    warn "extraction_candidates: invalid JSON: #{error.message}"
    2
  end

  def generate(args)
    options = {
      root: Dir.pwd, rules: nil, contract: nil, repository: nil,
      output: nil, format: "json", timeout: 60
    }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/extraction_candidates.rb generate --root PATH [options]"
      opts.on("--root PATH", "Rails checkout/fixture root to scan statically") { |value| options[:root] = File.expand_path(value) }
      opts.on("--rules PATH", "Versioned descriptive rule catalog JSON") { |value| options[:rules] = value }
      opts.on("--contract PATH", "Independent hand-authored contract JSON (default: formal/extraction_contract.json under root if present)") { |value| options[:contract] = value }
      opts.on("--repository NAME", "Neutral repository label for the report") { |value| options[:repository] = value }
      opts.on("--output PATH", "Write full JSON candidates document to PATH") { |value| options[:output] = value }
      opts.on("--format NAME", "stdout format: json (default) or text") { |value| options[:format] = value }
      opts.on("--timeout SECONDS", Integer, "Scan timeout in seconds (default: 60)") { |value| options[:timeout] = value }
      FORBIDDEN_OPTIONS.each do |flag, message|
        opts.on(flag) { raise ForbiddenOption, message }
      end
    end
    parser.parse!(args)
    raise OptionParser::InvalidArgument, "unexpected arguments: #{args.join(' ')}" unless args.empty?
    raise RailsFormal::ExtractionCandidates::InvalidInput, "unknown format #{options[:format].inspect}" unless %w[json text].include?(options[:format])
    raise RailsFormal::ExtractionCandidates::InvalidInput, "timeout must be a positive integer" unless options[:timeout].is_a?(Integer) && options[:timeout].positive?

    root = File.expand_path(options.fetch(:root))
    rules_path = if options[:rules]
      File.expand_path(options[:rules])
    elsif File.file?(RailsFormal::BusinessRuleInventory::DEFAULT_CATALOG)
      RailsFormal::BusinessRuleInventory::DEFAULT_CATALOG
    end
    document = RailsFormal::ExtractionCandidates.generate(
      root: root,
      rules_path: rules_path,
      contract_path: options[:contract] ? File.expand_path(options[:contract]) : nil,
      repository: options[:repository],
      timeout: options[:timeout]
    )
    RailsFormal::Validation.extraction_candidates!(document)

    if options[:output]
      output = File.expand_path(options[:output])
      RailsFormal::Governance.write_json(output, document)
      summary = {
        "schema_version" => 1,
        "kind" => KIND,
        "status" => document.fetch("status"),
        "mode" => document.fetch("mode"),
        "repository" => document.fetch("repository"),
        "candidates" => document.dig("analysis", "candidates"),
        "negative_examples" => document.dig("analysis", "negative_examples"),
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
      opts.banner = "Usage: ruby tools/extraction_candidates.rb validate --input PATH"
      opts.on("--input PATH", "Extraction candidates JSON document to validate") { |value| options[:input] = value }
      FORBIDDEN_OPTIONS.each do |flag, message|
        opts.on(flag) { raise ForbiddenOption, message }
      end
    end
    parser.parse!(args)
    raise OptionParser::InvalidArgument, "unexpected arguments: #{args.join(' ')}" unless args.empty?
    raise OptionParser::InvalidArgument, "--input PATH is required" unless options[:input]

    document = JSON.parse(File.read(File.expand_path(options.fetch(:input)), encoding: "utf-8"))
    RailsFormal::Validation.extraction_candidates!(document)
    puts JSON.pretty_generate(
      "schema_version" => 1,
      "kind" => KIND,
      "status" => "valid",
      "document_status" => document.fetch("status"),
      "candidates" => document.dig("analysis", "candidates"),
      "negative_examples" => document.dig("analysis", "negative_examples")
    )
    0
  rescue RailsFormal::ExtractionCandidates::InvalidInput, ArgumentError, SystemCallError => error
    puts JSON.generate("schema_version" => 1, "kind" => KIND, "status" => "invalid", "error" => error.message)
    warn "extraction_candidates: #{error.message}"
    1
  end

  def text_summary(summary)
    candidates = summary.fetch("candidates")
    negatives = summary.fetch("negative_examples")
    [
      "mode: #{summary.fetch('mode')}",
      "status: #{summary.fetch('status')}",
      "repository: #{summary.dig('repository', 'name')} commit=#{summary.dig('repository', 'commit')} dirty=#{summary.dig('repository', 'dirty')}",
      "candidates: total=#{candidates['total']} safe=#{candidates.dig('by_status', 'safe_candidate_requires_review')} proposal_only=#{candidates.dig('by_status', 'proposal_only')}",
      "negative_examples: total=#{negatives['total']} rejected=#{negatives['rejected']} passed=#{negatives['passed']}",
      "output: #{summary.fetch('output')}",
      "output_sha256: #{summary.fetch('output_sha256')}"
    ].join("\n")
  end

  def text_report(document)
    lines = [
      "mode: #{document.fetch('mode')}",
      "status: #{document.fetch('status')}",
      "repository: #{document.dig('repository', 'name')} commit=#{document.dig('repository', 'commit')}",
      "independent_contract: #{document.dig('independent_contract', 'status')} path=#{document.dig('independent_contract', 'path')}"
    ]
    document.fetch("candidates").each do |candidate|
      lines << "candidate #{candidate.fetch('id')} kind=#{candidate.fetch('kind')} name=#{candidate.fetch('name')} status=#{candidate.fetch('status')} files=#{candidate.fetch('files').length} sites=#{candidate.fetch('sites').length}"
    end
    document.fetch("negative_examples").each do |example|
      lines << "negative #{example.fetch('id')} kind=#{example.fetch('mutation_kind')} observed=#{example.fetch('observed_status')} check=#{example.fetch('negative_example_status')} fields=#{Array(example['mismatch_fields']).join(',')}"
    end
    lines.join("\n")
  end
end

exit(ExtractionCandidatesCLI.run(ARGV)) if $PROGRAM_NAME == __FILE__
