#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "optparse"
require_relative "../lib/rails_formal/gap_200_sideeffect_equiv"

module Gap200SideeffectEquivCLI
  module_function

  KIND = RailsFormal::Gap200SideeffectEquiv::KIND
  G = RailsFormal::Gap200SideeffectEquiv

  USAGE = <<~TEXT
    Usage:
      ruby tools/gap_200_sideeffect_equiv.rb verify [--root PATH] [--workspace DIR] [--output PATH] [--timeout SECONDS] [--seed N]
      ruby tools/gap_200_sideeffect_equiv.rb compare --before FILE --after FILE [--contract FILE] [--scenario ID]
      ruby tools/gap_200_sideeffect_equiv.rb observe --scenario ID [--variant before|after] [--mutation NAME]
      ruby tools/gap_200_sideeffect_equiv.rb validate --input FILE
      ruby tools/gap_200_sideeffect_equiv.rb --help

    Issue #200 / GAP.200.1 + GAP.200.2 / W-RF03 extended side-effect equivalence.

    verify    Execute isolated neutral before/after scenarios and compare extended
              observation traces covering return value, side effects, DB write
              order/rollback, exceptions (type/message), emitted events
              (order/payload), external calls, transaction boundaries, and
              optimistic-lock/idempotency concurrency. Negative mutations with
              equal return values (missing DB update, swallowed exception,
              partial update, missing/reordered events, double execution) are
              rejected as non_equivalent. Unobserved channels and unverified or
              out-of-scope external I/O remain unverified/out_of_scope and are
              never promoted to semantic preservation.

    compare   Compare two observation trace JSON files against the fixed
              observation contract and report equivalent / non_equivalent /
              unverified / out_of_scope.

    observe   Emit one extended observation trace for a declared scenario.

    validate  Validate a GAP.200 evidence or comparison JSON document.

    Exit codes:
      0  semantic_preservation_verified / equivalent / valid
      1  non_equivalent / invalid document
      2  invalid CLI input
      3  unverified / out_of_scope / blocked / forbidden option
      124 timeout
  TEXT

  FORBIDDEN_OPTIONS = {
    "--apply" => "automatic refactoring/application is forbidden; only isolated temporary copies are observed",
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
    original_argv = args.dup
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
    when "verify" then verify(args, original_argv: original_argv)
    when "compare" then compare(args)
    when "observe" then observe(args)
    when "validate" then validate(args)
    else
      warn "gap_200_sideeffect_equiv: unknown command #{command.inspect}"
      warn USAGE
      2
    end
  rescue ForbiddenOption => error
    warn "gap_200_sideeffect_equiv: #{error.message}"
    3
  rescue OptionParser::ParseError, G::InvalidInput,
         RailsFormal::ExtractionCandidates::InvalidInput,
         RailsFormal::ExtractionCandidates::InvalidContract, ArgumentError => error
    warn "gap_200_sideeffect_equiv: #{error.message}"
    2
  rescue JSON::ParserError => error
    warn "gap_200_sideeffect_equiv: invalid JSON: #{error.message}"
    2
  end

  def add_forbidden_options(parser)
    FORBIDDEN_OPTIONS.each do |flag, message|
      parser.on(flag) { raise ForbiddenOption, message }
    end
  end

  def verify(args, original_argv: args)
    options = {
      root: G::DEFAULT_FIXTURE_ROOT, workspace: nil, output: nil, timeout: 120, seed: 200
    }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/gap_200_sideeffect_equiv.rb verify [--root PATH] [options]"
      opts.on("--root PATH", "Neutral Rails fixture root") { |value| options[:root] = File.expand_path(value) }
      opts.on("--workspace DIR", "Workspace outside the scanned checkout") { |value| options[:workspace] = File.expand_path(value) }
      opts.on("--output PATH", "Write GAP.200 evidence JSON to PATH") { |value| options[:output] = File.expand_path(value) }
      opts.on("--timeout SECONDS", Integer, "Per-step timeout in seconds (default: 120)") { |value| options[:timeout] = value }
      opts.on("--seed N", Integer, "Deterministic seed metadata (default: 200)") { |value| options[:seed] = value }
      add_forbidden_options(opts)
    end
    parser.parse!(args)
    raise OptionParser::InvalidArgument, "unexpected arguments: #{args.join(' ')}" unless args.empty?
    raise G::InvalidInput, "timeout must be a positive integer" unless options[:timeout].is_a?(Integer) && options[:timeout].positive?

    document = G.verify(
      root: options.fetch(:root),
      workspace: options[:workspace],
      timeout: options.fetch(:timeout),
      seed: options.fetch(:seed)
    )
    status = document.fetch("status")
    exit_code = case status
                when "semantic_preservation_verified" then 0
                when "non_equivalent", "rejected" then 1
                when "timeout" then 124
                else 3
                end
    attach_command_evidence!(document, options, original_argv, exit_code)
    if options[:output]
      output = File.expand_path(options.fetch(:output))
      File.binwrite(output, JSON.pretty_generate(document) + "\n")
      summary = {
        "schema_version" => 1,
        "kind" => KIND,
        "status" => status,
        "reason" => document["reason"],
        "output" => File.basename(output),
        "output_sha256" => Digest::SHA256.file(output).hexdigest,
        "semantic_preservation_promoted" => document["semantic_preservation_promoted"],
        "test_counts" => document["test_counts"],
        "scenario_statuses" => Array(document["scenarios"]).to_h { |row| [row["id"], row["status"]] },
        "negative_mutations" => Array(document["negative_mutations"]).to_h do |row|
          [row["id"], {
            "observed_status" => row["observed_status"],
            "rejected_as_non_equivalent" => row["rejected_as_non_equivalent"],
            "return_value_equal" => row["return_value_equal"]
          }]
        end,
        "honesty_cases" => Array(document["honesty_cases"]).to_h do |row|
          [row["id"], {
            "observed_status" => row["observed_status"],
            "promoted_to_semantic_preservation" => row["promoted_to_semantic_preservation"],
            "fail_closed" => row["fail_closed"]
          }]
        end
      }
      puts JSON.pretty_generate(summary)
    else
      puts JSON.pretty_generate(document)
    end
    exit_code
  end

  def attach_command_evidence!(document, options, original_argv, exit_code)
    scenarios = Array(document["scenarios"])
    mutations = Array(document["negative_mutations"])
    honesty = Array(document["honesty_cases"])
    checks = scenarios.map do |row|
      comparison = row.fetch("comparison")
      {
        "id" => "scenario:#{row.fetch('id')}",
        "kind" => "scenario",
        "expected_status" => "equivalent",
        "observed_status" => row.fetch("status"),
        "exit_code" => exit_code,
        "initial_db_sha256" => row.dig("before", "initial_db_sha256"),
        "expected_observation_sha256" => comparison.fetch("before_trace_sha256"),
        "actual_observation_sha256" => comparison.fetch("after_trace_sha256"),
        "observation_payloads" => "embedded_in_scenario:#{row.fetch('id')}"
      }
    end
    checks.concat(mutations.map do |row|
      {
        "id" => "mutation:#{row.fetch('id')}",
        "kind" => "negative_mutation",
        "expected_status" => "non_equivalent",
        "observed_status" => row.fetch("observed_status"),
        "exit_code" => exit_code,
        "initial_db_sha256" => row.dig("before", "initial_db_sha256"),
        "expected_observation_sha256" => row.fetch("before_trace_sha256"),
        "actual_observation_sha256" => row.fetch("mutated_trace_sha256"),
        "observation_payloads" => "embedded_in_mutation:#{row.fetch('id')}"
      }
    end)
    checks.concat(honesty.map do |row|
      comparison = row.fetch("comparison")
      {
        "id" => "honesty:#{row.fetch('id')}",
        "kind" => "fail_closed_scope_check",
        "expected_status" => row.fetch("expected_status"),
        "observed_status" => row.fetch("observed_status"),
        "exit_code" => exit_code,
        "initial_db_sha256" => G.canonical_sha256(row.fetch("expected_observation").dig("db", "initial_state")),
        "expected_observation_sha256" => comparison.fetch("before_trace_sha256"),
        "actual_observation_sha256" => comparison.fetch("after_trace_sha256"),
        "observation_payloads" => "embedded_in_honesty:#{row.fetch('id')}"
      }
    end)
    root_label = if options.fetch(:root) == G::DEFAULT_FIXTURE_ROOT
                   "<default neutral fixture>"
                 elsif options.fetch(:root).start_with?(File.expand_path("..", __dir__) + File::SEPARATOR)
                   options.fetch(:root).delete_prefix(File.expand_path("..", __dir__) + File::SEPARATOR)
                 else
                   "<external neutral fixture>"
                 end
    argv_template = ["ruby", "tools/gap_200_sideeffect_equiv.rb", "verify", "--root", root_label,
                     "--workspace", "<isolated workspace>", "--output", "<evidence output>",
                     "--timeout", options.fetch(:timeout).to_s, "--seed", options.fetch(:seed).to_s]
    document["commands"] = [{
      "id" => "gap200_verify",
      "status" => exit_code.zero? ? "executed" : "failed",
      "argv_template" => argv_template,
      "provided_options" => original_argv.select { |arg| arg.start_with?("--") }.map { |arg| arg.split("=", 2).first }.uniq,
      "exit_code" => exit_code,
      "covered_check_ids" => checks.map { |check| check.fetch("id") },
      "checks" => checks,
      "command_sha256" => Digest::SHA256.hexdigest(JSON.generate(argv_template))
    }]
    G.validate_evidence!(document)
    document
  end

  def read_json_file(path, label)
    expanded = File.expand_path(path.to_s)
    raise ArgumentError, "#{label} not found: #{File.basename(expanded)}" unless File.file?(expanded)

    JSON.parse(File.binread(expanded))
  end

  def compare(args)
    options = { before: nil, after: nil, contract: nil, scenario: nil }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/gap_200_sideeffect_equiv.rb compare --before FILE --after FILE"
      opts.on("--before FILE", "Before observation trace JSON") { |value| options[:before] = File.expand_path(value) }
      opts.on("--after FILE", "After observation trace JSON") { |value| options[:after] = File.expand_path(value) }
      opts.on("--contract FILE", "Observation contract JSON (default: built-in contract)") { |value| options[:contract] = File.expand_path(value) }
      opts.on("--scenario ID", "Scenario ID for contract expectations") { |value| options[:scenario] = value }
      add_forbidden_options(opts)
    end
    parser.parse!(args)
    raise OptionParser::InvalidArgument, "unexpected arguments: #{args.join(' ')}" unless args.empty?
    raise OptionParser::InvalidArgument, "--before FILE is required" unless options[:before]
    raise OptionParser::InvalidArgument, "--after FILE is required" unless options[:after]

    before_doc = read_json_file(options.fetch(:before), "before trace")
    after_doc = read_json_file(options.fetch(:after), "after trace")
    before_trace = before_doc.is_a?(Hash) && before_doc["trace"].is_a?(Hash) ? before_doc["trace"] : before_doc
    after_trace = after_doc.is_a?(Hash) && after_doc["trace"].is_a?(Hash) ? after_doc["trace"] : after_doc
    contract = if options[:contract]
                 read_json_file(options.fetch(:contract), "contract")
               else
                 G.default_contract
               end
    comparison = G.compare_observations(before_trace, after_trace, contract, scenario_id: options[:scenario])
    puts JSON.pretty_generate(comparison)
    case comparison.fetch("status")
    when "equivalent" then 0
    when "non_equivalent" then 1
    else 3
    end
  end

  def observe(args)
    options = { scenario: nil, variant: "after", mutation: nil }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/gap_200_sideeffect_equiv.rb observe --scenario ID [--variant before|after]"
      opts.on("--scenario ID", "Declared scenario ID") { |value| options[:scenario] = value }
      opts.on("--variant NAME", "before or after (default: after)") { |value| options[:variant] = value }
      opts.on("--mutation NAME", "Negative mutation ID") { |value| options[:mutation] = value }
      add_forbidden_options(opts)
    end
    parser.parse!(args)
    raise OptionParser::InvalidArgument, "unexpected arguments: #{args.join(' ')}" unless args.empty?
    raise OptionParser::InvalidArgument, "--scenario ID is required" unless options[:scenario]

    trace = G.observe_scenario(
      options.fetch(:scenario),
      variant: options.fetch(:variant),
      mutation: options[:mutation]
    )
    puts JSON.pretty_generate(trace)
    0
  end

  def validate(args)
    options = { input: nil }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/gap_200_sideeffect_equiv.rb validate --input FILE"
      opts.on("--input FILE", "GAP.200 evidence or comparison JSON") { |value| options[:input] = File.expand_path(value) }
      add_forbidden_options(opts)
    end
    parser.parse!(args)
    raise OptionParser::InvalidArgument, "unexpected arguments: #{args.join(' ')}" unless args.empty?
    raise OptionParser::InvalidArgument, "--input FILE is required" unless options[:input]

    document = JSON.parse(File.binread(options.fetch(:input)))
    kind = document.is_a?(Hash) ? document["kind"] : nil
    if kind == "rails_formal_gap_200_trace_comparison"
      G.validate_comparison!(document)
      kind_out = kind
      document_status = document.fetch("status")
    else
      G.validate_evidence!(document)
      kind_out = KIND
      document_status = document.fetch("status")
    end
    puts JSON.pretty_generate(
      "schema_version" => 1,
      "kind" => kind_out,
      "status" => "valid",
      "document_status" => document_status
    )
    0
  rescue ArgumentError, SystemCallError => error
    puts JSON.generate("schema_version" => 1, "kind" => KIND, "status" => "invalid", "error" => error.message)
    warn "gap_200_sideeffect_equiv: #{error.message}"
    1
  end
end

exit(Gap200SideeffectEquivCLI.run(ARGV)) if $PROGRAM_NAME == __FILE__
