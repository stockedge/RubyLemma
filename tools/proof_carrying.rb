#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/proof_carrying"

module ProofCarryingCLI
  module_function

  def run(argv)
    command = argv.shift
    case command
    when "build" then build(argv)
    when "binding" then binding(argv)
    when "cache-key" then cache_key(argv)
    when "plan" then plan(argv)
    when "compare-runs" then compare_runs(argv)
    when "affected" then affected(argv)
    when "authorize" then authorize(argv)
    when "screen" then screen(argv)
    when "agent-contract" then agent_contract(argv)
    else
      warn "Usage: proof_carrying.rb {build|binding|cache-key|plan|compare-runs|affected|authorize|screen|agent-contract} [options]"
      2
    end
  rescue OptionParser::ParseError, ArgumentError, KeyError, JSON::ParserError => error
    warn "proof_carrying: #{error.message}"
    2
  end

  def parse(argv, banner)
    values = { root: Dir.pwd }
    OptionParser.new do |parser|
      parser.banner = banner
      parser.on("--root PATH") { |value| values[:root] = File.expand_path(value) }
      parser.on("--input PATH") { |value| values[:input] = File.expand_path(value) }
      parser.on("--output PATH") { |value| values[:output] = File.expand_path(value) }
      parser.on("--changes PATH") { |value| values[:changes] = File.expand_path(value) }
      parser.on("--approvals PATH") { |value| values[:approvals] = File.expand_path(value) }
      parser.on("--property ID") { |value| values[:property] = value }
      parser.on("--live") { values[:live] = true }
      parser.on("--reviewer NAME", Array) { |value| values[:trusted_reviewers] = value }
      parser.on("--baseline REF") { |value| values[:baseline] = value }
      parser.on("--target REF") { |value| values[:target] = value }
      parser.on("--reviewer-keys PATH") { |value| values[:reviewer_keys] = File.expand_path(value) }
      parser.on("--trusted-runner NAME", Array) { |value| values[:trusted_runners] = value }
    end.parse!(argv)
    values
  end

  def load(path, label, strict_cache_json: false)
    raise OptionParser::MissingArgument, "--#{label} is required" unless path

    content = File.read(path, encoding: "utf-8")
    if strict_cache_json
      RailsFormal::ProofCarrying::Incremental.parse_cache_json(content)
    else
      JSON.parse(content)
    end
  end

  def write(value, path)
    if path
      File.write(path, JSON.pretty_generate(value) + "\n")
    else
      puts JSON.pretty_generate(value)
    end
  end

  def build(argv)
    options = parse(argv, "Usage: proof_carrying.rb build --input SPEC.json [--live] [--output REPORT.json]")
    report = RailsFormal::ProofCarrying.build(load(options[:input], :input), root: options.fetch(:root), live: options[:live] == true)
    write(report, options[:output])
    report.fetch("status") == "proved" ? 0 : 3
  end

  def binding(argv)
    options = parse(argv, "Usage: proof_carrying.rb binding --input SPEC.json [--property ID] [--output BINDING.json]")
    document = load(options[:input], :input)
    properties = document.fetch("properties")
    selected = options[:property] ? properties.select { |property| property.fetch("id") == options[:property] } : properties
    raise ArgumentError, "no property matched #{options[:property]}" if selected.empty?

    result = selected.to_h do |property|
      [property.fetch("id"), RailsFormal::ProofCarrying.compute_binding(property, root: options.fetch(:root))]
    end
    write({ "schema_version" => 1, "kind" => "rails_formal_property_binding", "properties" => result }, options[:output])
    0
  end

  def cache_key(argv)
    options = parse(argv, "Usage: proof_carrying.rb cache-key --input COMPONENTS.json [--output KEY.json]")
    document = load(options[:input], :input)
    key = RailsFormal::ProofCarrying::Incremental.cache_key(
      semantic_version: document.fetch("semantic_version"),
      toolchain: document.fetch("toolchain"),
      inputs: document.fetch("inputs"),
      contracts: document.fetch("contracts"),
      generator_version: document["generator_version"],
      checker_version: document["checker_version"],
      scope: document["scope"],
      settings: document["settings"]
    )
    write({ "schema_version" => RailsFormal::ProofCarrying::CACHE_SCHEMA_VERSION,
            "kind" => "rails_formal_cache_key", "key" => key,
            "components" => document.keys.sort }, options[:output])
    0
  end

  def plan(argv)
    options = parse(argv, "Usage: proof_carrying.rb plan --input PLAN.json [--output REPORT.json]")
    document = load(options[:input], :input, strict_cache_json: true)
    report = RailsFormal::ProofCarrying::Incremental.plan(
      changed_paths: document.fetch("changed_paths"),
      mapping: document.fetch("mapping"),
      semantics: document.fetch("semantics"),
      toolchain: document.fetch("toolchain"),
      contracts: document.fetch("contracts"),
      cache: document.fetch("cache", {}),
      outputs: document.fetch("outputs", {}),
      generator_version: document["generator_version"],
      checker_version: document["checker_version"],
      scope: document["scope"],
      settings: document["settings"],
      targets: document.fetch("targets", {}),
      trusted_runners: Array(document["trusted_runners"])
    )
    write(report, options[:output])
    report.fetch("status") == "fallback_full" ? 3 : 0
  end

  def compare_runs(argv)
    options = parse(argv, "Usage: proof_carrying.rb compare-runs --input RUNS.json [--output REPORT.json]")
    document = load(options[:input], :input)
    report = RailsFormal::ProofCarrying::Incremental.compare_runs(
      full: document.fetch("full"), incremental: document.fetch("incremental")
    )
    write(report, options[:output])
    0
  end

  def affected(argv)
    options = parse(argv, "Usage: proof_carrying.rb affected --input CHANGE.json --output REPORT.json")
    document = load(options[:input], :input)
    report = RailsFormal::ProofCarrying::Incremental.affected_properties(
      changed_paths: document.fetch("changed_paths"), mapping: document.fetch("mapping")
    )
    write(report, options[:output])
    report.fetch("full_verification_required") ? 3 : 0
  end

  def authorize(argv)
    options = parse(argv, "Usage: proof_carrying.rb authorize --changes CHANGE.json [--approvals APPROVALS.json] " \
                          "[--baseline REF] [--target REF] [--reviewer NAME] [--reviewer-keys KEYS.json] " \
                          "[--trusted-runner NAME] [--output REPORT.json]")
    change = load(options[:changes], :changes)
    approvals = options[:approvals] ? load(options[:approvals], :approvals) : []
    reviewer_keys = options[:reviewer_keys] ? load(options[:reviewer_keys], :reviewer_keys) : {}
    report = RailsFormal::ProofCarrying.authorize_change(
      change, approvals: approvals, root: options.fetch(:root),
      trusted_reviewers: Array(options[:trusted_reviewers]),
      baseline: options[:baseline], target: options[:target],
      reviewer_keys: reviewer_keys, trusted_runners: Array(options[:trusted_runners])
    )
    write(report, options[:output])
    0
  rescue RailsFormal::ProofCarrying::UnsafeChange => error
    write(RailsFormal::ProofCarrying.agent_error("blocked", error.message), options[:output])
    1
  end

  def screen(argv)
    options = parse(argv, "Usage: proof_carrying.rb screen --input PAYLOAD.json [--output REPORT.json]")
    payload = load(options[:input], :input)
    report = RailsFormal::ProofCarrying.screen_agent_payload(payload)
    write(report, options[:output])
    report.fetch("status") == "allowed" ? 0 : 1
  end

  def agent_contract(argv)
    options = parse(argv, "Usage: proof_carrying.rb agent-contract [--output CONTRACT.json]")
    write(RailsFormal::ProofCarrying.agent_contract, options[:output])
    0
  end
end

exit ProofCarryingCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
