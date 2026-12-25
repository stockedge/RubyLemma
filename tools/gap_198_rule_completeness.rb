#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "optparse"
require_relative "../lib/rails_formal/governance"
require_relative "../lib/rails_formal/read_only_inventory"
require_relative "../lib/rails_formal/gap_198_rule_completeness"

module Gap198CLI
  M = RailsFormal::Gap198RuleCompleteness

  BANNER = <<~USAGE
    Usage:
      ruby tools/gap_198_rule_completeness.rb evaluate --root CHECKOUT --ground-truth FILE [options]
      ruby tools/gap_198_rule_completeness.rb scan --root CHECKOUT [options]
      ruby tools/gap_198_rule_completeness.rb impact --extraction FILE --changed-path PATH [--changed-path PATH ...] [options]
      ruby tools/gap_198_rule_completeness.rb validate --input FILE [options]

    Issue #198 GAP.198.1-GAP.198.3 static read-only rule-completeness CLI.
    Measures precision/recall/false negatives/false positives against an independent ground truth,
    reports callbacks/concerns/scopes/service objects/policy delegation/dynamic dispatch leak
    patterns and unparsed regions, and tracks model/policy/service/migration/callback dependency impact.

    Options:
      --root PATH            External Rails checkout to scan (read-only)
      --ground-truth PATH    Independent ground-truth JSON file
      --output PATH          Write full JSON result outside the scanned checkout
      --timeout SECONDS      Static scan timeout (default: 60)
      --repository NAME      Neutral repository label
      --format json|text     stdout format (default: json)
      --extraction PATH      Extraction JSON for impact analysis
      --changed-path PATH    Changed repository-relative path (repeatable)
      --baseline PATH        Optional baseline extraction JSON for change detection
      --input PATH           Artifact JSON for validate
      -h, --help             Show this help

    Safety: never loads or executes target Ruby, never uses an external LLM or
    production/network connection. Exit codes: 0 success, 2 invalid input/options,
    3 policy rejection, 124 timeout.
  USAGE

  module_function

  def forbidden_option(parser, flag, message)
    parser.on(flag) do
      raise RailsFormal::ReadOnlyInventory::PolicyViolation.new(
        message, code: "forbidden_option", rule: flag.split(/[ =]/).first
      )
    end
  end

  def build_parser(options)
    OptionParser.new do |parser|
      parser.banner = BANNER
      parser.on("--root PATH") { |value| options[:root] = value }
      parser.on("--ground-truth PATH") { |value| options[:ground_truth] = value }
      parser.on("--output PATH") { |value| options[:output] = value }
      parser.on("--timeout SECONDS", Integer) { |value| options[:timeout] = value }
      parser.on("--repository NAME") { |value| options[:repository] = value }
      parser.on("--format NAME") { |value| options[:format] = value }
      parser.on("--extraction PATH") { |value| options[:extraction] = value }
      parser.on("--changed-path PATH") { |value| options[:changed_paths] << value }
      parser.on("--baseline PATH") { |value| options[:baseline] = value }
      parser.on("--input PATH") { |value| options[:input] = value }

      forbidden_option(parser, "--llm", "external LLM transmission is forbidden in GAP.198")
      forbidden_option(parser, "--provider NAME", "external LLM transmission is forbidden in GAP.198")
      forbidden_option(parser, "--send-to-llm", "external LLM transmission is forbidden in GAP.198")
      forbidden_option(parser, "--execute", "target Ruby execution is forbidden in static read-only mode")
      forbidden_option(parser, "--run-tests", "target Ruby execution is forbidden in static read-only mode")
      forbidden_option(parser, "--connect", "production/network connection is forbidden in static read-only mode")
      forbidden_option(parser, "--production", "production connection is forbidden in static read-only mode")
    end
  end

  def inside_root?(path, root)
    candidate = File.expand_path(path).tr("\\", "/").sub(%r{/\z}, "")
    base = File.expand_path(root).tr("\\", "/").sub(%r{/\z}, "")
    if Gem.win_platform?
      candidate = candidate.downcase
      base = base.downcase
    end
    candidate == base || candidate.start_with?("#{base}/")
  end

  def prepare_output(options, root = nil)
    return nil unless options[:output]

    output = File.expand_path(options.fetch(:output))
    if root && inside_root?(output, root)
      raise RailsFormal::ReadOnlyInventory::PolicyViolation.new(
        "output path must be outside the scanned checkout so the target remains read-only",
        code: "output_inside_target", path: File.basename(output), rule: "static_read_only"
      )
    end
    output
  end

  def emit_result(result, options, output_path)
    if output_path
      RailsFormal::Governance.write_json(output_path, result)
      summary = {
        "schema_version" => 1,
        "kind" => result.fetch("kind"),
        "issue_id" => result.fetch("issue_id"),
        "status" => result.fetch("status"),
        "gaps" => Array(result["gaps"]),
        "metrics" => result["metrics"],
        "output" => output_path,
        "output_sha256" => Digest::SHA256.file(output_path).hexdigest
      }
      if options.fetch(:format) == "text"
        puts text_summary(result, summary)
      else
        puts JSON.pretty_generate(summary)
      end
    elsif options.fetch(:format) == "text"
      puts text_summary(result, nil)
    else
      puts JSON.pretty_generate(result)
    end
  end

  def text_summary(result, summary)
    lines = [
      "kind: #{result['kind']}",
      "issue_id: #{result['issue_id']}",
      "status: #{result['status']}"
    ]
    if result["metrics"]
      metrics = result["metrics"]
      lines << "precision: #{metrics.dig('precision', 'value')} " \
               "(#{metrics.dig('precision', 'numerator')}/#{metrics.dig('precision', 'denominator')})"
      lines << "recall: #{metrics.dig('recall', 'value')} " \
               "(#{metrics.dig('recall', 'numerator')}/#{metrics.dig('recall', 'denominator')})"
      lines << "false_negatives: #{metrics['false_negatives']} false_positives: #{metrics['false_positives']}"
    end
    if result["leak_patterns"].is_a?(Hash)
      result["leak_patterns"].each do |pattern, row|
        next unless row.is_a?(Hash) && row["denominator"].is_a?(Hash)

        lines << "leak_pattern #{pattern}: total=#{row.dig('denominator', 'total')} " \
                 "analyzed=#{row.dig('denominator', 'analyzed')}"
      end
    end
    if result.dig("coverage", "areas").is_a?(Hash)
      result.dig("coverage", "areas").each do |area, row|
        lines << "coverage #{area}: #{row['display']}"
      end
    end
    if result["guarantee"].is_a?(Hash)
      lines << "guarantee: before=#{result.dig('guarantee', 'before')} after=#{result.dig('guarantee', 'after')} " \
               "downgraded=#{result.dig('guarantee', 'downgraded')} reasons=#{Array(result.dig('guarantee', 'reasons')).join(',')}"
      lines << "affected_rules: #{Array(result['affected_rule_ids']).join(',')}"
    end
    Array(result["gaps"]).each { |gap| lines << "gap: #{gap}" } if result["gaps"].is_a?(Array)
    if summary
      lines << "output: #{summary['output']}"
      lines << "output_sha256: #{summary['output_sha256']}"
    end
    lines.join("\n")
  end

  def run(argv)
    argv = argv.dup
    return print_help if argv.include?("-h") || argv.include?("--help")

    options = { format: "json", timeout: 60, changed_paths: [] }
    parser = build_parser(options)
    begin
      parser.parse!(argv)
    rescue OptionParser::ParseError => error
      warn "gap_198: #{error.message}"
      return 2
    end
    unless %w[json text].include?(options[:format])
      warn "gap_198: unknown format #{options[:format].inspect}"
      return 2
    end
    unless options[:timeout].is_a?(Integer) && options[:timeout].positive?
      warn "gap_198: timeout must be a positive integer"
      return 2
    end
    mode = argv.shift
    unless mode && argv.empty?
      warn "gap_198: subcommand (scan|evaluate|impact|validate) is required and unexpected arguments are rejected"
      return 2
    end

    case mode
    when "scan"
      run_scan(options)
    when "evaluate"
      run_evaluate(options)
    when "impact"
      run_impact(options)
    when "validate"
      run_validate(options)
    else
      warn "gap_198: unknown subcommand #{mode.inspect}"
      2
    end
  rescue RailsFormal::ReadOnlyInventory::PolicyViolation => error
    warn JSON.pretty_generate(
      "schema_version" => 1,
      "kind" => RailsFormal::Gap198RuleCompleteness::REPORT_KIND,
      "issue_id" => 198,
      "status" => "rejected",
      "violations" => [error.to_h]
    )
    3
  rescue RailsFormal::Gap198RuleCompleteness::InvalidInput,
         RailsFormal::ReadOnlyInventory::InvalidInput,
         RailsFormal::BusinessRuleInventory::InvalidInput => error
    warn "gap_198: #{error.message}"
    2
  rescue Timeout::Error
    warn "gap_198: static analysis timed out; no partial result accepted"
    124
  rescue SystemCallError, IOError => error
    warn "gap_198: #{error.class}: #{error.message}"
    2
  end

  def run_scan(options)
    root = File.expand_path(options.fetch(:root, "").to_s)
    raise RailsFormal::Gap198RuleCompleteness::InvalidInput, "--root CHECKOUT is required" unless options[:root]
    raise RailsFormal::Gap198RuleCompleteness::InvalidInput, "checkout does not exist" unless File.directory?(root)

    output_path = prepare_output(options, root)
    result = RailsFormal::Gap198RuleCompleteness.extract(
      root: root, repository: options[:repository], timeout: options.fetch(:timeout)
    )
    emit_result(result, options, output_path)
    0
  end

  def run_evaluate(options)
    raise RailsFormal::Gap198RuleCompleteness::InvalidInput, "--root CHECKOUT is required" unless options[:root]
    raise RailsFormal::Gap198RuleCompleteness::InvalidInput, "--ground-truth FILE is required" unless options[:ground_truth]

    root = File.expand_path(options.fetch(:root))
    raise RailsFormal::Gap198RuleCompleteness::InvalidInput, "checkout does not exist" unless File.directory?(root)

    output_path = prepare_output(options, root)
    result = RailsFormal::Gap198RuleCompleteness.run(
      root: root, ground_truth: options.fetch(:ground_truth),
      repository: options[:repository], timeout: options.fetch(:timeout)
    )
    emit_result(result, options, output_path)
    0
  end

  def run_impact(options)
    raise RailsFormal::Gap198RuleCompleteness::InvalidInput, "--extraction FILE is required" unless options[:extraction]
    if options[:changed_paths].empty?
      raise RailsFormal::Gap198RuleCompleteness::InvalidInput, "at least one --changed-path is required"
    end

    extraction = RailsFormal::Gap198RuleCompleteness.read_json_file(options[:extraction], "extraction")
    baseline = if options[:baseline]
                 RailsFormal::Gap198RuleCompleteness.read_json_file(options[:baseline], "baseline extraction")
               end
    output_path = prepare_output(options)
    result = RailsFormal::Gap198RuleCompleteness.impact_analysis(
      extraction, changed_paths: options.fetch(:changed_paths), baseline_extraction: baseline
    )
    emit_result(result, options, output_path)
    0
  end

  def run_validate(options)
    raise RailsFormal::Gap198RuleCompleteness::InvalidInput, "--input FILE is required" unless options[:input]

    document = RailsFormal::Gap198RuleCompleteness.read_json_file(options[:input], "artifact")
    result = RailsFormal::Gap198RuleCompleteness.validate_report!(document)
    puts JSON.pretty_generate(result)
    0
  end

  def print_help
    puts BANNER
    0
  end
end

exit Gap198CLI.run(ARGV) if $PROGRAM_NAME == __FILE__
