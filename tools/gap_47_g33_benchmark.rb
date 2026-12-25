#!/usr/bin/env ruby
# frozen_string_literal: true

require "fileutils"
require "json"
require "optparse"
require "time"
require_relative "../lib/rails_formal/gap_47_g33_adjudication"
require_relative "../lib/rails_formal/gap_47_comparative_arms"

# Issue #47 (G3) offline validator/evaluator:
# - validate-adjudications: strict full G3.3 schema validation (no fabrication)
# - evaluate-arms: not_run + measured arm scaffold/evaluator with pre-registered
#   FP budget validation and fail-closed supremacy refusal
# - preregister-plan: build a stamped, locked FP budget plan for future runs
# - scaffold: emit all required arms explicitly marked not_run
module Gap47G33BenchmarkCLI
  USAGE = <<~USAGE
    Usage:
      gap_47_g33_benchmark.rb validate-adjudications --input PATH [--output PATH]
        Validate externally supplied G3.3 adjudications (strict full evidence schema).
      gap_47_g33_benchmark.rb evaluate-arms --input PATH [--output PATH]
        Evaluate required comparison arms (not_run when absent) with optional preregistered_budget.
      gap_47_g33_benchmark.rb preregister-plan --input PATH --registered-at ISO8601 [--output PATH]
        Build a stamped locked FP budget plan for a fixed target list (future runs only).
      gap_47_g33_benchmark.rb scaffold --input PATH [--output PATH]
        Emit required comparison arms marked not_run for the given target list.
    Exit codes: 0 valid/evaluated, 2 invalid input or schema validation failure.
  USAGE

  module_function

  def read_json(path)
    parsed = JSON.parse(File.binread(File.expand_path(path.to_s)))
    parsed
  rescue Errno::ENOENT, Errno::EACCES, IOError => error
    raise ArgumentError, "cannot read input: #{error.class}: #{error.message}"
  rescue JSON::ParserError => error
    raise ArgumentError, "invalid JSON input: #{error.message}"
  end

  def write_or_print(payload, output_path)
    text = "#{JSON.pretty_generate(payload)}\n"
    if output_path
      expanded = File.expand_path(output_path.to_s)
      FileUtils.mkdir_p(File.dirname(expanded))
      File.write(expanded, text, encoding: "utf-8")
    else
      puts text
    end
  end

  def extract_target_ids(doc)
    if doc.is_a?(Array)
      doc.map do |item|
        if item.is_a?(Hash)
          (item["id"] || item["target_id"]).to_s
        else
          item.to_s
        end
      end
    elsif doc.is_a?(Hash)
      if doc["target_ids"].is_a?(Array)
        doc["target_ids"].map(&:to_s)
      elsif doc["targets"].is_a?(Array)
        extract_target_ids(doc["targets"])
      elsif doc["id"]
        [doc["id"].to_s]
      else
        raise ArgumentError, "input does not contain target_ids or targets"
      end
    else
      raise ArgumentError, "input must be a target array or object"
    end
  end

  def run(argv)
    args = argv.dup
    if args.empty? || %w[-h --help help].include?(args.first)
      puts USAGE
      return args.empty? ? 2 : 0
    end

    mode = args.shift
    unless %w[validate-adjudications evaluate-arms preregister-plan scaffold].include?(mode)
      warn "gap_47_g33_benchmark: unknown mode #{mode.inspect}"
      warn USAGE
      return 2
    end

    options = {}
    parser = OptionParser.new do |opts|
      opts.banner = USAGE
      opts.on("--input PATH", "Input JSON path") { |value| options[:input] = value }
      opts.on("--output PATH", "Output JSON path") { |value| options[:output] = value }
      opts.on("--registered-at ISO8601", "Plan registration timestamp") { |value| options[:registered_at] = value }
      opts.on("-h", "--help", "Show help") { options[:help] = true }
    end

    begin
      parser.parse!(args)
    rescue OptionParser::ParseError => error
      warn "gap_47_g33_benchmark: #{error.message}"
      return 2
    end
    if options[:help]
      puts USAGE
      return 0
    end
    unless args.empty?
      warn "gap_47_g33_benchmark: unexpected arguments: #{args.join(' ')}"
      return 2
    end

    case mode
    when "validate-adjudications"
      raise ArgumentError, "validate-adjudications requires --input PATH" unless options[:input]

      doc = read_json(options[:input])
      result = RailsFormal::Gap47G33Adjudication.validate_document!(doc)
      write_or_print(
        {
          "status" => "valid",
          "kind" => RailsFormal::Gap47G33Adjudication::KIND,
          "schema_version" => result["schema_version"],
          "document_kind" => result["kind"],
          "validated_count" => result["count"],
          "entries" => result["entries"].map do |entry|
            {
              "target_id" => entry["target_id"],
              "verdict" => entry["verdict"],
              "adjudicator" => entry["adjudicator"],
              "adjudication_version" => entry["adjudication_version"],
              "record_sha256" => RailsFormal::Gap47G33Adjudication.record_sha256(entry)
            }
          end
        },
        options[:output]
      )
      0
    when "scaffold"
      raise ArgumentError, "scaffold requires --input PATH" unless options[:input]

      ids = extract_target_ids(read_json(options[:input])).uniq.sort
      scaffold = RailsFormal::Gap47ComparativeArms.arm_scaffold(target_ids: ids)
      report = RailsFormal::Gap47ComparativeArms.evaluate(
        arms: scaffold,
        preregistered_budget: nil,
        target_ids: ids
      )
      write_or_print(report, options[:output])
      0
    when "preregister-plan"
      raise ArgumentError, "preregister-plan requires --input PATH" unless options[:input]
      raise ArgumentError, "preregister-plan requires --registered-at ISO8601" unless options[:registered_at]

      ids = extract_target_ids(read_json(options[:input])).uniq.sort
      plan = RailsFormal::Gap47ComparativeArms.build_preregistered_plan(
        target_ids: ids,
        registered_at: options[:registered_at]
      )
      RailsFormal::Gap47ComparativeArms.validate_plan!(plan, target_ids: ids)
      write_or_print(plan, options[:output])
      0
    when "evaluate-arms"
      raise ArgumentError, "evaluate-arms requires --input PATH" unless options[:input]

      payload = read_json(options[:input])
      raise ArgumentError, "input must be an object" unless payload.is_a?(Hash)

      report = RailsFormal::Gap47ComparativeArms.evaluate(
        arms: payload["arms"],
        preregistered_budget: payload["preregistered_budget"],
        target_ids: payload["target_ids"],
        targets: payload["targets"]
      )
      write_or_print(report, options[:output])
      0
    end
  rescue ArgumentError => error
    warn "gap_47_g33_benchmark: #{error.message}"
    2
  rescue SystemCallError, IOError => error
    warn "gap_47_g33_benchmark: #{error.class}: #{error.message}"
    2
  end
end

exit Gap47G33BenchmarkCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
