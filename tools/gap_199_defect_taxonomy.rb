#!/usr/bin/env ruby
# frozen_string_literal: true

require "fileutils"
require "json"
require "optparse"
require_relative "../lib/rails_formal/gap_199_defect_taxonomy"

# Issue #199 GAP.199 CLI for the 14-category defect taxonomy,
# counterexample replay-rate accounting, and provenance separation.
module Gap199DefectTaxonomyCLI
  V = RailsFormal::Gap199DefectTaxonomy
  ROOT = File.expand_path("..", __dir__)

  USAGE = <<~TEXT
    Usage:
      ruby tools/gap_199_defect_taxonomy.rb taxonomy [--root PATH] [--output PATH]
      ruby tools/gap_199_defect_taxonomy.rb replay [--root PATH] [--threshold 0.95]
                                                   [--timeout SECONDS] [--output PATH]
      ruby tools/gap_199_defect_taxonomy.rb separate [--root PATH] [--reject-mixed] [--output PATH]
      ruby tools/gap_199_defect_taxonomy.rb verify [--root PATH] [--threshold 0.95]
                                                   [--timeout SECONDS] [--reject-mixed] [--output PATH]
      ruby tools/gap_199_defect_taxonomy.rb --help

    Commands:
      taxonomy   Run all 14 neutral normal/abnormal category pairs, tag the
                 repository defect/neutral catalogs, and report denominator-aware
                 coverage plus real-example status per category.
      replay     Measure the frozen minimal-counterexample replay rate against
                 the >=95% threshold; non-reproduction/timeout stay in the
                 denominator and are never counted as success.
      separate   Classify repository defects into real_defect and
                 artificial_mutant cohorts without mixing counts.
      verify     Run taxonomy, separation, and replay checks together.
  TEXT

  module_function

  def emit(report, output)
    text = "#{JSON.pretty_generate(report)}\n"
    if output
      abs = File.expand_path(output)
      FileUtils.mkdir_p(File.dirname(abs))
      File.write(abs, text, encoding: "utf-8")
    else
      puts text
    end
  end

  def run(argv)
    args = argv.dup
    command = args.shift
    if command.nil?
      warn USAGE
      return 2
    end
    if %w[-h --help help].include?(command)
      puts USAGE
      return 0
    end
    unless %w[taxonomy replay separate verify].include?(command)
      warn "gap_199_defect_taxonomy: unknown command #{command.inspect}"
      warn USAGE
      return 2
    end

    options = {
      root: ROOT,
      threshold: V::REPLAY_THRESHOLD,
      timeout: V::DEFAULT_TIMEOUT,
      reject_mixed: false,
      output: nil,
      help: false
    }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/gap_199_defect_taxonomy.rb " \
                    "#{command} [--root PATH] [--threshold 0.95] [--timeout SECONDS] " \
                    "[--reject-mixed] [--output PATH]"
      opts.on("--root PATH", "Repository root (default: repository root)") do |value|
        options[:root] = File.expand_path(value)
      end
      opts.on("--threshold FLOAT", Float, "Replay threshold in [0,1] (default: 0.95)") do |value|
        options[:threshold] = value
      end
      opts.on("--timeout SECONDS", Float, "Per-counterexample replay timeout (default: 5)") do |value|
        options[:timeout] = value
      end
      opts.on("--reject-mixed", "Reject a collection containing both real_defect and artificial_mutant") do
        options[:reject_mixed] = true
      end
      opts.on("--output PATH", "Write JSON report to this path") { |value| options[:output] = value }
      opts.on("-h", "--help", "Show command help") { options[:help] = true }
    end
    parser.parse!(args)
    if options[:help]
      puts parser
      return 0
    end
    raise OptionParser::InvalidArgument, "unexpected positional arguments: #{args.join(' ')}" unless args.empty?

    if command == "taxonomy"
      report = V.taxonomy_report(root: options.fetch(:root))
      report = report.merge(
        "status" => if report.dig("coverage", "covered_categories") == V::CATEGORIES.length &&
                       report.dig("coverage", "issue_tag_coverage", "missing").empty?
                      "verified"
                    else
                      "incomplete"
                    end
      )
      emit(report, options[:output])
      report["status"] == "verified" ? 0 : 1
    elsif command == "replay"
      report = V.replay_report(
        root: options.fetch(:root),
        threshold: options.fetch(:threshold),
        timeout: options.fetch(:timeout)
      )
      emit(report, options[:output])
      report["status"] == "threshold_met" ? 0 : 1
    elsif command == "separate"
      records = V.load_defect_records(root: options.fetch(:root))
      report = V.separate_defects(records, reject_mixed: options.fetch(:reject_mixed))
      emit(report, options[:output])
      0
    else
      report = V.verify(
        root: options.fetch(:root),
        threshold: options.fetch(:threshold),
        timeout: options.fetch(:timeout),
        reject_mixed: options.fetch(:reject_mixed)
      )
      emit(report, options[:output])
      report["status"] == "verified" ? 0 : 1
    end
  rescue OptionParser::ParseError => error
    warn "gap_199_defect_taxonomy: #{error.message}"
    warn USAGE
    2
  rescue RailsFormal::Gap199DefectTaxonomy::InvalidTaxonomy => error
    puts JSON.generate(
      "schema_version" => 1,
      "issue_id" => 199,
      "kind" => "rails_formal_gap_199_defect_taxonomy",
      "status" => "invalid",
      "error" => error.message
    )
    warn "gap_199_defect_taxonomy: #{error.message}"
    1
  end
end

exit(Gap199DefectTaxonomyCLI.run(ARGV)) if $PROGRAM_NAME == __FILE__
