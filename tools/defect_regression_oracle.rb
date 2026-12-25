#!/usr/bin/env ruby
# frozen_string_literal: true

# Deterministic real ActiveRecord + SQLite buggy/fixed replay oracle for
# issue #199 W-RF02.3 neutral defect pairs. Runs the catalog counterexample
# and the independent normal control against one selected mode.
ROOT = File.expand_path("..", __dir__)
ENV.delete("BUNDLE_FORCE_RUBY_PLATFORM")
ENV.delete("BUNDLE_FROZEN")
ENV["BUNDLE_GEMFILE"] = File.join(ROOT, "rails_example/Gemfile")

require "bundler/setup"
require "active_record"
require "digest"
require "json"
require "optparse"
require_relative "../test/fixtures/defect_regression/neutral_buggy_fixed_app"

module DefectRegressionOracleCLI
  module_function

  USAGE = <<~TEXT
    Usage:
      ruby tools/defect_regression_oracle.rb --pair-id RF-REG-0001 --mode buggy|fixed
                                             [--root PATH] [--catalog PATH]
                                             [--actions-file PATH]
      ruby tools/defect_regression_oracle.rb --help

    Runs one W-RF02.3 neutral defect pair through real ActiveRecord + SQLite
    in-memory execution and emits the counterexample and independent normal
    control observations as JSON.
  TEXT

  def run(argv)
    args = argv.dup
    options = {
      root: ROOT,
      catalog: "rails_formal/defects/regressions.json",
      pair_id: nil,
      mode: "buggy",
      actions_file: nil,
      help: false
    }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/defect_regression_oracle.rb --pair-id ID --mode buggy|fixed [--root PATH] [--catalog PATH] [--actions-file PATH]"
      opts.on("--root PATH", "Repository root (default: script repository)") { |value| options[:root] = File.expand_path(value) }
      opts.on("--catalog PATH", "Catalog path relative to root or absolute") { |value| options[:catalog] = value }
      opts.on("--pair-id ID", "Pair id such as RF-REG-0001") { |value| options[:pair_id] = value }
      opts.on("--mode MODE", "buggy or fixed") { |value| options[:mode] = value }
      opts.on("--actions-file PATH", "Optional JSON file with an action array override") { |value| options[:actions_file] = value }
      opts.on("-h", "--help", "Show this help") { options[:help] = true }
    end
    parser.parse!(args)
    if options[:help]
      puts USAGE
      return 0
    end
    raise OptionParser::InvalidArgument, "unexpected positional arguments: #{args.join(' ')}" unless args.empty?
    raise OptionParser::InvalidArgument, "--pair-id is required" unless options[:pair_id]
    raise OptionParser::InvalidArgument, "invalid --mode #{options[:mode].inspect}" unless DefectRegressionFixture::MODES.include?(options[:mode])

    root = File.expand_path(options.fetch(:root))
    catalog_path = absolute_from(options.fetch(:catalog), root)
    catalog = JSON.parse(File.read(catalog_path, encoding: "utf-8"))
    pair = catalog.fetch("pairs").find { |entry| entry["id"] == options.fetch(:pair_id) }
    raise ArgumentError, "unknown pair id #{options[:pair_id].inspect}" unless pair

    scenario = pair.fetch("defect_class")
    counterexample_actions = if options[:actions_file]
      absolute = absolute_from(options.fetch(:actions_file), root)
      load_actions(absolute)
    else
      pair.dig("counterexample", "actions")
    end
    control_actions = pair.dig("normal_control", "actions")

    counterexample = DefectRegressionFixture.replay(
      scenario: scenario, actions: counterexample_actions, mode: options.fetch(:mode)
    )
    control = DefectRegressionFixture.replay(
      scenario: scenario, actions: control_actions, mode: options.fetch(:mode)
    )

    result = {
      "schema_version" => 1,
      "kind" => "rails_formal_defect_regression_oracle_result",
      "pair_id" => pair.fetch("id"),
      "scenario" => scenario,
      "mode" => options.fetch(:mode),
      "actions_source" => options[:actions_file] ? "actions_file" : "catalog",
      "actions_sha256" => Digest::SHA256.hexdigest(JSON.generate(counterexample_actions)),
      "runtime" => {
        "provenance" => "rails_active_record_sqlite",
        "ruby_version" => RUBY_VERSION,
        "ruby_platform" => RUBY_PLATFORM,
        "rails_version" => gem_version("rails"),
        "activerecord_version" => ActiveRecord::VERSION::STRING,
        "sqlite3_gem_version" => gem_version("sqlite3"),
        "database" => "sqlite3:memory:",
        "framework" => "rails_active_record"
      },
      "counterexample" => simplify(counterexample),
      "normal_control" => simplify(control)
    }
    puts JSON.generate(result)
    0
  rescue OptionParser::ParseError => error
    warn "defect_regression_oracle: #{error.message}"
    warn USAGE
    2
  rescue ArgumentError, KeyError, JSON::ParserError => error
    warn "defect_regression_oracle: #{error.message}"
    1
  end

  def absolute_from(path, root)
    File.absolute_path?(path) ? File.expand_path(path) : File.expand_path(path, root)
  end

  def load_actions(path)
    document = JSON.parse(File.read(path, encoding: "utf-8"))
    actions = if document.is_a?(Array)
      document
    elsif document.is_a?(Hash) && document["actions"].is_a?(Array)
      document["actions"]
    elsif document.is_a?(Hash) && document.dig("trace", "actions").is_a?(Array)
      document.dig("trace", "actions")
    end
    raise ArgumentError, "actions file has no actions array" unless actions.is_a?(Array) && !actions.empty?

    actions
  end

  def gem_version(name)
    Gem::Specification.find_by_name(name).version.to_s
  rescue Gem::MissingSpecError
    nil
  end

  def simplify(result)
    {
      "status" => result.fetch("status"),
      "violation_signature" => result["violation_signature"],
      "executed_steps" => result.fetch("executed_steps"),
      "actions" => result.fetch("actions"),
      "observations" => result.fetch("observations"),
      "action_results" => result.fetch("action_results"),
      "abnormal" => result["abnormal"]
    }
  end
end

exit(DefectRegressionOracleCLI.run(ARGV)) if $PROGRAM_NAME == __FILE__
