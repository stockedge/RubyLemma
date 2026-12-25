#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "timeout"
require_relative "../lib/rails_formal/gap_212_distribution"

# Issue #212 OPS4.C1-OPS4.C4 distribution CLI.
module Gap212DistributionCLI
  V = RailsFormal::Gap212Distribution
  ROOT = File.expand_path("..", __dir__)

  module_function

  def usage
    <<~USAGE
      Usage:
        gap_212_distribution.rb build --output PATH [--version v1|v2] [--source-root PATH]
        gap_212_distribution.rb verify --package PATH [--version VERSION]
        gap_212_distribution.rb install --package PATH --install-root PATH [--version VERSION]
                                        [--config PATH] [--offline]
        gap_212_distribution.rb verify-install --install-root PATH
        gap_212_distribution.rb upgrade --package PATH --install-root PATH [--version VERSION]
                                        [--config PATH] [--offline]
        gap_212_distribution.rb rollback --install-root PATH --version VERSION
        gap_212_distribution.rb diagnose --install-root PATH --target CHECKOUT [--output PATH]
                                         [--format json|text] [--timeout SECONDS]
                                         [--repository NAME] [--revision SHA] [--offline]
        gap_212_distribution.rb diagnose-dev --target CHECKOUT [--output PATH]
                                             [--format json|text] [--timeout SECONDS]
                                             [--repository NAME] [--revision SHA]
        gap_212_distribution.rb compare --reference PATH --candidate PATH [--output PATH]
        gap_212_distribution.rb verify-docs --target CHECKOUT [--work DIR] [--source-root PATH]
    USAGE
  end

  def parse_config(options)
    return nil unless options[:config] || options[:config_json]

    raw = if options[:config_json]
            JSON.parse(options.fetch(:config_json))
          else
            V.load_json_file(options.fetch(:config), "config")
          end
    V.normalize_config(raw)
  rescue JSON::ParserError => error
    raise OptionParser::InvalidArgument, "--config-json is invalid JSON: #{error.message}"
  end

  def output_path_outside_target!(output, target)
    return unless output

    if V.inside_directory?(File.expand_path(output.to_s), File.expand_path(target.to_s))
      raise V::InvalidInput, "output path must be outside the target checkout so it remains read-only"
    end
  end

  def emit(report, options, text: nil)
    if options[:write_output] && options[:output]
      V.write_json_atomic(options.fetch(:output), report)
    end
    if text
      puts text
    else
      puts JSON.pretty_generate(report)
    end
  end

  def dispatch(mode, options)
    case mode
    when "build"
      raise OptionParser::MissingArgument, "--output PATH is required for build" unless options[:output]

      report = V.build_package(
        output: options.fetch(:output), version: options.fetch(:version, "v1"),
        root: options[:source_root] || ROOT
      )
      [report, 0]
    when "verify"
      raise OptionParser::MissingArgument, "--package PATH is required for verify" unless options[:package]
      raise V::InvalidInput, "missing_file: package not found: #{options[:package]}" unless File.exist?(options[:package])

      report = V.verify_package(options.fetch(:package), expected_version: options[:version])
      [report, report["status"] == "verified" ? 0 : 1]
    when "install"
      raise OptionParser::MissingArgument, "--package PATH is required for install" unless options[:package]
      raise OptionParser::MissingArgument, "--install-root PATH is required for install" unless options[:install_root]
      raise V::InvalidInput, "missing_file: package not found: #{options[:package]}" unless File.exist?(options[:package])

      report = V.install_package(
        options.fetch(:package), install_root: options.fetch(:install_root),
        expected_version: options[:version], config: parse_config(options),
        offline: options[:offline] == true
      )
      [report, report["status"] == "installed" ? 0 : 1]
    when "verify-install"
      raise OptionParser::MissingArgument, "--install-root PATH is required for verify-install" unless options[:install_root]

      report = V.verify_install(install_root: options.fetch(:install_root))
      [report, report["status"] == "verified" ? 0 : 1]
    when "upgrade"
      raise OptionParser::MissingArgument, "--package PATH is required for upgrade" unless options[:package]
      raise OptionParser::MissingArgument, "--install-root PATH is required for upgrade" unless options[:install_root]

      report = V.upgrade_package(
        options.fetch(:package), install_root: options.fetch(:install_root),
        expected_version: options[:version], config: parse_config(options),
        offline: options[:offline] == true
      )
      [report, report["status"] == "upgraded" ? 0 : 1]
    when "rollback"
      raise OptionParser::MissingArgument, "--install-root PATH is required for rollback" unless options[:install_root]
      raise OptionParser::MissingArgument, "--version VERSION is required for rollback" unless options[:version]

      report = V.rollback_package(
        install_root: options.fetch(:install_root), target_version: options.fetch(:version)
      )
      [report, report["status"] == "rolled_back" ? 0 : 1]
    when "diagnose"
      raise OptionParser::MissingArgument, "--install-root PATH is required for diagnose" unless options[:install_root]
      raise OptionParser::MissingArgument, "--target CHECKOUT is required for diagnose" unless options[:target]

      target = File.expand_path(options.fetch(:target))
      output_path_outside_target!(options[:output], target)
      package_dir, version = V.active_package_directory(options.fetch(:install_root))
      V.verify_package!(package_dir, expected_version: version)
      script = File.join(package_dir, "payload", "bin", "rails_formal_diagnose.rb")
      raise V::InvalidInput, "installed package is missing bundled diagnose script" unless File.file?(script)

      repository = options[:repository] || "neutral_rails_app"
      report = V.run_package_diagnosis(
        script: script, target_root: target, timeout: options.fetch(:timeout, 60),
        repository: repository, revision: options[:revision], offline: true
      )
      report["install"] = {
        "install_root" => File.expand_path(options.fetch(:install_root)),
        "active_version" => version,
        "package_directory" => package_dir
      }
      if report["status"] == "passed" && !options[:no_record_evidence]
        recorded = V.record_evidence(
          install_root: options.fetch(:install_root), report: report, offline: true
        )
        report["recorded_evidence"] = recorded.fetch("evidence")
      end
      if options[:output] && options.fetch(:format) != "text"
        emit(report, options.merge(write_output: true))
      else
        if options[:output]
          V.write_json_atomic(options.fetch(:output), report)
        end
        emit(report, options.merge(write_output: false),
             text: options.fetch(:format) == "text" ? V.render_text_diagnosis(report) : nil)
      end
      [nil, report["status"] == "passed" ? 0 : 1]
    when "diagnose-dev"
      raise OptionParser::MissingArgument, "--target CHECKOUT is required for diagnose-dev" unless options[:target]

      target = File.expand_path(options.fetch(:target))
      output_path_outside_target!(options[:output], target)
      report = V.diagnose_project(
        root: target, repository: options[:repository], timeout: options.fetch(:timeout, 60),
        revision: options[:revision], tool_origin: "development"
      )
      if options[:output]
        V.write_json_atomic(options.fetch(:output), report)
      end
      emit(report, options.merge(write_output: false),
           text: options.fetch(:format) == "text" ? V.render_text_diagnosis(report) : nil)
      [nil, report["status"] == "passed" ? 0 : 1]
    when "compare"
      raise OptionParser::MissingArgument, "--reference PATH is required for compare" unless options[:reference]
      raise OptionParser::MissingArgument, "--candidate PATH is required for compare" unless options[:candidate]

      report = V.compare_diagnoses(options.fetch(:reference), options.fetch(:candidate))
      emit(report, options.merge(write_output: true))
      [nil, report["status"] == "matched" ? 0 : 1]
    when "verify-docs"
      raise OptionParser::MissingArgument, "--target CHECKOUT is required for verify-docs" unless options[:target]

      report = V.verify_docs(
        root: options[:source_root] || ROOT,
        target_root: options.fetch(:target),
        work_root: options[:work]
      )
      emit(report, options.merge(write_output: true))
      [nil, report["status"] == "verified" ? 0 : 1]
    else
      raise OptionParser::InvalidArgument, "unknown mode #{mode.inspect}"
    end
  end

  def run(argv)
    args = argv.dup
    if args.include?("-h") || args.include?("--help")
      puts usage
      return 0
    end
    V.install_offline_guard!

    options = { format: "json", timeout: 60, offline: false, version: nil }
    parser = OptionParser.new do |opts|
      opts.banner = usage
      opts.on("--output PATH") { |value| options[:output] = value }
      opts.on("--package PATH") { |value| options[:package] = value }
      opts.on("--install-root PATH") { |value| options[:install_root] = value }
      opts.on("--target CHECKOUT") { |value| options[:target] = value }
      opts.on("--source-root PATH") { |value| options[:source_root] = value }
      opts.on("--version VERSION") { |value| options[:version] = value }
      opts.on("--format NAME") { |value| options[:format] = value }
      opts.on("--timeout SECONDS", Integer) { |value| options[:timeout] = value }
      opts.on("--repository NAME") { |value| options[:repository] = value }
      opts.on("--revision SHA") { |value| options[:revision] = value }
      opts.on("--reference PATH") { |value| options[:reference] = value }
      opts.on("--candidate PATH") { |value| options[:candidate] = value }
      opts.on("--work DIR") { |value| options[:work] = value }
      opts.on("--config PATH") { |value| options[:config] = value }
      opts.on("--config-json JSON") { |value| options[:config_json] = value }
      opts.on("--offline", "Require offline installation/execution") { options[:offline] = true }
      opts.on("--no-record-evidence") { options[:no_record_evidence] = true }
      opts.on("-h", "--help") do
        puts usage
        return 0
      end
    end
    parser.parse!(args)
    mode = args.shift
    raise OptionParser::MissingArgument, "mode is required (build|verify|install|upgrade|rollback|diagnose|diagnose-dev|compare|verify-docs)" unless mode

    unless args.empty?
      raise OptionParser::InvalidArgument, "unexpected arguments: #{args.join(' ')}"
    end
    unless %w[json text].include?(options[:format])
      raise OptionParser::InvalidArgument, "--format must be json or text"
    end

    report, exit_code = dispatch(mode, options)
    if report && mode != "diagnose" && mode != "diagnose-dev"
      emit(report, options.merge(write_output: options[:output] && %w[compare verify-docs].include?(mode)))
    end
    exit_code
  rescue OptionParser::ParseError => error
    warn "gap_212_distribution: #{error.message}"
    2
  rescue V::PackageError => error
    warn JSON.pretty_generate(
      "schema_version" => V::SCHEMA_VERSION,
      "kind" => "rails_formal_gap_212_distribution_error",
      "issue_id" => V::ISSUE_ID,
      "status" => "rejected",
      "reason" => error.reason,
      "detail" => error.detail
    )
    1
  rescue V::InvalidInput, RailsFormal::ReadOnlyInventory::InvalidInput => error
    warn "gap_212_distribution: #{error.message}"
    2
  rescue RailsFormal::ReadOnlyInventory::PolicyViolation => error
    warn JSON.pretty_generate(
      "schema_version" => V::SCHEMA_VERSION,
      "kind" => "rails_formal_gap_212_distributed_diagnosis",
      "issue_id" => V::ISSUE_ID,
      "status" => "rejected",
      "mode" => "static_read_only",
      "violations" => [error.to_h]
    )
    3
  rescue Timeout::Error
    warn "gap_212_distribution: operation timed out"
    124
  end
end

exit Gap212DistributionCLI.run(ARGV) if $PROGRAM_NAME == __FILE__
