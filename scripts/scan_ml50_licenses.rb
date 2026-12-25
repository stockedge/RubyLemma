#!/usr/bin/env ruby
# frozen_string_literal: true

# License/SBOM scan for the ML50 release gate. The policy comes from the
# checked-in CI plan; an unknown or missing license fails closed.
require "json"
require "optparse"
require_relative "../lib/rails_formal/ml50_ci"

module ScanML50Licenses
  ROOT = File.expand_path("..", __dir__)
  C = RailsFormal::ML50CI

  module_function

  def run(argv)
    options = {
      root: ROOT,
      plan: File.join(ROOT, "ml50/ci_plan.json"),
      sbom: File.join(ROOT, "ml50/locked.spdx.json")
    }
    OptionParser.new do |parser|
      parser.banner = "Usage: scripts/scan_ml50_licenses.rb [--plan PATH] [--sbom PATH] [--output PATH]"
      parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
      parser.on("--plan PATH") { |value| options[:plan] = File.expand_path(value) }
      parser.on("--sbom PATH") { |value| options[:sbom] = File.expand_path(value) }
      parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
    end.parse!(argv)

    plan = C.plan_file(options.fetch(:plan))
    C.validate_plan!(plan).fetch("ok") || raise(ArgumentError, "CI plan is not valid")
    policy = plan.fetch("sbom_policy").merge(
      "allow" => plan.fetch("license_policy").fetch("allow"),
      "deny" => plan.fetch("license_policy").fetch("deny")
    )
    sbom = C.run_file(options.fetch(:sbom))
    report = C.scan_sbom(sbom: sbom, policy: policy)
    if options[:output]
      File.write(options[:output], JSON.pretty_generate(report) + "\n", encoding: "utf-8")
    else
      puts JSON.pretty_generate(report)
    end
    warn "ML50 license scan: #{report.fetch('status')} (#{report.fetch('component_count')} components)"
    report.fetch("status") == "passed" ? 0 : 1
  rescue OptionParser::ParseError, JSON::ParserError, KeyError, ArgumentError => error
    warn "scan_ml50_licenses: #{error.message}"
    2
  end
end

exit ScanML50Licenses.run(ARGV) if $PROGRAM_NAME == __FILE__
