#!/usr/bin/env ruby
# frozen_string_literal: true

# ML50 CI/reproducibility/supply-chain gate CLI.
#
# Plan-only validation:
#   ruby scripts/check_ml50_ci_plan.rb --plan ml50/ci_plan.json --output /tmp/ml50-plan.json
#
# Release evaluation:
#   ruby scripts/check_ml50_ci_plan.rb --plan ml50/ci_plan.json \
#     --run /tmp/cold-run.json --cold /tmp/cold-run.json --warm /tmp/warm-run.json \
#     --sbom ml50/sbom.json --attestation /tmp/ci-attestation.json --output /tmp/ml50-release.json
require "json"
require "optparse"
require_relative "../lib/rails_formal/ml50_ci"

module CheckML50CIPlan
  ROOT = File.expand_path("..", __dir__)
  C = RailsFormal::ML50CI

  module_function

  def read(path)
    C.run_file(path)
  end

  def run(argv)
    options = {
      root: ROOT,
      plan: File.join(ROOT, "ml50/ci_plan.json"),
      secret_texts: [],
      secret_files: []
    }
    OptionParser.new do |parser|
      parser.banner = "Usage: scripts/check_ml50_ci_plan.rb --plan PATH [--run PATH] [--cold PATH] " \
                      "[--warm PATH] [--sbom PATH] [--attestation PATH] [--secret-file PATH] [--output PATH]"
      parser.on("--root PATH") { |value| options[:root] = File.expand_path(value) }
      parser.on("--cache-inputs", "Include committed HEAD cache keys in plan report") { options[:cache_inputs] = true }
      parser.on("--plan PATH") { |value| options[:plan] = File.expand_path(value) }
      parser.on("--run PATH") { |value| options[:run] = File.expand_path(value) }
      parser.on("--attestation PATH", "Detached signature over the complete release records") { |value| options[:attestation] = File.expand_path(value) }
      parser.on("--cold PATH") { |value| options[:cold] = File.expand_path(value) }
      parser.on("--warm PATH") { |value| options[:warm] = File.expand_path(value) }
      parser.on("--sbom PATH") { |value| options[:sbom] = File.expand_path(value) }
      parser.on("--secret-file PATH", "Repeatable file to scan for secrets") do |value|
        options[:secret_files] << File.expand_path(value)
      end
      parser.on("--secret-text TEXT", "Repeatable inline text to scan for secrets") do |value|
        options[:secret_texts] << value
      end
      parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
      parser.on("--markdown PATH") { |value| options[:markdown] = File.expand_path(value) }
    end.parse!(argv)

    if !options[:run] && %i[attestation cold warm sbom].any? { |k| options[k] }
      raise ArgumentError, "release inputs require --run"
    end
    plan = C.plan_file(options.fetch(:plan))
    report = if options[:run]
               run = read(options.fetch(:run))
               cold = options[:cold] ? read(options[:cold]) : nil
               warm = options[:warm] ? read(options[:warm]) : nil
               sbom = options[:sbom] ? read(options[:sbom]) : nil
               C.release_gate(
                 plan: plan, run: run, root: options.fetch(:root),
                 attestation: options[:attestation] && read(options[:attestation]),
                 cold: cold, warm: warm, sbom: sbom,
                 secret_texts: options.fetch(:secret_texts),
                 secret_paths: options.fetch(:secret_files)
               )
             else
               C.check_plan(plan)
             end

    if options[:cache_inputs] && !options[:run] && report["status"] == "valid"
      root = options.fetch(:root)
      head, status = Open3.capture2("git", "rev-parse", "HEAD", chdir: root)
      raise ArgumentError, "cannot resolve HEAD" unless status.success?
      inputs = C.committed_inputs(root, head.strip)
      keys = plan.fetch("matrix").to_h do |row|
        [row.fetch("id"), C.cache_key(plan: plan, row: row, **inputs.transform_keys(&:to_sym))]
      end
      report["cache_inputs"] = inputs.merge("commit" => head.strip, "keys" => keys)
    end
    File.write(options[:output], JSON.pretty_generate(report) + "\n") if options[:output]
    File.write(options[:markdown], C.render_markdown(report) + "\n") if options[:markdown]
    puts JSON.pretty_generate(report) unless options[:output]
    warn "ML50 CI: #{report.fetch('status')} (#{Array(report['blockers']).length} blockers)"
    %w[valid passed].include?(report.fetch("status")) ? 0 : 1
  rescue OptionParser::ParseError, JSON::ParserError, KeyError, ArgumentError => error
    warn "check_ml50_ci_plan: #{error.message}"
    2
  end
end

exit CheckML50CIPlan.run(ARGV) if $PROGRAM_NAME == __FILE__
