#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/gap_10_bidir_bounds"

module Gap10BidirBoundsCLI
  module_function

  G = RailsFormal::Gap10BidirBounds

  USAGE = <<~TEXT
    Usage:
      ruby tools/gap_10_bidir_bounds.rb matrix
      ruby tools/gap_10_bidir_bounds.rb erasure
      ruby tools/gap_10_bidir_bounds.rb limits
      ruby tools/gap_10_bidir_bounds.rb exceptions
      ruby tools/gap_10_bidir_bounds.rb verify [--seed N] [--output PATH]
      ruby tools/gap_10_bidir_bounds.rb --help

    Issue #10 / GAP.10: bidirectional compiler whole-path assurance bounds.

    matrix      Emit the Ruby->Lean, Lean->Ruby and round-trip guarantee-scope
                matrix (proven / tested_only / unsupported / out_of_scope).
    erasure     Emit registered Prop/Fin/Subtype/Nat erasure boundary contracts.
    limits      Run fail-closed step/depth/memory/size/timeout negative probes.
    exceptions  Run zero-division/overflow/type-error/unsupported/input probes.
    verify      Run neutral round-trip PBT, mutation detection, proof-binding
                rejection checks and emit a tested_only honesty report.

    Exit codes:
      0  tested_only / all probes classified as expected
      1  verification failure
      2  invalid CLI input
  TEXT

  def run(argv)
    args = Array(argv).dup
    if args.include?("-h") || args.include?("--help")
      puts USAGE
      return 0
    end
    if args.empty?
      warn USAGE
      return 2
    end
    command = args.shift
    case command
    when "matrix" then run_matrix(args)
    when "erasure" then run_erasure(args)
    when "limits" then run_limits(args)
    when "exceptions" then run_exceptions(args)
    when "verify" then run_verify(args)
    else
      warn "gap_10_bidir_bounds: unknown command #{command.inspect}"
      warn USAGE
      2
    end
  rescue OptionParser::ParseError, G::InvalidInput, JSON::ParserError, ArgumentError => error
    warn "gap_10_bidir_bounds: #{error.message}"
    2
  end

  def no_arg_guard(args, command_name)
    return true if args.empty?

    warn "gap_10_bidir_bounds: #{command_name} takes no arguments"
    false
  end

  def run_matrix(args)
    return 2 unless no_arg_guard(args, "matrix")

    puts JSON.pretty_generate(G.guarantee_matrix)
    0
  end

  def run_erasure(args)
    return 2 unless no_arg_guard(args, "erasure")

    puts JSON.pretty_generate(
      {
        "constraints" => G.erasure_contracts,
        "boundaries" => G.deep_copy(G::BOUNDARIES),
        "default_limits" => G.deep_copy(G::DEFAULT_LIMITS)
      }
    )
    0
  end

  def run_limits(args)
    return 2 unless no_arg_guard(args, "limits")

    probes = G.resource_probes
    all_expected = probes.all? do |probe|
      probe.dig("result", "status") == "resource_exceeded" &&
        probe.dig("result", "error_kind") == probe["expected_kind"] &&
        probe.dig("result", "value").nil?
    end
    puts JSON.pretty_generate(
      {
        "status" => all_expected ? "fail_closed_verified" : "failed",
        "proven" => false,
        "probes" => probes
      }
    )
    all_expected ? 0 : 1
  end

  def run_exceptions(args)
    return 2 unless no_arg_guard(args, "exceptions")

    probes = G.exception_probes
    all_expected = probes.all? do |probe|
      probe.dig("result", "status") == probe["expected_status"] &&
        probe.dig("result", "error_kind") == probe["expected_kind"]
    end
    puts JSON.pretty_generate(
      {
        "status" => all_expected ? "classified" : "failed",
        "proven" => false,
        "probes" => probes
      }
    )
    all_expected ? 0 : 1
  end

  def run_verify(args)
    options = { seed: 10, output: nil }
    parser = OptionParser.new do |opts|
      opts.banner = "Usage: ruby tools/gap_10_bidir_bounds.rb verify [--seed N] [--output PATH]"
      opts.on("--seed N", Integer, "Deterministic seed metadata (default: 10)") { |val| options[:seed] = val }
      opts.on("--output PATH", "Write verification report JSON to PATH") { |val| options[:output] = File.expand_path(val) }
    end
    parser.parse!(args)
    unless args.empty?
      warn "gap_10_bidir_bounds: unexpected arguments #{args.inspect}"
      return 2
    end

    report = G.self_verification(seed: options[:seed])
    if options[:output]
      File.write(options[:output], "#{JSON.pretty_generate(report)}\n")
    else
      puts JSON.pretty_generate(report)
    end
    report["status"] == "tested_only" ? 0 : 1
  end
end

exit(Gap10BidirBoundsCLI.run(ARGV)) if $PROGRAM_NAME == __FILE__
