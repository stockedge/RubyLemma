#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/frontend_emitter_validation"

V = RailsFormal::FrontendEmitterValidation
command = ARGV.shift
options = {}
OptionParser.new do |parser|
  parser.banner = "Usage: frontend_emitter.rb {acceptance|emit|differential|round-trip|refinement} [options]"
  parser.on("--module NAME") { |value| options[:module] = value }
  parser.on("--ruby-module NAME") { |value| options[:ruby_module] = value }
  parser.on("--out PATH") { |value| options[:out] = value }
  parser.on("--trials N", Integer) { |value| options[:trials] = value }
end.parse!

report =
  begin
    case command
    when "acceptance"
      V.acceptance(options.fetch(:module))
    when "emit"
      acceptance = V.acceptance(options.fetch(:module))
      raise V::ValidationError, "module rejected: #{acceptance['violations'].join('; ')}" unless acceptance.fetch("status") == "accepted"

      emitted = V.transpile(options.fetch(:module), out: options.fetch(:out), ruby_module: options[:ruby_module])
      emitted.merge("structural" => V.structural_validation(options.fetch(:out), exported: acceptance.fetch("exported")))
    when "differential"
      V.emitter_differential
    when "round-trip"
      V.round_trip_arithmetic(trials: options.fetch(:trials, 80))
    when "suite"
      V.round_trip_suite(trials: options.fetch(:trials, 20))
    when "refinement"
      V.refinement_erasure_report
    when "erasure"
      V.erasure_boundary_report
    else
      raise OptionParser::InvalidArgument, "unknown command #{command.inspect}"
    end
  rescue V::ValidationError, KeyError, OptionParser::ParseError => error
    warn "frontend_emitter: #{error.message}"
    exit 2
  end

puts JSON.pretty_generate(report)
success = %w[accepted validated passed].include?(report.fetch("status")) ||
          (report["structural"] && report.dig("structural", "status") == "passed" && report["status"] == "emitted")
exit(success ? 0 : 1)
