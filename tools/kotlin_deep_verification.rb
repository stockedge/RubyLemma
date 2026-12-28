#!/usr/bin/env ruby
# frozen_string_literal: true

require "fileutils"
require "json"
require_relative "../lib/rails_formal/kotlin_deep_verification"

if ARGV.length != 2
  warn "usage: ruby tools/kotlin_deep_verification.rb <scenario_json> <output_dir>"
  exit 2
end

scenario_path, output_dir = ARGV
unless File.file?(scenario_path)
  warn "scenario_json not found"
  exit 2
end

begin
  spec = JSON.parse(File.read(scenario_path, encoding: "UTF-8"))
  raise ArgumentError, "scenario_json must be a JSON object" unless spec.is_a?(Hash)
rescue JSON::ParserError, SystemCallError, ArgumentError => error
  warn JSON.generate(
    status: "unknown",
    reason: RailsFormal::KotlinDeepVerification.redact(error.message)
  )
  exit 2
end

result = begin
  RailsFormal::KotlinDeepVerification.analyze(spec, output_dir)
rescue StandardError => error
  scenario = spec.is_a?(Hash) ? spec["scenario"] : nil
  RailsFormal::KotlinDeepVerification.unknown_document(
    "cli_error: #{error.class}: #{error.message}",
    scenario: scenario
  )
end

FileUtils.mkdir_p(output_dir)
json = JSON.pretty_generate(result)
File.binwrite(File.join(output_dir, "kotlin_deep_verification_result.json"), json)
File.binwrite(File.join(output_dir, "report.json"), json)
puts json

ok = result["status"] == "checked" &&
     result["checked"] == true &&
     result.dig("certificate", "status") == "proved"
exit(ok ? 0 : 1)
