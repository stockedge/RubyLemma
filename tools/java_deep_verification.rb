#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require_relative "../lib/rails_formal/java_deep_verification"

if ARGV.size != 2
  warn "usage: ruby tools/java_deep_verification.rb <scenario_json> <output_dir>"
  exit 2
end

scenario_path, output_dir = ARGV

begin
  spec = JSON.parse(File.binread(scenario_path))
rescue StandardError
  warn JSON.generate(
    RailsFormal::JavaDeepVerification::HONEST_BOUNDARIES.merge(
      "status" => "invalid",
      "reason" => "invalid_scenario_json"
    )
  )
  exit 2
end

begin
  report = RailsFormal::JavaDeepVerification.run(spec, output_dir)
rescue ArgumentError => e
  warn JSON.generate(
    RailsFormal::JavaDeepVerification::HONEST_BOUNDARIES.merge(
      "status" => "invalid",
      "reason" => RailsFormal::JavaDeepVerification.redact(e.message)
    )
  )
  exit 2
rescue StandardError => e
  warn JSON.generate(
    RailsFormal::JavaDeepVerification::HONEST_BOUNDARIES.merge(
      "status" => "unknown",
      "reason" => "tool_error_#{e.class.name}"
    )
  )
  exit 1
end

puts JSON.generate(report)
certificate_proved = report.dig("certificate", "status") == "proved"
exit(report["status"] == "checked" && certificate_proved ? 0 : 1)
