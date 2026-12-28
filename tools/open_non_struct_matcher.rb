#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "fileutils"
require_relative "../lib/rails_formal/open_non_struct_matcher"

if ARGV.length != 2
  warn "usage: ruby tools/open_non_struct_matcher.rb <scenario_json> <output_dir>"
  exit 2
end

scenario_path, output_dir = ARGV
unless File.file?(scenario_path)
  warn "scenario file not found: #{scenario_path}"
  exit 2
end

begin
  scenario = JSON.parse(File.read(scenario_path, encoding: "UTF-8"))
  unless scenario.is_a?(Hash) || scenario.is_a?(String)
    warn "scenario JSON must be an object or scenario name string"
    exit 2
  end
rescue JSON::ParserError, SystemCallError => e
  warn "invalid scenario JSON: #{e.message}"
  exit 2
end

begin
  FileUtils.mkdir_p(output_dir)
  report = RailsFormal::OpenNonStructMatcher.evaluate(scenario, output_dir)
  File.write(
    File.join(output_dir, "report.json"),
    JSON.pretty_generate(report) + "\n",
    encoding: "UTF-8"
  )
  puts JSON.generate(
    "scenario" => report["scenario"],
    "status" => report["status"],
    "reason" => report["reason"],
    "certificate" => report.dig("certificate", "status")
  )
rescue StandardError => e
  warn "error: #{e.class}: #{e.message}"
  exit 1
end

exit(report["status"] == "checked" && report.dig("certificate", "status") == "proved" ? 0 : 1)
