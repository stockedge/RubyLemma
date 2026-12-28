#!/usr/bin/env ruby
# frozen_string_literal: true

require "fileutils"
require "json"
require_relative "../lib/rails_formal/native_ruby_cext"

if ARGV.length != 2
  warn "usage: ruby tools/native_ruby_cext.rb <scenario_json> <output_dir>"
  exit 2
end

scenario_path, output_dir = ARGV
unless File.file?(scenario_path)
  warn "scenario_json not found: #{scenario_path}"
  exit 2
end

begin
  spec = JSON.parse(File.read(scenario_path, encoding: "UTF-8"))
rescue JSON::ParserError, SystemCallError => error
  warn "invalid scenario_json: #{error.message}"
  exit 2
end

result = begin
  RailsFormal::NativeRubyCExt.analyze(spec, output_dir)
rescue StandardError => error
  scenario = spec.is_a?(Hash) ? spec["scenario"] : nil
  RailsFormal::NativeRubyCExt.unknown_document(
    "cli_error: #{error.class}: #{error.message}",
    output_dir, scenario: scenario
  )
end

FileUtils.mkdir_p(output_dir)
json = JSON.pretty_generate(result)
File.write(File.join(output_dir, "native_ruby_cext_result.json"), json)
File.write(File.join(output_dir, "result.json"), json)
puts json

exit(result["status"] == "checked_proved" && result["proved"] == true ? 0 : 1)
