#!/usr/bin/env ruby
# frozen_string_literal: true

require "fileutils"
require "json"
require_relative "../lib/rails_formal/cap_ambiguity_detect"

if ARGV.length != 2
  warn "usage: ruby tools/cap_ambiguity_detect.rb <spec_json> <output_dir>"
  exit 2
end

spec_path, output_dir = ARGV
unless File.file?(spec_path)
  warn "spec_json not found: #{spec_path}"
  exit 2
end

begin
  spec = JSON.parse(File.read(spec_path, encoding: "UTF-8"))
rescue JSON::ParserError, SystemCallError => error
  warn "invalid spec_json: #{error.message}"
  exit 2
end

result = begin
  RailsFormal::CapAmbiguityDetect.analyze(spec, output_dir)
rescue StandardError => error
  RailsFormal::CapAmbiguityDetect.unknown_document(
    "cli_error: #{error.class}: #{error.message}", output_dir
  )
end

FileUtils.mkdir_p(output_dir)
json = JSON.pretty_generate(result)
File.write(File.join(output_dir, "cap_ambiguity_result.json"), json)
File.write(File.join(output_dir, "result.json"), json)
puts json

exit(%w[equivalent ambiguous].include?(result["status"]) ? 0 : 1)
