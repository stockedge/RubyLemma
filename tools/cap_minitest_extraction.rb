#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require_relative "../lib/rails_formal/cap_minitest_extraction"

if ARGV.length != 2
  warn "Usage: ruby tools/cap_minitest_extraction.rb <test_file> <output_dir>"
  exit 2
end

test_file, output_dir = ARGV
unless File.file?(test_file)
  warn "test file not found: #{test_file}"
  exit 2
end

begin
  report = RailsFormal::CapMinitestExtraction.analyze(test_file, output_dir)
rescue ArgumentError, Errno::ENOENT, Errno::EACCES => e
  warn "cap_minitest_extraction: #{e.message}"
  exit 2
end

puts JSON.generate(
  "work_id" => report["work_id"],
  "status" => report["status"],
  "reason" => report["reason"],
  "assertions" => report.dig("binding", "spec_count"),
  "certificate" => report.dig("certificate"),
  "report" => File.join(output_dir, RailsFormal::CapMinitestExtraction::REPORT_FILENAME),
  "unknowns" => report["unknowns"]
)
exit(report["status"] == "proved" ? 0 : 1)
