#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "fileutils"
require_relative "../lib/rails_formal/gen_matcher_capture"

if ARGV.length != 2
  warn "usage: ruby tools/gen_matcher_capture.rb FILE NEW_OUTPUT_DIR"
  exit 2
end

input_file, output_dir = ARGV
unless File.file?(input_file)
  warn "input file not found: #{input_file}"
  exit 2
end

begin
  FileUtils.mkdir_p(output_dir)
  source = File.read(input_file, encoding: "UTF-8")
  report = RailsFormal::GenMatcherCapture.analyze(source, path: input_file, dir: output_dir)
  File.write(
    File.join(output_dir, "report.json"),
    JSON.pretty_generate(report) + "\n",
    encoding: "UTF-8"
  )
rescue StandardError => e
  warn "error: #{e.message}"
  exit 1
end

matchers = report.fetch("matchers", [])
exit(matchers.any? && matchers.all? { |matcher| matcher["status"] == "proved" } ? 0 : 1)
