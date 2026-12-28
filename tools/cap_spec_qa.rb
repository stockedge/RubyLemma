# frozen_string_literal: true

require "json"
require "fileutils"
require_relative "../lib/rails_formal/cap_spec_qa"

if ARGV.size != 3
  warn "usage: ruby tools/cap_spec_qa.rb BUNDLE.json QUERY.json OUTPUT_DIR"
  exit 2
end

bundle_path, query_path, output_dir = ARGV

begin
  bundle = JSON.parse(File.binread(bundle_path))
  query = JSON.parse(File.binread(query_path))
rescue JSON::ParserError, SystemCallError => e
  warn JSON.generate(RailsFormal::CapSpecQA.with_boundaries(
    "status" => "invalid",
    "reason" => e.message
  ))
  exit 2
end

begin
  engine = RailsFormal::CapSpecQA::Engine.new(bundle)
rescue ArgumentError => e
  warn JSON.generate(RailsFormal::CapSpecQA.with_boundaries(
    "status" => "invalid",
    "reason" => e.message
  ))
  exit 2
end

begin
  FileUtils.mkdir_p(output_dir)
  report = engine.run(query, output_dir)
  File.binwrite(File.join(output_dir, "report.json"), JSON.pretty_generate(report))
  puts JSON.generate(report)
  certified = report.dig("certificate", "status") == "proved"
  exit(certified ? 0 : 1)
rescue StandardError => e
  error = RailsFormal::CapSpecQA.with_boundaries(
    "schema_version" => RailsFormal::CapSpecQA::SCHEMA_VERSION,
    "kind" => RailsFormal::CapSpecQA::KIND,
    "status" => "error",
    "answerable" => false,
    "answer" => nil,
    "reason" => e.message
  )
  File.binwrite(File.join(output_dir, "report.json"), JSON.pretty_generate(error)) if File.directory?(output_dir)
  warn JSON.generate(error)
  exit 1
end
