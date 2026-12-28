# frozen_string_literal: true

require "json"
require "fileutils"
require_relative "../lib/rails_formal/real_oss_pundit_devise_extraction"

if ARGV.size != 2
  warn "usage: ruby tools/real_oss_pundit_devise_extraction.rb SCENARIO.json NEW_OUTPUT_DIR"
  exit 2
end

scenario_path, output_dir = ARGV
begin
  spec = JSON.parse(File.binread(scenario_path))
  RailsFormal::RealOssPunditDeviseExtraction.parse_spec(spec)
rescue JSON::ParserError, ArgumentError, SystemCallError => e
  warn JSON.generate(status: "invalid", reason: e.message)
  exit 2
end

begin
  FileUtils.mkdir_p(output_dir)
  report = RailsFormal::RealOssPunditDeviseExtraction.run(spec, output_dir)
  File.binwrite(File.join(output_dir, "report.json"), JSON.pretty_generate(report))
  puts JSON.generate(report)
  ok = report["status"] == "checked" && report.dig("certificate", "status") == "proved"
  exit(ok ? 0 : 1)
rescue StandardError => e
  warn JSON.generate(status: "unknown", reason: e.message)
  exit 1
end
