# frozen_string_literal: true

require "json"
require "fileutils"
require_relative "../lib/rails_formal/cap_rule_recovery"

if ARGV.size != 2
  warn "usage: ruby tools/cap_rule_recovery.rb SCENARIO.json OUTPUT_DIR"
  exit 2
end

spec_path, output_dir = ARGV

begin
  spec = JSON.parse(File.binread(spec_path))
  recovery = RailsFormal::CapRuleRecovery::Recovery.new(spec)
rescue JSON::ParserError, ArgumentError, SystemCallError => e
  warn JSON.generate(status: "invalid", reason: e.message)
  exit 2
end

begin
  FileUtils.mkdir_p(output_dir)
  report = recovery.run(output_dir)
  File.binwrite(File.join(output_dir, "report.json"), JSON.pretty_generate(report))
  puts JSON.generate(report)
  exit(report["status"] == "verified_recovery_or_discrepancy_proved" ? 0 : 1)
rescue StandardError => e
  warn JSON.generate(status: "unknown", reason: e.message)
  exit 1
end
