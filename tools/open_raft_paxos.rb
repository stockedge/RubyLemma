# frozen_string_literal: true
require "json"
require "fileutils"
require_relative "../lib/rails_formal/open_raft_paxos"

if ARGV.size != 2
  warn "usage: ruby tools/open_raft_paxos.rb SCENARIO_JSON OUTPUT_DIR"
  exit 2
end

model_path, output_dir = ARGV
begin
  spec = JSON.parse(File.binread(model_path))
  model = RailsFormal::OpenRaftPaxos.new(spec)
rescue JSON::ParserError, ArgumentError, SystemCallError => e
  warn JSON.generate(status: "invalid", reason: e.message)
  exit 2
end

begin
  FileUtils.mkdir_p(output_dir)
  report = model.run(output_dir)
  File.binwrite(File.join(output_dir, "report.json"), JSON.pretty_generate(report))
  puts JSON.generate(report)
  ok = report["status"] == "checked" &&
       report.dig("certificate", "status") == "proved"
  exit(ok ? 0 : 1)
rescue StandardError => e
  warn JSON.generate(status: "unknown", reason: e.message)
  exit 1
end
