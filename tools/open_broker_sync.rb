# frozen_string_literal: true

require "fileutils"
require "json"
require_relative "../lib/rails_formal/open_broker_sync"

unless ARGV.size == 2
  warn "usage: ruby tools/open_broker_sync.rb SCENARIO.json OUTPUT_DIR"
  exit 2
end

begin
  raw = File.binread(ARGV.first)
  spec = JSON.parse(raw)
  runner = RailsFormal::OpenBrokerSync.new(spec)
  dir = ARGV.last
  FileUtils.mkdir_p(dir)
  report = runner.run(dir)
  File.binwrite(File.join(dir, "report.json"), JSON.pretty_generate(report))
  puts JSON.generate(report)
  ok = report["status"] == "checked" &&
       report["checked"] == true &&
       report.dig("certificate", "status") == "proved"
  exit(ok ? 0 : 1)
rescue ArgumentError, JSON::ParserError, Errno::ENOENT => e
  warn JSON.generate(status: "unknown", reason: e.message)
  exit 2
rescue LoadError, SystemCallError => e
  warn JSON.generate(status: "unknown", reason: e.message)
  exit 1
end
