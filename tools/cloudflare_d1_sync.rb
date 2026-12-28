# frozen_string_literal: true

require "fileutils"
require "json"
require_relative "../lib/rails_formal/cloudflare_d1_sync"

unless ARGV.size == 2
  warn "usage: ruby tools/cloudflare_d1_sync.rb SCENARIO.json OUTPUT_DIR"
  exit 2
end

begin
  raw = File.binread(ARGV.first)
  spec = JSON.parse(raw)
  raise ArgumentError, "scenario spec must be a JSON object" unless spec.is_a?(Hash)

  runner = RailsFormal::CloudflareD1Sync::Runner.new(spec)
  dir = ARGV.last
  FileUtils.mkdir_p(dir)
  report = runner.run(dir)
  File.binwrite(File.join(dir, "report.json"), JSON.pretty_generate(report))
  puts JSON.generate(report)
  ok = report["status"] == "checked" &&
       report["checked"] == true &&
       report.dig("certificate", "status") == "proved"
  exit(ok ? 0 : 1)
rescue ArgumentError, JSON::ParserError, Errno::ENOENT => error
  warn JSON.generate(
    status: "unknown",
    reason: RailsFormal::CloudflareD1Sync.redact(error.message)
  )
  exit 2
rescue LoadError, SystemCallError => error
  warn JSON.generate(
    status: "unknown",
    reason: RailsFormal::CloudflareD1Sync.redact(error.message)
  )
  exit 1
end
