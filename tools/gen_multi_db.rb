# frozen_string_literal: true
require "json"
require_relative "../lib/rails_formal/gen_multi_db"

abort "usage: ruby tools/gen_multi_db.rb MODEL.json NEW_OUTPUT_DIR" unless ARGV.size == 2
begin
  raw = File.binread(ARGV.first)
  spec = JSON.parse(raw)
  model = RailsFormal::GenMultiDb.new(spec)
  dir = ARGV.last
  Dir.mkdir(dir) unless File.directory?(dir)
  report = model.run(dir)
  File.binwrite(File.join(dir, "report.json"), JSON.pretty_generate(report))
  puts JSON.generate(report)
  ok = report.dig("certificate", "status") == "proved" &&
       !%w[violated unknown blocked].include?(report["status"])
  exit(ok ? 0 : 1)
rescue ArgumentError, JSON::ParserError => e
  warn JSON.generate(status: "unknown", reason: e.message)
  exit 2
rescue LoadError, SystemCallError => e
  warn JSON.generate(status: "unknown", reason: e.message)
  exit 1
end
