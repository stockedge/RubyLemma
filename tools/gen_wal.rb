# frozen_string_literal: true
require_relative "../lib/rails_formal/gen_wal"

abort "usage: ruby tools/gen_wal.rb MODEL.json NEW_OUTPUT_DIR" unless ARGV.size == 2
begin
  model = RailsFormal::GenWal.new(JSON.parse(File.binread(ARGV.first)))
  Dir.mkdir(ARGV.last)
  report = model.run(ARGV.last)
  File.binwrite(File.join(ARGV.last,"report.json"),JSON.pretty_generate(report))
  puts JSON.generate(report)
  exit(report["status"] == "reproduced" ? 0 : 1)
rescue ArgumentError, JSON::ParserError, SystemCallError => e
  warn JSON.generate(status:"unknown",reason:e.message)
  exit 1
end
