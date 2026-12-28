# frozen_string_literal: true

require "json"
require "fileutils"
require_relative "../lib/rails_formal/gen_pool_fence"

if ARGV.size != 2
  warn "usage: ruby tools/gen_pool_fence.rb MODEL.json NEW_OUTPUT_DIR"
  exit 2
end

model_path, output_dir = ARGV
begin
  model = JSON.parse(File.binread(model_path))
rescue JSON::ParserError, SystemCallError => e
  warn JSON.generate(status: "invalid", reason: e.message)
  exit 2
end

begin
  runner = RailsFormal::GenPoolFence.new(model)
rescue ArgumentError => e
  warn JSON.generate(status: "invalid", reason: e.message)
  exit 2
end

begin
  FileUtils.mkdir_p(output_dir)
  report = runner.run(output_dir)
  File.binwrite(File.join(output_dir, "report.json"), JSON.pretty_generate(report))
  puts JSON.generate(report)
  runtime_status = report.dig("runtime", "status")
  ok = report["status"] == "checked" &&
    report.dig("certificate", "status") == "proved" &&
    !%w[blocked unknown].include?(runtime_status)
  exit(ok ? 0 : 1)
rescue StandardError => e
  warn JSON.generate(status: "unknown", reason: e.message)
  exit 1
end
