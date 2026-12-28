#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "fileutils"
require_relative "../lib/rails_formal/external_broker_mysql_probe"

if ARGV.size != 2
  warn "usage: ruby tools/external_broker_mysql_probe.rb SCENARIO_JSON OUTPUT_DIR"
  exit 2
end

model_path, output_dir = ARGV
begin
  spec = JSON.parse(File.binread(model_path))
  model = RailsFormal::ExternalBrokerMysqlProbe.new(spec)
rescue JSON::ParserError, ArgumentError, SystemCallError => e
  warn JSON.generate(status: "invalid", reason: RailsFormal::ExternalBrokerMysqlProbe.redact_local_paths(e.message))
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
  warn JSON.generate(status: "unknown", reason: RailsFormal::ExternalBrokerMysqlProbe.redact_local_paths(e.message))
  exit 1
end
