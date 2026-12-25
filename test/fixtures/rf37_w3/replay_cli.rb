#!/usr/bin/env ruby
# frozen_string_literal: true

# Independent subprocess replay oracle for Issue #37 RF37.W3 saved
# counterexample records. Usage:
#   ruby test/fixtures/rf37_w3/replay_cli.rb --id RF37-W3-0001 --mode buggy

require "digest"
require "json"
require "optparse"
require_relative "neutral_db_app"

ROOT = File.expand_path("../../..", __dir__)

options = {
  catalog: "rails_formal/defects/rf37_w3_regressions.json",
  id: nil,
  mode: "buggy"
}
OptionParser.new do |parser|
  parser.banner = "Usage: ruby test/fixtures/rf37_w3/replay_cli.rb --id ID --mode buggy|fixed [--catalog PATH]"
  parser.on("--catalog PATH") { |value| options[:catalog] = value }
  parser.on("--id ID") { |value| options[:id] = value }
  parser.on("--mode MODE") { |value| options[:mode] = value }
  parser.on("-h", "--help") do
    puts parser
    exit 0
  end
end.parse!

abort "--id is required" unless options[:id]
catalog_path = File.absolute_path?(options[:catalog]) ? options[:catalog] : File.expand_path(options[:catalog], ROOT)
catalog = JSON.parse(File.read(catalog_path, encoding: "utf-8"))
record = catalog.fetch("regressions").find { |entry| entry["id"] == options[:id] }
abort "unknown record id #{options[:id].inspect}" unless record

result = RF37W3DbApp.replay(
  scenario: record.fetch("scenario"),
  actions: record.fetch("actions"),
  values: record.fetch("values"),
  mode: options.fetch(:mode),
  initial_database: record.fetch("initial_database")
)
payload = {
  "schema_version" => 1,
  "kind" => "rf37_w3_db_replay_observation",
  "record_id" => record.fetch("id"),
  "scenario" => record.fetch("scenario"),
  "mode" => options.fetch(:mode),
  "seed" => record.fetch("seed"),
  "actions_sha256" => Digest::SHA256.hexdigest(JSON.generate(record.fetch("actions"))),
  "expected_property_sha256" => record.fetch("property_sha256"),
  "status" => result.fetch("status"),
  "violation_signature" => result["violation_signature"],
  "state" => result.fetch("state"),
  "state_sha256" => Digest::SHA256.hexdigest(JSON.generate(result.fetch("state"))),
  "runtime" => {
    "ruby_version" => RUBY_VERSION,
    "ruby_platform" => RUBY_PLATFORM,
    "rails_version" => Gem.loaded_specs["rails"]&.version&.to_s,
    "activerecord_version" => ActiveRecord::VERSION::STRING,
    "sqlite3_gem_version" => Gem.loaded_specs["sqlite3"]&.version&.to_s,
    "database" => "sqlite3:memory:"
  }
}
puts JSON.generate(payload)
