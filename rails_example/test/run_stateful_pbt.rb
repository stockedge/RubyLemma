#!/usr/bin/env ruby
# frozen_string_literal: true

# Stateful property-based testing over the real Rails adapter for issue #35.
# Sequences are generated from the shared operation contract, executed through
# the same RailsFormal::StatefulHarness as the Quint ITF runner, and failures
# are shrunk with the failing sequence retained as a regression asset.

require "digest"
require "fileutils"
require "optparse"
require "tmpdir"

options = { seeds: 3, length: 5, total: 4 }
OptionParser.new do |parser|
  parser.banner = "Usage: run_stateful_pbt.rb [--seeds N] [--length N] [--total DAYS] [--output PATH]"
  parser.on("--seeds N", Integer) { |value| options[:seeds] = value }
  parser.on("--length N", Integer) { |value| options[:length] = value }
  parser.on("--total DAYS", Integer) { |value| options[:total] = value }
  parser.on("--output PATH") { |value| options[:output] = value }
end.parse!

abort "--seeds and --length must be positive" unless options[:seeds].positive? && options[:length].positive?

directory = Dir.mktmpdir("rails-stateful-pbt-")
at_exit do
  begin
    ActiveRecord::Base.connection_handler.clear_all_connections! if defined?(ActiveRecord::Base)
  rescue StandardError
    nil
  end
  FileUtils.remove_entry(directory) if File.directory?(directory)
end
ENV["DATABASE_URL"] = "sqlite3:#{File.join(directory, 'pbt.sqlite3')}"
ENV["RAILS_ENV"] = "test"
# Keep Rails boot and SQL diagnostics out of the machine-readable stream.
$stdout = $stderr

require_relative "../config/boot"
require_relative "../config/environment"
require "json"
require_relative "../../lib/rails_formal/stateful_harness"
require_relative "stateful_rails_harness"

Rails.application.routes.draw do
  post "/leave/requests", to: "rails_leave_requests#create"
  post "/leave/requests/:request_id/approve", to: "rails_leave_requests#approve"
end
Rails.logger.level = Logger::WARN

hashes = RailsFormal::RailsExampleStateful.source_hashes(options.fetch(:total))
implementation_sha = hashes.fetch("implementation_sha256")
operations = RailsFormal::RailsExampleStateful.operations
model_sha = hashes.fetch("model_sha256")

runs = []
generated_initial_state = { "used" => 0, "total" => options.fetch(:total), "created" => [], "approved" => [], "keys" => {} }
options.fetch(:seeds).times do |offset|
  seed = offset
  generated = RailsFormal::StatefulHarness.generate_sequence(
    operations: operations, seed: seed, length: options.fetch(:length),
    initial_state: generated_initial_state
  )
  sequence = generated.fetch("actions").map do |action|
    definition = operations.fetch(action.fetch("type"))
    definition.fetch("to_action").call(action)
  end
  adapter = RailsFormal::RailsExampleStateful::RailsAdapter.new(total: options.fetch(:total))
  abort "invalid generated trace for seed #{seed}" if sequence.size != options.fetch(:length) ||
    !RailsFormal::StatefulHarness.valid_trace?(sequence, operations, generated_initial_state)
  model = RailsFormal::RailsExampleStateful::LeaveStateModel.new(total: options.fetch(:total))
  report = RailsFormal::StatefulHarness.run(
    sequence, adapter: adapter, model: model, operations: operations, seed: seed,
    implementation_sha256: implementation_sha, model_sha256: model_sha
  )
  repeat = RailsFormal::StatefulHarness.run(
    sequence, adapter: adapter, model: model, operations: operations, seed: seed,
    implementation_sha256: implementation_sha, model_sha256: model_sha
  )
  run = {
    "seed" => seed,
    "generated" => generated,
    "sequence" => sequence,
    "status" => RailsFormal::StatefulHarness.repeated_run_status(sequence, report, repeat),
    "report" => report,
    "repeat_report" => repeat,
    "isolation" => adapter.isolation_evidence.merge(
      "repeat_run_identical" => report.eql?(repeat)
    )
  }
  if report.eql?(repeat) && report.fetch("status") != "agree"
    shrunk = RailsFormal::StatefulHarness.shrink(
      sequence, adapter: RailsFormal::RailsExampleStateful::RailsAdapter.new(total: options.fetch(:total)),
      model: model, operations: operations, seed: seed,
      implementation_sha256: implementation_sha, model_sha256: model_sha
    )
    run["shrink"] = shrunk
    if shrunk["status"] == "reduced" && shrunk["reproduced"] == true
      run["regression"] = RailsFormal::StatefulHarness.regression_artifact(shrunk)
    else
      run["diagnostic"] = RailsFormal::StatefulHarness.diagnostic_artifact(shrunk)
    end
    run["final_replay"] = {
      "status" => shrunk["status"],
      "reproduced" => shrunk["reproduced"],
      "original_failure_signature" => shrunk["original_failure_signature"],
      "final_failure_signature" => shrunk["final_failure_signature"],
      "reset_status" => shrunk.dig("replay", "reset", "status")
    }
  end
  runs << run
end

failed = runs.reject { |run| run.fetch("status") == "agree" }
document = {
  "schema_version" => 1,
  "kind" => "rails_formal_stateful_pbt",
  "provenance" => "live_rails_sqlite",
  "seeds" => options.fetch(:seeds),
  "length" => options.fetch(:length),
  "total" => options.fetch(:total),
  "status" => failed.empty? ? "agree" : "failed",
  "implementation_sha256" => implementation_sha,
  "controller_sha256" => hashes.fetch("controller_sha256"),
  "model_sha256" => model_sha,
  "operation_contract_sha256" => runs.first&.dig("report", "operation_contract_sha256"),
  "projection_sha256" => runs.first&.dig("report", "projection_sha256"),
  "model" => {
    "kind" => "independent_ruby_model",
    "source" => "rails_example/test/stateful_rails_harness.rb",
    "independent_of_adapter" => true
  },
  "allowed_results" => runs.first&.dig("report", "allowed_results"),
  "enabledness" => runs.map { |run| run.dig("report", "enabledness") },
  "runs" => runs,
  "limitations" => [
    "Generation is finite and bounded by --seeds/--length; it is not exhaustive.",
    "The operation contract is shared with the adapter only through explicit action values, not proved equivalent.",
    "The run executes SQLite through Rails; PostgreSQL behavior is a separate probe.",
    "Regression artifacts are only emitted from a reduced shrink whose final replay matches the original failure signature."
  ]
}
if options[:output]
  File.write(File.expand_path(options.fetch(:output)), JSON.pretty_generate(document) + "\n")
end
STDOUT.puts JSON.generate(document)
exit(failed.empty? ? 0 : 1)
