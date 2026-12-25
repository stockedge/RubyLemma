#!/usr/bin/env ruby
# frozen_string_literal: true

# Executes a Quint ITF trace or a stateful-PBT action sequence through the real
# Rails application and ActiveRecord models, using the common
# RailsFormal::StatefulHarness operation contract.  The runner resets between
# runs and emits a regression artifact with seed/hashes.

require "digest"
require "fileutils"
require "optparse"
require "tmpdir"

options = { total: 4 }
OptionParser.new do |parser|
  parser.banner = "Usage: run_stateful_sequence.rb (--sequence FILE | --itf FILE | --replay-regression FILE) [--total DAYS] [--seed N] [--artifact PATH]"
  parser.on("--replay-regression FILE") { |value| options[:replay] = value }
  parser.on("--sequence PATH") { |value| options[:sequence] = value }
  parser.on("--itf PATH") { |value| options[:itf] = value }
  parser.on("--total DAYS", Integer) { |value| options[:total] = value }
  parser.on("--seed N") { |value| options[:seed] = value }
  parser.on("--model-sha SHA") { |value| options[:model_sha] = value }
  parser.on("--artifact PATH") { |value| options[:artifact] = value }
  parser.on("--regression PATH") { |value| options[:regression] = value }
  parser.on("--diagnostic PATH") { |value| options[:diagnostic] = value }
end.parse!
abort "choose exactly one trace input" unless options.slice(:sequence, :itf, :replay).size == 1

directory = Dir.mktmpdir("rails-stateful-run-")
at_exit do
  begin
    ActiveRecord::Base.connection_handler.clear_all_connections! if defined?(ActiveRecord::Base)
  rescue StandardError
    nil
  end
  FileUtils.remove_entry(directory) if File.directory?(directory)
end
ENV["DATABASE_URL"] = "sqlite3:#{File.join(directory, 'stateful.sqlite3')}"
ENV["RAILS_ENV"] = "test"

require_relative "../config/boot"
require_relative "../config/environment"
require "json"
require_relative "../../lib/rails_formal/stateful_harness"
require_relative "../../lib/rails_formal/rails_itf_plan"
require_relative "stateful_rails_harness"

# Runtime provenance consumed by StatefulHarness when live Rails replay is
# mandatory. It is attached to the real Rails/ActiveRecord adapter rather than
# supplied as a free-standing caller label.
RailsFormal::RailsExampleStateful::RailsAdapter.class_eval do
  def runtime_provenance
    connected = defined?(ActiveRecord::Base) && ActiveRecord::Base.connected?
    {
      "live_rails" => defined?(Rails) && connected,
      "provenance" => "live_rails_sqlite",
      "adapter" => "rails_active_record",
      "rails_version" => (Rails.version if defined?(Rails)),
      "database_adapter" => (ActiveRecord::Base.connection.adapter_name if connected)
    }
  end
end

Rails.application.routes.draw do
  post "/leave/requests", to: "rails_leave_requests#create"
  post "/leave/requests/:request_id/approve", to: "rails_leave_requests#approve"
end
Rails.logger.level = Logger::WARN

hashes = RailsFormal::RailsExampleStateful.source_hashes(options.fetch(:total))
implementation_sha = hashes.fetch("implementation_sha256")
model_sha = hashes.fetch("model_sha256")
abort "stateful model digest mismatch" if options[:model_sha] && options[:model_sha] != model_sha

trace_digest = nil
if options[:replay]
  saved = JSON.parse(File.read(options.fetch(:replay)))
  if options[:seed] && saved["seed"] != Integer(options.fetch(:seed))
    abort "regression seed mismatch"
  end
elsif options[:itf]
  plan = RailsFormal::RailsItfPlan.load(File.expand_path(options.fetch(:itf)))
  sequence = plan.fetch("live_actions")
  trace_digest = Digest::SHA256.hexdigest(File.binread(File.expand_path(options.fetch(:itf))).gsub("\r\n", "\n"))
else
  document = JSON.parse(File.read(File.expand_path(options.fetch(:sequence)), encoding: "utf-8"))
  sequence = document.is_a?(Array) ? document : document.fetch("actions")
  trace_digest = Digest::SHA256.hexdigest(JSON.generate(sequence))
end

adapter = RailsFormal::RailsExampleStateful::RailsAdapter.new(total: options.fetch(:total))
model = RailsFormal::RailsExampleStateful::LeaveStateModel.new(total: options.fetch(:total))
if options[:replay]
  result = RailsFormal::StatefulHarness.verify_regression_artifact(
    saved, adapter: adapter, model: model, operations: RailsFormal::RailsExampleStateful.operations,
    implementation_sha256: implementation_sha, model_sha256: model_sha,
    require_live_rails_replay: true
  )
  File.write(options[:artifact], JSON.pretty_generate(result) + "\n") if options[:artifact]
  puts JSON.generate(result)
  exit(result["matched"] ? 0 : 1)
end
seed = options[:seed] ? Integer(options.fetch(:seed)) : 0
kwargs = { adapter: adapter, model: model, operations: RailsFormal::RailsExampleStateful.operations,
           seed: seed, implementation_sha256: implementation_sha,
           model_sha256: model_sha, require_live_rails_replay: true }
first = RailsFormal::StatefulHarness.run(sequence, **kwargs)
second = RailsFormal::StatefulHarness.run(sequence, **kwargs)

same_first = first.fetch("steps").map { |step| [step["status"], step["implementation"], step["implementation_result"]] }
same_second = second.fetch("steps").map { |step| [step["status"], step["implementation"], step["implementation_result"]] }
isolation = adapter.isolation_evidence.merge(
  "reset_between_runs" => first.dig("reset", "status") == "ok" && second.dig("reset", "status") == "ok",
  "repeat_run_identical" => same_first == same_second
)
status = if first.fetch("status") != "agree" || second.fetch("status") != "agree"
           first.fetch("status") == "error" || second.fetch("status") == "error" ? "error" : "disagree"
         elsif isolation.fetch("repeat_run_identical") && isolation.fetch("reset_between_runs")
           "agree"
         else
           "error"
         end

shrink = nil
regression = nil
diagnostic = nil
if status != "agree"
  shrink = RailsFormal::StatefulHarness.shrink(
    sequence, adapter: RailsFormal::RailsExampleStateful::RailsAdapter.new(total: options.fetch(:total)),
    model: RailsFormal::RailsExampleStateful::LeaveStateModel.new(total: options.fetch(:total)),
    operations: RailsFormal::RailsExampleStateful.operations, seed: seed,
    implementation_sha256: implementation_sha, model_sha256: model_sha,
    require_live_rails_replay: true
  )
  if shrink["status"] == "reduced" && shrink["reproduced"] == true
    regression = RailsFormal::StatefulHarness.regression_artifact(shrink)
    RailsFormal::StatefulHarness.write_regression_artifact(shrink, File.expand_path(options[:regression])) if options[:regression]
  else
    diagnostic = RailsFormal::StatefulHarness.diagnostic_artifact(shrink)
    RailsFormal::StatefulHarness.write_diagnostic_artifact(shrink, File.expand_path(options[:diagnostic])) if options[:diagnostic]
  end
end

report = {
  "schema_version" => 1,
  "kind" => "rails_formal_rails_stateful_run",
  "provenance" => "live_rails_sqlite",
  "evidence_kind" => "live_execution",
  "status" => status,
  "mode" => options[:itf] ? "quint_itf" : "stateful_pbt_sequence",
  "sequence" => sequence,
  "sequence_length" => sequence.length,
  "seed" => seed,
  "trace_sha256" => trace_digest,
  "implementation_sha256" => implementation_sha,
  "controller_sha256" => hashes.fetch("controller_sha256"),
  "model_sha256" => model_sha,
  "operation_contract_sha256" => first["operation_contract_sha256"],
  "projection_sha256" => first["projection_sha256"],
  "runtime_replay" => first["runtime_replay"],
  "initial_state" => first["initial_state"],
  "model_initial_state" => first["model_initial_state"],
  "model" => {
    "kind" => "independent_ruby_model",
    "sha256" => model_sha,
    "source" => "rails_example/test/stateful_rails_harness.rb",
    "independent_of_adapter" => true
  },
  "allowed_results" => first["allowed_results"],
  "enabledness" => first["enabledness"],
  "first_run" => first,
  "repeat_run" => second,
  "shrink" => shrink,
  "regression" => regression,
  "diagnostic" => diagnostic,
  "final_replay" => shrink && {
    "status" => shrink["status"],
    "reproduced" => shrink["reproduced"],
    "original_failure_signature" => shrink["original_failure_signature"],
    "final_failure_signature" => shrink["final_failure_signature"],
    "replay_status" => shrink.dig("replay", "status"),
    "reset_status" => shrink.dig("replay", "reset", "status")
  },
  "isolation" => isolation,
  "limitations" => [
    "Agreement holds for the supplied finite sequence only.",
    "The Rails adapter and the pure-Ruby model are separate programs; neither is proved equivalent to the other.",
    "The run uses SQLite in the live Rails process; PostgreSQL execution is a separate probe.",
    "A step error or disagreement is retained, never converted into agreement.",
    "Regression artifacts are only emitted from a reduced shrink whose final replay matches the original failure signature."
  ]
}

if options[:artifact]
  File.write(File.expand_path(options.fetch(:artifact)), JSON.pretty_generate(report) + "\n")
end
puts JSON.generate(report)
exit(status == "agree" ? 0 : 1)
