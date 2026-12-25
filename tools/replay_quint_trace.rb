#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "optparse"
require "rbconfig"
require "time"
require_relative "rails_ruby_bin"
require_relative "../lib/rails_formal/rails_itf_plan"

ROOT = File.expand_path("..", __dir__)
IMPLEMENTATION_PATH = "rails_example/app/controllers/rails_leave_requests_controller.rb"
DEFAULT_MODEL_PATH = "rails_example/quint/rails_core.qnt"
REPLAY_RUNNER_PATH = "rails_example/test/replay_rails_scenario.rb"

def file_sha256(path)
  Digest::SHA256.hexdigest(File.binread(path).gsub("\r\n", "\n"))
end

def relative_path(root, path)
  expanded = File.expand_path(path)
  prefix = "#{File.expand_path(root)}#{File::SEPARATOR}"
  expanded.start_with?(prefix) ? expanded[prefix.length..] : expanded
end

def git_head(root)
  stdout, status = Open3.capture2("git", "rev-parse", "HEAD", chdir: root)
  status.success? ? stdout.strip : nil
rescue Errno::ENOENT
  nil
end

def load_action_document(root, path)
  raw = JSON.parse(File.read(File.expand_path(path, root), encoding: "utf-8"))
  actions = if raw.is_a?(Array)
    raw
  elsif raw.is_a?(Hash) && raw["trace"].is_a?(Hash) && raw["trace"]["actions"].is_a?(Array)
    raw["trace"]["actions"]
  elsif raw.is_a?(Hash) && raw["actions"].is_a?(Array)
    raw["actions"]
  elsif raw.is_a?(Hash) && raw["live_actions"].is_a?(Array)
    raw["live_actions"]
  end
  unless actions.is_a?(Array) && !actions.empty? &&
         actions.all? { |action| action.is_a?(Hash) && action["type"].is_a?(String) && !action["type"].empty? }
    abort "actions file has no nonempty actions array with string types"
  end
  actions
end

options = {}
plan_only = false
OptionParser.new do |parser|
  parser.banner = "Usage: ruby tools/replay_quint_trace.rb (--trace FILE | --actions FILE) --total DAYS [--model FILE] [--plan-only] [--report PATH]"
  parser.on("--trace FILE", "Quint ITF file") { |value| options[:trace] = value }
  parser.on("--actions FILE", "JSON action sequence or object containing actions/trace.actions") do |value|
    options[:actions] = value
  end
  parser.on("--total DAYS", Integer, "Owner's annual leave total") { |value| options[:total] = value }
  parser.on("--model FILE", "Quint model that produced the ITF trace") { |value| options[:model] = value }
  parser.on("--plan-only", "Print the decoded Rails replay actions without executing Rails") { plan_only = true }
  parser.on("--report PATH", "Write a live Rails replay report with provenance and trace digest") do |value|
    options[:report] = File.expand_path(value)
  end
end.parse!
if (options[:trace] && options[:actions]) || (!options[:trace] && !options[:actions]) || !options[:total]
  abort "choose exactly one of --trace or --actions, plus --total"
end
if plan_only && options[:report]
  abort "--plan-only cannot write a live Rails replay report"
end

input_kind = options[:actions] ? "actions" : "itf"
trace_path = File.expand_path(options[:actions] || options.fetch(:trace))
model_path = File.expand_path(options[:model] || File.join(ROOT, DEFAULT_MODEL_PATH))
if options[:actions]
  actions = load_action_document(ROOT, trace_path)
  model_actions = actions
else
  plan = RailsFormal::RailsItfPlan.load(trace_path)
  model_actions = plan.fetch("actions")
  actions = plan.fetch("live_actions")
end
if plan_only
  puts JSON.pretty_generate("input_kind" => input_kind, "rails_actions" => actions, "model_actions" => model_actions)
  exit 0
end

rails_ruby = RailsRubyBin.resolve(ROOT)
runner = File.expand_path(REPLAY_RUNNER_PATH, ROOT)
environment = ENV.to_h
%w[BUNDLE_PATH BUNDLE_APP_CONFIG BUNDLE_FROZEN BUNDLE_FORCE_RUBY_PLATFORM].each { |name| environment.delete(name) }
environment["BUNDLE_GEMFILE"] ||= File.join(ROOT, "rails_example/Gemfile")
environment["PATH"] = "#{File.dirname(rails_ruby)}:#{environment.fetch('PATH', '')}"
started = Time.now.utc
clock = Process.clock_gettime(Process::CLOCK_MONOTONIC)
stdout, stderr, status = Open3.capture3(environment, rails_ruby, runner, "--actions", JSON.generate(actions),
                                       "--total", options.fetch(:total).to_s, chdir: ROOT)
duration = (Process.clock_gettime(Process::CLOCK_MONOTONIC) - clock).round(3)

if options[:report]
  parsed_rows = stdout.lines.filter_map do |line|
    JSON.parse(line)
  rescue JSON::ParserError
    nil
  end
  final = parsed_rows.reverse.find { |row| row["result"] == "rails_replayed" } || {}
  steps = parsed_rows.select { |row| row["operation"] }
  implementation_path = File.join(ROOT, IMPLEMENTATION_PATH)
  head = git_head(ROOT)
  executed_ok = status.success? && final["result"] == "rails_replayed"
  actions_sha = Digest::SHA256.hexdigest(JSON.generate(actions))
  observations = final["runtime_observations"] || []
  report = {
    "schema_version" => 1,
    "kind" => "rails_formal_live_rails_replay",
    "status" => executed_ok ? "executed" : "failed",
    "provenance" => "live_rails_sqlite",
    "evidence_kind" => executed_ok ? "live_execution" : "execution_failed",
    "input_kind" => input_kind,
    "runner" => {
      "id" => "rails_itf_replay",
      "script" => "tools/replay_quint_trace.rb",
      "sha256" => file_sha256(__FILE__)
    },
    "trace" => relative_path(ROOT, trace_path),
    "trace_sha256" => file_sha256(trace_path),
    "actions_sha256" => actions_sha,
    "total_days" => options.fetch(:total),
    "initial_state" => { "used" => 0, "total" => options.fetch(:total) },
    "model" => { "path" => relative_path(ROOT, model_path), "sha256" => file_sha256(model_path) },
    "model_sha256" => file_sha256(model_path),
    "implementation" => { "path" => IMPLEMENTATION_PATH, "sha256" => file_sha256(implementation_path) },
    "implementation_sha256" => file_sha256(implementation_path),
    "commit" => head,
    "model_commit" => head,
    "implementation_commit" => head,
    "model_actions" => model_actions,
    "live_actions" => actions,
    "actions" => actions,
    "step_count" => steps.length,
    "steps" => steps,
    "observations" => observations,
    "result" => final,
    "live_rails_replay" => {
      "executed" => true,
      "required" => true,
      "provenance" => "live_rails_sqlite",
      "runner" => REPLAY_RUNNER_PATH,
      "runner_sha256" => file_sha256(runner),
      "ruby" => relative_path(ROOT, rails_ruby),
      "actions_sha256" => actions_sha,
      "steps_observed" => steps.length,
      "observations_sha256" => Digest::SHA256.hexdigest(JSON.generate(observations))
    },
    "execution" => {
      "command" => [relative_path(ROOT, rails_ruby), REPLAY_RUNNER_PATH,
                    "--actions", "<decoded actions>", "--total", options.fetch(:total).to_s],
      "exit_status" => status.exitstatus,
      "started_at" => started.iso8601,
      "duration_seconds" => duration,
      "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
      "stderr_sha256" => Digest::SHA256.hexdigest(stderr)
    },
    "exit_status" => status.exitstatus,
    "limitations" => [
      "This report records one live Rails/SQLite execution of the supplied trace; it is not a proof over all traces.",
      "Recorded fixtures or plan-only decoding are not live replay and cannot produce this report.",
      "The report is only live evidence after a verifier re-executes the registered runner and matches trace, actions, model, implementation, commit, and observed values."
    ]
  }
  File.write(options.fetch(:report), JSON.pretty_generate(report) + "\n")
end

puts stdout
warn stderr unless stderr.empty?
exit status.exitstatus
