#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require "open3"
require "tmpdir"
require_relative "rails_ruby_bin"
require_relative "../rails_example/app/effects/rails_effect_contract"

options = {}
OptionParser.new do |parser|
  parser.banner = "Usage: ruby tools/replay_leave_trace.rb (--trace FILE | --quint FILE --scenario NAME --lean-effects FILE) --spec FILE"
  parser.on("--trace FILE") { |value| options[:trace] = value }
  parser.on("--quint FILE") { |value| options[:quint] = value }
  parser.on("--scenario NAME") { |value| options[:scenario] = value }
  parser.on("--spec FILE") { |value| options[:spec] = value }
  parser.on("--lean-effects FILE") { |value| options[:lean_effects] = value }
end.parse!
abort "--trace or --quint, plus --spec, are required" unless (options[:trace] || options[:quint]) && options[:spec]

scenario = JSON.parse(File.read(options[:spec])).fetch("scenarios").find do |item|
  item.fetch("name") == options[:scenario]
end
abort "scenario not found in extracted spec" unless scenario
if options[:quint]
  abort "--lean-effects is required when replaying a Quint scenario" unless options[:lean_effects]
  lean_scenarios = JSON.parse(File.read(options.fetch(:lean_effects)))
  lean_scenario = lean_scenarios.find { |item| item.fetch("name") == scenario.fetch("name") }
  abort "scenario missing from Lean lowering output" unless lean_scenario
  expected_lean_effects = lean_scenario.fetch("effect_trace")
  abort "Lean scenario effect trace must be an array of labels" unless
    expected_lean_effects.is_a?(Array) && expected_lean_effects.all? { |effect| effect.is_a?(String) }
  actions = scenario.fetch("actions").filter_map do |action|
    case action.fetch("type")
    when "approve"
      { "type" => "approve", "actor_id" => action.fetch("actor_id"), "request_id" => action.fetch("request_id"), "days" => scenario.fetch("request_days") }
    when "create_request"
      { "type" => "create_request", "actor_id" => action.fetch("actor_id"), "employee_id" => action.fetch("employee_id"),
        "request_id" => action.fetch("request_id"), "days" => scenario.fetch("request_days"), "idempotency_key" => action.fetch("idempotency_key") }
    end
  end
  step = nil
  operation_index = 0
  approved_requests = {}
  used_days = 0
  created_keys = {}
  scenario.fetch("actions").each do |item|
    case item.fetch("type")
    when "create_request"
      step = actions.fetch(operation_index)
      operation_index += 1
      key = item.fetch("idempotency_key")
      if created_keys.key?(key)
        step["expected_effects"] = RailsEffectContract.trace("create_retry_with_key")
      elsif used_days + scenario.fetch("request_days") <= scenario.fetch("total")
        step["expected_effects"] = RailsEffectContract.trace("create_insert_with_key")
        created_keys[key] = item.fetch("request_id")
      else
        step["expected_effects"] = RailsEffectContract.trace("create_reject_with_key")
      end
    when "approve"
      step = actions.fetch(operation_index)
      operation_index += 1
      request_id = item.fetch("request_id")
      if item.fetch("actor_id") != 10
        step["expected_effects"] = RailsEffectContract.trace("approve_unauthorized")
      elsif approved_requests[request_id]
        step["expected_effects"] = RailsEffectContract.trace("approve_retry")
      elsif used_days + scenario.fetch("request_days") <= scenario.fetch("total")
        step["expected_effects"] = RailsEffectContract.trace("approve_insert")
        used_days += scenario.fetch("request_days")
        approved_requests[request_id] = true
      else
        step["expected_effects"] = RailsEffectContract.trace("approve_reject")
      end
    when "expect_status"
      step["expected_status"] = item.fetch("value") if step
    when "expect_used"
      step["expected_used"] = item.fetch("value") if step
    end
  end
  created_ids = actions.select { |item| item["type"] == "create_request" }.map { |item| item.fetch("request_id") }
  approval_ids = actions.select { |item| item["type"] == "approve" }.map { |item| item.fetch("request_id") }.uniq
  fixture_requests = (approval_ids - created_ids).map do |request_id|
    { "type" => "fixture_request", "request_id" => request_id, "days" => scenario.fetch("request_days"),
      "expected_effects" => RailsEffectContract.trace("create_insert_with_key") }
  end
  actions = fixture_requests + actions
  command = [ENV.fetch("QUINT_BIN", "quint"), "test", "--backend=typescript", options.fetch(:quint), "--match=extractedScenario1Test"]
  _stdout, stderr, status = Open3.capture3(*command)
  warn stderr unless stderr.empty?
  abort "Quint scenario failed" unless status.success?
  repository_root = File.expand_path("..", __dir__)
  rails_ruby = RailsRubyBin.resolve(repository_root)
  replay_env = ENV.to_h
  %w[BUNDLE_PATH BUNDLE_APP_CONFIG BUNDLE_FROZEN BUNDLE_FORCE_RUBY_PLATFORM].each { |name| replay_env.delete(name) }
  replay_env["PATH"] = "#{File.dirname(rails_ruby)}:#{replay_env.fetch('PATH', '')}"
  command = [rails_ruby, "rails_example/test/replay_rails_scenario.rb", "--actions", JSON.generate(actions),
             "--total", scenario.fetch("total").to_s]
  stdout, stderr, status = Open3.capture3(replay_env, *command)
  unless status.success?
    warn stderr unless stderr.empty?
    warn stdout unless stdout.empty?
    abort "Rails scenario replay failed with exit status #{status.exitstatus}"
  end
  measured_effects = stdout.lines.filter_map do |line|
    begin
      row = JSON.parse(line)
      row["effects"] if row.is_a?(Hash) && row["effects"].is_a?(Array)
    rescue JSON::ParserError
      nil
    end
  end.flatten
  unless measured_effects == expected_lean_effects
    warn stderr unless stderr.empty?
    abort "Rails measured effect trace differs from Lean scenario lowering: expected #{expected_lean_effects.inspect}, got #{measured_effects.inspect}"
  end
  runtime_result = JSON.parse(stdout.lines.last)
  runtime_steps = runtime_result.fetch("runtime_observations")
  cumulative_audit_inserts = 0
  runtime_steps.each do |step|
    cumulative_audit_inserts += step.fetch("effects").count("audit_insert")
    abort "Rails audit row count differs from emitted effects after #{step.fetch('operation')}" unless
      step.fetch("audit_events").length == cumulative_audit_inserts
  end
  operation_steps = runtime_steps.reject { |item| item.fetch("operation") == "fixture_request" }
  runtime_trace = {
    "effects" => runtime_steps.flat_map { |item| item.fetch("effects") },
    "observations" => operation_steps.map do |item|
      { "status" => item.fetch("status"), "used" => item.fetch("used") }
    end,
    "request_rows" => runtime_result.fetch("runtime_observations").last.fetch("request_rows").map do |row|
      { "id" => row.fetch("id"), "employee_id" => row.fetch("employee_id"),
        "requested_days" => row.fetch("requested_days"), "request_key" => row.fetch("request_key"),
        "approved_by_id" => row.fetch("approved_by_id") }
    end,
    "approved_request_ids" => runtime_result.fetch("runtime_observations").last.fetch("approved_request_ids"),
    "audit_event_count" => runtime_result.fetch("audit_events").length,
    "used_days" => runtime_result.fetch("used"),
    "transactions_closed" => runtime_steps.none? { |item| item.fetch("transaction_open") }
  }
  repository_root = File.expand_path("..", __dir__)
  Dir.mktmpdir("rails-runtime-trace-check-") do |directory|
    runtime_path = File.join(directory, "runtime-trace.json")
    File.write(runtime_path, JSON.generate(runtime_trace))
    checker = File.join(repository_root, "test/rails_runtime_trace_check.lean")
    checker_stdout, checker_stderr, checker_status = Open3.capture3(
      "lake", "env", "lean", "--run", checker,
      "--scenarios", File.expand_path(options.fetch(:spec)),
      "--runtime", runtime_path,
      "--scenario", scenario.fetch("name"),
      chdir: repository_root
    )
    unless checker_status.success?
      warn checker_stderr unless checker_stderr.empty?
      warn checker_stdout unless checker_stdout.empty?
      abort "Lean kernel rejected the Rails runtime trace"
    end
    puts checker_stdout
  end
  puts stdout
  warn stderr unless stderr.empty?
  exit status.exitstatus
end

trace = JSON.parse(File.read(options[:trace]))
states = trace.fetch("states")
requested_count = scenario.fetch("actions").count { |item| item.fetch("type") == "approve" }
candidate_states = states.drop(1).select { |state| state.fetch("trace").length == requested_count }
abort "Quint trace has no state at the extracted scenario length" if candidate_states.empty?
final_state = candidate_states.first
trace_value = final_state.fetch("requestHistory")
actor_values = final_state.fetch("actorHistory")
day_values = final_state.fetch("dayTrace")
expected_used = final_state.fetch("used").fetch("#bigint").to_i
expected_status = final_state.fetch("lastStatus").fetch("#bigint").to_i
effect_values = final_state.fetch("effectTrace")
effect_segments = []
effect_offset = 0
trace_value.each_index do |index|
  if final_state.fetch("statusHistory").fetch(index).fetch("#bigint").to_i == 403
    segment = effect_values.slice(effect_offset, 2)
    abort "Quint unauthorized effect trace differs from the modeled Rails read path" unless segment == ["request_read", "employee_read"]
    effect_offset += segment.length
    effect_segments << segment
  else
    commit_offset = effect_values.each_index.find { |offset| offset >= effect_offset && effect_values[offset] == "transaction_commit" }
    abort "Quint effect trace ends in an open transaction" unless commit_offset
    effect_segments << effect_values.slice(effect_offset, commit_offset - effect_offset + 1)
    effect_offset = commit_offset + 1
  end
end
abort "Quint effect trace contains unassigned effects" unless effect_offset == effect_values.length
abort "Quint effect and action trace lengths differ" unless effect_segments.length == trace_value.length
assertions = Hash.new { |hash, key| hash[key] = {} }
assertion_step = -1
scenario.fetch("actions").each do |action|
  if action.fetch("type") == "approve"
    assertion_step += 1
  elsif action.fetch("type") == "expect_status"
    assertions[assertion_step]["expected_status"] = action.fetch("value")
  elsif action.fetch("type") == "expect_used"
    assertions[assertion_step]["expected_used"] = action.fetch("value")
  end
end
actions = trace_value.each_with_index.map do |request, index|
  actor = actor_values.fetch(index).fetch("tag")
  request_id = request.fetch("tag") == "first" ? 1 : 2
  actor_id = { "manager" => 10, "peer" => 11 }.fetch(actor) { abort "unsupported Quint trace actor: #{actor}" }
  days = day_values.fetch(index).fetch("#bigint").to_i
  { "type" => "approve", "actor_id" => actor_id, "request_id" => request_id, "days" => days,
    "expected_effects" => effect_segments.fetch(index),
    "expected_status" => final_state.fetch("statusHistory").fetch(index).fetch("#bigint").to_i,
    "expected_used" => final_state.fetch("usedHistory").fetch(index).fetch("#bigint").to_i,
    "replayed" => final_state.fetch("approved").any? { |item| item.fetch("tag") == request.fetch("tag") } && index.positive? && trace_value[0...index].any? { |prior| prior.fetch("tag") == request.fetch("tag") } }
end

actions.each { |action| action["days"] = scenario.fetch("request_days") }
scenario_actions = []
scenario_step = -1
scenario.fetch("actions").each do |action|
  if action.fetch("type") == "approve"
    scenario_step += 1
    scenario_actions[scenario_step] = { "actor_id" => action.fetch("actor_id"), "request_id" => action.fetch("request_id"),
                                        "days" => scenario.fetch("request_days"), "replayed" => scenario_actions.any? { |prior| prior && prior["request_id"] == action.fetch("request_id") } }
  elsif action.fetch("type") == "expect_status"
    scenario_actions[scenario_step]["expected_status"] = action.fetch("value")
  elsif action.fetch("type") == "expect_used"
    scenario_actions[scenario_step]["expected_used"] = action.fetch("value")
  end
end
final_used = scenario.fetch("actions").reverse.find { |item| item["type"] == "expect_used" }&.fetch("value") || expected_used
final_status = scenario.fetch("actions").reverse.find { |item| item["type"] == "expect_status" }&.fetch("value") || expected_status
raise "Quint trace differs from extracted scenario actions" unless actions.map { |item| item.slice("actor_id", "request_id", "days", "replayed") } == scenario_actions

fixture_requests = actions.map { |item| item.fetch("request_id") }.uniq.map do |request_id|
  { "type" => "fixture_request", "request_id" => request_id, "days" => scenario.fetch("request_days"),
    "expected_effects" => RailsEffectContract.trace("create_insert_with_key") }
end
repository_root = File.expand_path("..", __dir__)
rails_ruby = RailsRubyBin.resolve(repository_root)
replay_env = ENV.to_h
%w[BUNDLE_PATH BUNDLE_APP_CONFIG BUNDLE_FROZEN BUNDLE_FORCE_RUBY_PLATFORM].each { |name| replay_env.delete(name) }
replay_env["PATH"] = "#{File.dirname(rails_ruby)}:#{replay_env.fetch('PATH', '')}"
command = [rails_ruby, "rails_example/test/replay_rails_scenario.rb", "--actions", JSON.generate(fixture_requests + actions),
           "--total", scenario.fetch("total").to_s]
stdout, stderr, status = Open3.capture3(replay_env, *command)
puts stdout
warn stderr unless stderr.empty?
exit status.exitstatus
