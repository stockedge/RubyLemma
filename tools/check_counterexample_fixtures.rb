#!/usr/bin/env ruby
# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "tmpdir"
require_relative "rails_ruby_bin"

ALLOWED_ORACLE_SCRIPTS = %w[
  test/rails_formal_rails_replay_oracle.rb
  tools/rails_bug_replay_oracle.rb
].freeze

ORACLE_RUNTIME_PROVENANCE = {
  "test/rails_formal_rails_replay_oracle.rb" => "live_rails_sqlite",
  "tools/rails_bug_replay_oracle.rb" => "rails_active_record_sqlite"
}.freeze

LEAVE_ACTION_TYPES = %w[fixture_request create_request approve].freeze

def validate_allowlisted_oracle!(root, cmd)
  abort "oracle_command must be an argv array" unless cmd.is_a?(Array) && cmd.length >= 2 && cmd.all? { |s| s.is_a?(String) && !s.empty? }
  abort "oracle interpreter must be ruby" unless cmd[0] == "ruby" || File.basename(cmd[0]) == "ruby"
  script_abs = File.expand_path(cmd[1], root)
  root_prefix = "#{File.expand_path(root)}/"
  abort "oracle script escapes repository root: #{cmd[1]}" unless script_abs.start_with?(root_prefix)
  rel = script_abs.delete_prefix(root_prefix)
  abort "oracle script #{rel.inspect} is not allowlisted" unless ALLOWED_ORACLE_SCRIPTS.include?(rel) && File.file?(script_abs)
  extra = cmd.drop(2)
  idx = 0
  while idx < extra.length
    case extra[idx]
    when "--mode"
      abort "invalid oracle --mode" unless %w[buggy fixed].include?(extra[idx + 1])
    when "--bug"
      abort "invalid oracle --bug" unless extra[idx + 1].to_s.match?(/\Abug:[a-z0-9_]+\z/)
    else
      abort "disallowed oracle flag #{extra[idx].inspect}"
    end
    idx += 2
  end
  [rel, script_abs, extra]
end

def file_sha256(path)
  Digest::SHA256.hexdigest(File.binread(path).gsub("\r\n", "\n"))
end

def parse_report!(path, label)
  abort "#{label}: live Rails replay did not produce a report" unless File.file?(path)
  report = JSON.parse(File.read(path, encoding: "utf-8"))
  abort "#{label}: live Rails replay report is not an object" unless report.is_a?(Hash)
  abort "#{label}: missing live Rails provenance" unless report["provenance"] == "live_rails_sqlite"
  live = report["live_rails_replay"]
  abort "#{label}: report is not from a live Rails execution" unless
    live.is_a?(Hash) && live["executed"] == true && live["provenance"] == "live_rails_sqlite" &&
    live["runner"] == "rails_example/test/replay_rails_scenario.rb"
  report
end

def validate_live_rails_report!(root, report, actions, label)
  runner = File.join(root, "rails_example/test/replay_rails_scenario.rb")
  expected_actions_sha = Digest::SHA256.hexdigest(JSON.generate(actions))
  abort "#{label}: report actions digest differs" unless report["actions_sha256"] == expected_actions_sha
  abort "#{label}: live Rails report actions digest differs" unless
    report.dig("live_rails_replay", "actions_sha256") == expected_actions_sha
  abort "#{label}: live Rails runner digest changed" unless
    report.dig("live_rails_replay", "runner_sha256") == file_sha256(runner)
  execution = report["execution"]
  abort "#{label}: live Rails execution evidence is incomplete" unless
    execution.is_a?(Hash) && execution["exit_status"].is_a?(Integer) &&
    execution["stdout_sha256"].is_a?(String) && execution["stderr_sha256"].is_a?(String)
  abort "#{label}: report actions differ" unless report["actions"] == actions
  abort "#{label}: report total days missing" unless report["total_days"].is_a?(Integer)
end

def run_live_rails_actions!(root, rails_ruby, artifact, actions, label)
  Dir.mktmpdir("rails-formal-fixture-actions-") do |directory|
    actions_path = File.join(directory, "actions.json")
    report_path = File.join(directory, "live-rails-report.json")
    File.write(actions_path, JSON.generate(actions))
    replay_tool = File.join(root, "tools/replay_quint_trace.rb")
    command = [rails_ruby, replay_tool, "--actions", actions_path,
               "--total", artifact.fetch("total_days").to_s, "--report", report_path]
    _stdout, stderr, status = Open3.capture3({ "RAILS_REPLAY_RUBY_BIN" => rails_ruby }, *command, chdir: root)
    warn stderr unless stderr.empty?
    abort "#{label}: live Rails action replay failed (#{status.exitstatus})" unless
      status.exitstatus.nil? || status.exitstatus.zero? || File.file?(report_path)
    report = parse_report!(report_path, label)
    validate_live_rails_report!(root, report, actions, label)
    abort "#{label}: live Rails replay did not execute the Rails runner" unless
      report["input_kind"] == "actions" && report.dig("execution", "exit_status").is_a?(Integer)
    report
  end
end

def run_live_rails_trace!(root, rails_ruby, artifact, label)
  Dir.mktmpdir("rails-formal-fixture-trace-") do |directory|
    trace_path = File.join(directory, "trace.itf.json")
    report_path = File.join(directory, "live-rails-report.json")
    File.write(trace_path, JSON.generate(artifact.fetch("trace")))
    replay_tool = File.join(root, "tools/replay_quint_trace.rb")
    command = [rails_ruby, replay_tool, "--trace", trace_path,
               "--total", artifact.fetch("total_days").to_s, "--report", report_path]
    stdout, stderr, status = Open3.capture3({ "RAILS_REPLAY_RUBY_BIN" => rails_ruby }, *command, chdir: root)
    warn stderr unless stderr.empty?
    abort "#{label}: live Rails ITF replay failed (#{status.exitstatus})#{": #{stdout}" unless stdout.empty?}" unless status.success?
    report = parse_report!(report_path, label)
    abort "#{label}: live Rails ITF replay is not a successful live execution" unless
      report["status"] == "executed" && report["evidence_kind"] == "live_execution" &&
      report["input_kind"] == "itf" && report["exit_status"].zero? &&
      report.dig("result", "result") == "rails_replayed" && report["step_count"].is_a?(Integer) && report["step_count"].positive?
    abort "#{label}: live Rails ITF replay trace digest differs" unless report["trace_sha256"] == file_sha256(trace_path)
    validate_live_rails_report!(root, report, report.fetch("actions"), label)
    report
  end
end

def leave_replayable_actions?(actions)
  actions.is_a?(Array) && !actions.empty? && actions.all? do |action|
    next false unless action.is_a?(Hash) && LEAVE_ACTION_TYPES.include?(action["type"])

    case action["type"]
    when "fixture_request"
      action["request_id"].is_a?(Integer) && (action["days"].nil? || action["days"].is_a?(Integer))
    when "create_request"
      action["actor_id"].is_a?(Integer) && action["employee_id"].is_a?(Integer) &&
        action["request_id"].is_a?(Integer) && action["days"].is_a?(Integer) &&
        action["idempotency_key"].is_a?(String)
    when "approve"
      action["actor_id"].is_a?(Integer) && action["request_id"].is_a?(Integer) &&
        (action["days"].nil? || action["days"].is_a?(Integer))
    else
      false
    end
  end
end

root = File.expand_path("..", __dir__)
rails_ruby = RailsRubyBin.resolve(root)
replay_env = { "RAILS_REPLAY_RUBY_BIN" => rails_ruby }
fixtures = Dir.glob(File.join(root, "test/fixtures/counterexamples/*.json")).sort
fixtures.each do |path|
  artifact = JSON.parse(File.read(path, encoding: "utf-8"))
  abort "#{path}: not promoted through review" unless artifact.dig("regression", "status") == "promoted"
  min_status = artifact.dig("minimization", "status")
  abort "#{path}: trace was not minimized" unless %w[prefix_minimized bounded_reduced action_minimized].include?(min_status)
  abort "#{path}: no Rails replay evidence" unless artifact.dig("replay", "status") == "reproduced"
  trace_digest = Digest::SHA256.hexdigest(JSON.generate(artifact.fetch("trace")))
  abort "#{path}: trace digest is stale" unless artifact["trace_sha256"] == trace_digest
  abort "#{path}: replay used a different trace" unless artifact.dig("replay", "trace_sha256") == trace_digest
  abort "#{path}: reviewer/reason is missing" if artifact.dig("regression", "reviewer").to_s.strip.empty? || artifact.dig("regression", "reason").to_s.strip.empty?
  abort "#{path}: regression trace digest is stale" unless artifact.dig("regression", "trace_sha256") == trace_digest
  model = File.join(root, artifact.dig("model", "path"))
  abort "#{path}: model source is missing" unless File.file?(model)
  abort "#{path}: model digest changed" unless Digest::SHA256.file(model).hexdigest == artifact.dig("model", "sha256")
  abort "#{path}: no trace states" unless artifact.dig("trace", "states").is_a?(Array) && !artifact.dig("trace", "states").empty?

  if min_status == "action_minimized"
    oracle_cmd = artifact.dig("replay", "oracle_command")
    rel_script, script_abs, extra = validate_allowlisted_oracle!(root, oracle_cmd)
    expected_sha = artifact.dig("replay", "oracle_sha256")
    abort "#{path}: missing replay.oracle_sha256" unless expected_sha.is_a?(String) && expected_sha.match?(/\A[0-9a-f]{64}\z/)
    actual_sha = Digest::SHA256.file(script_abs).hexdigest
    abort "#{path}: oracle script #{rel_script} digest changed" unless expected_sha == actual_sha

    stdout, stderr, status = Open3.capture3(replay_env, rails_ruby, script_abs, *extra, path, chdir: root)
    warn stderr unless stderr.empty?
    abort "#{path}: action oracle replay failed (#{status.exitstatus}): #{stdout}" unless status.success?
    parsed = JSON.parse(stdout)
    abort "#{path}: action oracle did not reproduce violation" unless
      parsed["status"] == "violation" &&
      parsed.dig("replay", "status") == "reproduced" &&
      parsed["failure_signature"] == artifact.dig("replay", "failure_signature") &&
      parsed.dig("trace", "actions") == artifact.dig("trace", "actions")
    expected_provenance = ORACLE_RUNTIME_PROVENANCE.fetch(rel_script)
    abort "#{path}: action oracle did not report real runtime provenance #{expected_provenance.inspect}" unless
      parsed.dig("replay", "provenance") == expected_provenance
    abort "#{path}: action oracle reported no executed runtime steps" unless
      parsed.dig("replay", "executed_steps").is_a?(Integer) && parsed.dig("replay", "executed_steps").positive?

    if leave_replayable_actions?(artifact.dig("trace", "actions"))
      live_report = run_live_rails_actions!(root, rails_ruby, artifact, artifact.dig("trace", "actions"), path)
      abort "#{path}: live Rails action replay did not match artifact total_days" unless
        live_report["total_days"] == artifact["total_days"]
    end

    if (diff = artifact["differential_oracle"])
      fixed_cmd = diff.fetch("fixed_oracle_command")
      frel, f_abs, f_extra = validate_allowlisted_oracle!(root, fixed_cmd)
      abort "#{path}: fixed oracle digest changed" unless diff.fetch("oracle_sha256") == Digest::SHA256.file(f_abs).hexdigest
      f_out, f_err, f_status = Open3.capture3(replay_env, rails_ruby, f_abs, *f_extra, path, chdir: root)
      warn f_err unless f_err.empty?
      abort "#{path}: fixed oracle failed (#{f_status.exitstatus}): #{f_out}" unless f_status.success?
      f_parsed = JSON.parse(f_out)
      abort "#{path}: fixed oracle did not prevent bug (#{f_parsed['status'].inspect})" unless f_parsed["status"] == "not_reproduced"
      abort "#{path}: fixed oracle did not report real runtime provenance" unless
        f_parsed.dig("replay", "provenance") == ORACLE_RUNTIME_PROVENANCE.fetch(frel)
    end
  else
    replay_command = artifact.dig("replay", "command")
    if replay_command.is_a?(Array)
      abort "#{path}: fixture replay must use tools/replay_quint_trace.rb" unless
        replay_command.any? { |arg| arg.to_s.tr("\\", "/").end_with?("tools/replay_quint_trace.rb") }
      abort "#{path}: plan-only replay cannot count as live Rails replay" if replay_command.include?("--plan-only")
    end
    run_live_rails_trace!(root, rails_ruby, artifact, path)
  end
end
puts JSON.generate(status: "counterexample_fixtures_valid", fixtures: fixtures.length)
