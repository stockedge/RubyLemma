#!/usr/bin/env ruby
# frozen_string_literal: true

# Test-only oracle for deliberately false synthetic properties (`create` must be
# rejected, or `used` must remain zero). It exercises the Rails controller and
# SQLite replay path, and is not evidence that the application has a real defect.
require "json"
require "open3"
require "rbconfig"

root = File.expand_path("..", __dir__)
artifact = JSON.parse(File.read(ARGV.fetch(0)))
property = artifact["property"]
actions = artifact.dig("trace", "actions")
allowed_properties = %w[synthetic:create_must_be_rejected synthetic:used_must_remain_zero]
unless allowed_properties.include?(property) && actions.is_a?(Array)
  warn "oracle only accepts synthetic test properties"
  exit 2
end

if actions.empty?
  puts JSON.generate("status" => "not_reproduced")
  exit 0
end

valid_actions = actions.all? do |action|
  next false unless action.is_a?(Hash) &&
    [1, 10, 11].include?(action["actor_id"]) &&
    action["request_id"].is_a?(Integer) && action["days"].is_a?(Integer) && action["days"].positive?

  case action["type"]
  when "create_request"
    [1, 10, 11].include?(action["employee_id"]) &&
      action["idempotency_key"].is_a?(String) &&
      action["idempotency_key"].match?(/\A[A-Za-z0-9_-]{1,64}\z/)
  when "approve"
    property == "synthetic:used_must_remain_zero"
  else
    false
  end
end
unless valid_actions
  puts JSON.generate("status" => "not_reproduced")
  exit 0
end

if property == "synthetic:used_must_remain_zero"
  created_ids = actions.select { |action| action["type"] == "create_request" }.map { |action| action["request_id"] }
  approval_ids = actions.select { |action| action["type"] == "approve" }.map { |action| action["request_id"] }.uniq
  fixtures = (approval_ids - created_ids).map do |request_id|
    sample = actions.find { |action| action["request_id"] == request_id }
    { "type" => "fixture_request", "request_id" => request_id, "days" => sample.fetch("days") }
  end
else
  fixtures = []
end

environment = ENV.to_h
%w[BUNDLE_PATH BUNDLE_APP_CONFIG BUNDLE_FROZEN BUNDLE_FORCE_RUBY_PLATFORM].each { |name| environment.delete(name) }
environment["BUNDLE_GEMFILE"] = File.join(root, "rails_example/Gemfile")
runner = File.join(root, "rails_example/test/replay_rails_scenario.rb")
rails_ruby = ENV.fetch("RAILS_REPLAY_RUBY_BIN", RbConfig.ruby)
environment["PATH"] = "#{File.dirname(rails_ruby)}:#{environment.fetch("PATH", "")}" if ENV.key?("RAILS_REPLAY_RUBY_BIN")
stdout, stderr, status = Open3.capture3(environment, rails_ruby, runner,
  "--actions", JSON.generate(fixtures + actions), "--total", artifact.fetch("total_days").to_s, chdir: root)
unless status.success?
  warn stderr unless stderr.empty?
  warn stdout unless stdout.empty?
  exit status.exitstatus
end

rows = stdout.lines.filter_map do |line|
  JSON.parse(line)
rescue JSON::ParserError
  nil
end
observations = rows.filter_map do |row|
  row.fetch("runtime_observations", nil)
end.flatten.reject { |row| row.fetch("operation") == "fixture_request" }
raise "Rails replay produced no action observations" if observations.empty?

violation = case property
            when "synthetic:create_must_be_rejected"
              observations.any? { |item| item.fetch("status") == 201 }
            when "synthetic:used_must_remain_zero"
              observations.any? { |item| item.fetch("used").positive? }
            end
trace = {
  "actions" => actions,
  "states" => observations.each_with_index.map do |item, index|
    { "step" => index + 1, "operation" => item.fetch("operation"), "status" => item.fetch("status"),
      "used" => item.fetch("used"), "effects" => item.fetch("effects") }
  end
}
puts JSON.generate("status" => (violation ? "violation" : "not_reproduced"),
  "failure_signature" => (property if violation),
  "trace" => trace,
  "replay" => {
    "status" => (violation ? "reproduced" : "not_reproduced"),
    "provenance" => "live_rails_sqlite",
    "runner" => "rails_example/test/replay_rails_scenario.rb",
    "executed_steps" => observations.length
  })
