#!/usr/bin/env ruby
# frozen_string_literal: true

# W-RF03.3 / Issue #200 isolated real CRuby/Rails replay runner.
# Started by RailsFormal::ExtractionEquivalence in a separate process with a
# Rails-capable Ruby (BUNDLE_GEMFILE=rails_example/Gemfile) and an isolated
# temp SQLite database. It boots the neutral Rails app, runs HTTP scenarios
# through Rack/Rails routing, and records status/body/DB/effects observations.

# The runner is launched with BUNDLE_GEMFILE set by the verifier. Activate the
# Rails app's locked gems before loading default gems such as json; otherwise a
# newer default json gem can be activated first and conflict with the lockfile.
require "bundler/setup"
require "json"
require "optparse"
require "securerandom"
require "time"
require "digest"

options = {}
OptionParser.new do |parser|
  parser.banner = "Usage: ruby tools/extraction_equivalence_rails_runner.rb --app-root DIR --scenarios FILE --output FILE"
  parser.on("--app-root DIR", "Isolated Rails app root") { |value| options[:app_root] = File.expand_path(value) }
  parser.on("--scenarios FILE", "Scenario JSON path") { |value| options[:scenarios] = File.expand_path(value) }
  parser.on("--output FILE", "Output JSON path") { |value| options[:output] = File.expand_path(value) }
end.parse!
%i[app_root scenarios output].each do |key|
  abort "--#{key.to_s.tr('_', '-')} is required" unless options[key]
end

app_root = options.fetch(:app_root)
scenario_document = JSON.parse(File.binread(options.fetch(:scenarios)))
scenarios = scenario_document.fetch("scenarios")

$rf03_replay_effects = []
$rf03_app_root = File.realpath(app_root)

def rf03_target_app_caller?
  root = $rf03_app_root.to_s.tr("\\", "/")
  caller_locations(1, 8).any? do |location|
    path = location.path.to_s.tr("\\", "/")
    path.start_with?("#{root}/app/")
  end
end

module RF03TimeTrace
  def now(*, **)
    if rf03_target_app_caller?
      ($rf03_replay_effects ||= []) << { "kind" => "time_read", "operation" => "Time.now" }
    end
    Time.utc(2026, 1, 1, 0, 0, 0)
  end
end
Time.singleton_class.prepend(RF03TimeTrace)

module RF03RandomTrace
  def hex(length = 16, *)
    if rf03_target_app_caller?
      ($rf03_replay_effects ||= []) << { "kind" => "random_read", "operation" => "SecureRandom.hex" }
    end
    "a" * (length.to_i * 2)
  end
end
SecureRandom.singleton_class.prepend(RF03RandomTrace)

ENV["RAILS_ENV"] = "test"
Dir.chdir(app_root)
require File.join(app_root, "config", "environment")
Rails.logger = Logger.new(File::NULL)
require "rack/mock"
require "active_support/notifications"

# Rails initialization can prepend or replace singleton methods after the
# process-level tracers above were installed. Re-prepend them after boot so
# application Time.now and SecureRandom.hex calls remain observable.
Time.singleton_class.prepend(RF03TimeTrace)
SecureRandom.singleton_class.prepend(RF03RandomTrace)

ActiveRecord::Base.connection.active?

ActiveSupport::Notifications.subscribe("sql.active_record") do |_name, _start, _finish, _id, payload|
  sql = payload[:sql].to_s.strip.gsub(/\s+/, " ")
  next if sql.empty?
  next if payload[:name].to_s == "SCHEMA" || sql.upcase.start_with?("PRAGMA")
  next if payload[:cached]

  verb = sql.split(/\s+/).first.to_s.upcase
  kind = case verb
         when "BEGIN", "COMMIT", "ROLLBACK", "SAVEPOINT", "RELEASE" then "transaction"
         when "SELECT" then "db_read"
         else "db_write"
         end
  ($rf03_replay_effects ||= []) << {
    "kind" => kind,
    "operation" => "#{verb}:#{payload[:name]}",
    "sql_verb" => verb,
    "sql" => sql
  }
end

def reset_database!
  Employee.delete_all
  LeaveRequest.delete_all
  Employee.create!(id: 1, role: "member", department: "sales", annual_leave_total: 20, leave_used: 5)
  Employee.create!(id: 2, role: "manager", department: "sales", annual_leave_total: 20, leave_used: 0)
  Employee.create!(id: 3, role: "manager", department: "ops", annual_leave_total: 20, leave_used: 0)
  LeaveRequest.create!(id: 1, employee_id: 1, requested_days: 2, approved_by_id: 0, request_key: nil, status: "pending")
  LeaveRequest.create!(id: 2, employee_id: 1, requested_days: 2, approved_by_id: 2, request_key: "existing", status: "approved")
end

def snapshot_database
  {
    "employees" => Employee.order(:id).map(&:attributes),
    "leave_requests" => LeaveRequest.order(:id).map(&:attributes)
  }
end

def run_scenario(scenario)
  reset_database!
  $rf03_replay_effects.clear
  actor_hash = scenario["actor"]
  actor = if actor_hash
    Struct.new(:id, :role, :department).new(actor_hash.fetch("id"), actor_hash.fetch("role"), actor_hash.fetch("department"))
  end
  method_name = scenario.fetch("method").upcase
  path = scenario.fetch("path")
  params = scenario.fetch("params", {})
  env = if method_name == "GET"
    Rack::MockRequest.env_for(path, method: method_name, params: params)
  else
    Rack::MockRequest.env_for(
      path, method: method_name, input: JSON.generate(params),
      "CONTENT_TYPE" => "application/json"
    )
  end
  env["rf03.current_user"] = actor
  status = nil
  headers = nil
  body_text = ""
  exception = nil
  begin
    status, headers, response = Rails.application.call(env)
    chunks = []
    response.each { |chunk| chunks << chunk }
    body_text = chunks.join
    response.close if response.respond_to?(:close)
  rescue StandardError => error
    exception = { "class" => error.class.name, "message" => error.message }
  end
  observed_effects = $rf03_replay_effects.dup
  parsed_body = begin
    body_text.empty? ? {} : JSON.parse(body_text)
  rescue JSON::ParserError
    body_text
  end
  {
    "id" => scenario.fetch("id"),
    "method" => method_name,
    "path" => path,
    "params" => params,
    "actor" => actor_hash,
    "status" => status,
    "body" => parsed_body,
    "headers" => headers ? headers.to_h.select { |key, _| key.to_s.downcase == "content-type" } : {},
    "exception" => exception,
    "database" => snapshot_database,
    "effects" => observed_effects
  }
end

results = scenarios.map { |scenario| run_scenario(scenario) }
document = {
  "schema_version" => 1,
  "kind" => "rails_formal_extraction_equivalence_rails_replay",
  "ruby_version" => RUBY_VERSION,
  "rails_version" => Rails.version,
  "app_root_basename" => File.basename(app_root),
  "scenario_count" => results.length,
  "scenarios" => results
}
File.write(options.fetch(:output), JSON.pretty_generate(document) + "\n")
puts JSON.generate("status" => "completed", "scenario_count" => results.length)
