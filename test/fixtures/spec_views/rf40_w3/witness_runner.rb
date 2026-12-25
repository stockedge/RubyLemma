#!/usr/bin/env ruby
# frozen_string_literal: true

# RF40.W3 neutral Rails witness runner. It executes the checked-out neutral
# Rails consumer app in an isolated process using the Issue #198 NeutralRuntime
# shim (network denial, file-backed transactional store, ActionController API
# surface). It never talks to the network and writes only the requested output.
require "digest"
require "json"
require "socket"
require_relative "../../../../lib/rails_formal/neutral_runtime"

scenario_path = ARGV[0].to_s
output_path = ARGV[1].to_s
raise ArgumentError, "usage: witness_runner.rb SCENARIOS_JSON OUTPUT_JSON" if scenario_path.empty? || output_path.empty?

root = Dir.pwd
database_path = ENV.fetch("RF40_WITNESS_DB") { raise "RF40_WITNESS_DB is required" }
NeutralRuntime.install_network_denial!
NeutralRuntime.init_database!(database_path)

network_probe = begin
  TCPSocket.new("127.0.0.1", 9)
  { "attempted" => true, "blocked" => false, "error_class" => nil }
rescue NeutralRuntime::NetworkDisabledError => error
  { "attempted" => true, "blocked" => true, "error_class" => error.class.name }
end
NeutralRuntime::Network.reset_attempts!

NeutralRuntime.install_action_controller_shim!
APP_FILES = %w[
  app/models/application_record.rb
  app/models/approval_request.rb
  app/policies/approval_policy.rb
  app/services/approval_service.rb
  app/services/fee_service.rb
  app/controllers/application_controller.rb
  app/controllers/requests_controller.rb
].freeze
APP_FILES.each { |relative| require File.join(root, relative) }
ApplicationController.prepend(NeutralRuntime::InjectedCurrentUser)

scenario_document = JSON.parse(File.binread(scenario_path))
scenarios = Array(scenario_document.fetch("scenarios"))

def pending_tables
  {
    "approval_requests" => [
      {
        "id" => 100,
        "tenant_id" => 1,
        "requester_id" => 1,
        "status" => "pending",
        "used" => 0,
        "approved_by" => nil
      }
    ]
  }
end

def observe_scenario(scenario, database)
  id = scenario.fetch("id")
  operation = scenario.fetch("operation")
  input = scenario.fetch("input")
  tables = pending_tables
  database.reset!(tables)
  database.clear_effects!
  before = database.snapshot
  NeutralRuntime::Network.reset_attempts!
  controller = nil
  http_status = nil
  body = {}
  value = nil
  rescued = nil
  if operation == "approve"
    controller = RequestsController.new(params: input, current_user: nil)
    response = controller.dispatch(:approve)
    http_status = response.status
    body = NeutralRuntime.deep_stringify(response.body)
    value = response.status == 200
    rescued = controller.last_rescued_exception_class
  elsif operation == "fee_within_limit"
    value = FeeService.fee_within_limit?(input.fetch("amount"))
  else
    raise ArgumentError, "unknown witness operation: #{operation.inspect}"
  end
  after = database.snapshot
  {
    "id" => id,
    "operation" => operation,
    "input" => NeutralRuntime.deep_stringify(input),
    "executed" => true,
    "http_status" => http_status,
    "body" => body,
    "value" => value,
    "exception_class" => nil,
    "rescued_exception_class" => rescued,
    "network_attempted" => (NeutralRuntime::Network.attempts || 0).positive?,
    "db_delta" => NeutralRuntime.delta(before, after),
    "effects" => database.effects,
    "state" => after
  }
rescue StandardError => error
  after = begin
    database.snapshot
  rescue StandardError
    before || {}
  end
  {
    "id" => id,
    "operation" => operation,
    "input" => NeutralRuntime.deep_stringify(input),
    "executed" => true,
    "http_status" => http_status,
    "body" => body,
    "value" => value,
    "exception_class" => error.class.name,
    "rescued_exception_class" => controller && controller.last_rescued_exception_class,
    "network_attempted" => (NeutralRuntime::Network.attempts || 0).positive?,
    "db_delta" => NeutralRuntime.delta(before || after, after),
    "effects" => database.effects,
    "state" => after
  }
end

database = NeutralRuntime.database
observations = scenarios.map { |scenario| observe_scenario(scenario, database) }
output = {
  "schema_version" => 1,
  "kind" => "rails_formal_rf40_w3_witness_observations",
  "checkout_files" => APP_FILES.to_h do |relative|
    path = File.join(root, relative)
    [relative, Digest::SHA256.file(path).hexdigest]
  end,
  "runtime" => {
    "ruby_version" => RUBY_VERSION,
    "ruby_description" => RUBY_DESCRIPTION,
    "ruby_platform" => RUBY_PLATFORM,
    "network" => "ruby_socket_monkeypatch_plus_environment_deny",
    "database_engine" => "isolated_json_file_transactional_store",
    "network_probe" => network_probe,
    "network_attempts_after_probe" => NeutralRuntime::Network.attempts || 0
  },
  "scenarios" => observations
}
File.write(output_path, JSON.pretty_generate(output) + "\n")
