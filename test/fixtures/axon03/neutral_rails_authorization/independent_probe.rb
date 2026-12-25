#!/usr/bin/env ruby
# frozen_string_literal: true

# Independent JSON observation probe for the AXON-03 neutral Rails
# authorization fixture. It executes the fixed expectation cases and emits raw
# observations; it never decides pass/fail from the implementation alone.
require "json"
require_relative "app/services/tenant_authorization_service"

expectations_path = File.expand_path("expectations.json", __dir__)
document = JSON.parse(File.read(expectations_path, encoding: "utf-8"))

observations = document.fetch("cases").map do |row|
  input = row.fetch("input")
  store = Axon03Neutral::DecisionStore.new
  result = Axon03Neutral::TenantAuthorizationService.call(
    role: input.fetch("role"),
    actor_tenant_id: input.fetch("actor_tenant_id"),
    resource_tenant_id: input.fetch("resource_tenant_id"),
    store: store
  )
  {
    "id" => row.fetch("id"),
    "input" => input,
    "observed" => {
      "allowed" => result.fetch("allowed"),
      "db_writes" => store.writes.length
    }
  }
end

puts JSON.generate(
  "kind" => "axon03_independent_probe",
  "expectation_id" => document.fetch("id"),
  "expectation_version" => document.fetch("version"),
  "observations" => observations
)
