# frozen_string_literal: true

require "json"
require "minitest/autorun"
require_relative "app/services/tenant_authorization_service"

# Independent expectation test for the AXON-03 neutral Rails authorization
# fixture. Expected results come only from expectations.json, which was fixed
# before the specification artifact was authored.
class Axon03IndependentExpectationTest < Minitest::Test
  EXPECTATIONS_PATH = File.expand_path("expectations.json", __dir__)
  EXPECTATIONS = JSON.parse(File.read(EXPECTATIONS_PATH, encoding: "utf-8")).fetch("cases")

  def self.case_method_name(case_id)
    "test_case_#{case_id}"
  end

  EXPECTATIONS.each do |row|
    define_method("test_case_#{row.fetch('id')}") do
      input = row.fetch("input")
      store = Axon03Neutral::DecisionStore.new
      result = Axon03Neutral::TenantAuthorizationService.call(
        role: input.fetch("role"),
        actor_tenant_id: input.fetch("actor_tenant_id"),
        resource_tenant_id: input.fetch("resource_tenant_id"),
        store: store
      )
      observed = {
        "allowed" => result.fetch("allowed"),
        "db_writes" => store.writes.length
      }
      assert_equal row.fetch("expected"), observed,
                   "case=#{row.fetch('id')} input=#{JSON.generate(input)}"
    end
  end
end
