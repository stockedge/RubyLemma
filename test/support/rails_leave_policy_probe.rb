# frozen_string_literal: true

# Test-only adapter that executes a policy decision through the real Rails
# application and a real relational database. It is intentionally narrow:
# the leave-approval workflow is a neutral OSS fixture, and every scenario is
# executed inside a rollback transaction. The output records the isolation and
# the observed state so a caller cannot mistake a model for an execution.
#
# Input JSON:
#   { "scenarios": [ { "id", "action", "actor_role", "same_department",
#                      "same_actor", "requested_days", "annual_leave_total",
#                      "leave_used" } ] }
# Output JSON on stdout:
#   { "status": "ok", "isolation": {...}, "database": {...}, "scenarios": [...] }

require "json"

ENV["RAILS_ENV"] = "test"
ENV["RAILS_EXAMPLE_EXTERNAL_SCHEMA"] = "1"
require_relative "../../rails_example/config/environment"
require "rack/mock"

Rails.logger = Logger.new(File::NULL)
ActiveRecord::Base.logger = nil
ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:", pool: 1)

Rails.application.routes.draw do
  post "/leave/requests", to: "rails_leave_requests#create"
  post "/leave/requests/:request_id/approve", to: "rails_leave_requests#approve"
end

ActiveRecord::Schema.verbose = false
ActiveRecord::Schema.define do
  create_table :employees, force: true do |t|
    t.string :name, null: false
    t.string :role_kind, null: false
    t.string :department, null: false
    t.integer :tenure_months, null: false
    t.integer :annual_leave_total, null: false
    t.integer :leave_used, null: false, default: 0
  end
  create_table :leave_requests, force: true do |t|
    t.references :employee, null: false
    t.integer :requested_days, null: false
    t.string :request_key
    t.integer :approved_by_id
    t.integer :remaining_after
    t.integer :leave_used_after
  end
  add_index :leave_requests, %i[employee_id request_key], unique: true,
            where: "request_key IS NOT NULL", name: "idx_leave_requests_idempotency"
  create_table :leave_audit_logs, force: true do |t|
    t.string :event, null: false
    t.integer :actor_id, null: false
    t.integer :employee_id, null: false
    t.integer :request_id
    t.string :detail
  end
end

module RailsLeavePolicyProbe
  ROLES = %w[admin manager member].freeze
  module_function

  def request(method, path, params, actor)
    env = Rack::MockRequest.env_for(path, method: method, params: params)
    env["example.current_user"] = actor
    status, _headers, body = Rails.application.call(env)
    payload = body.each.to_a.join
    [status, payload.empty? ? {} : JSON.parse(payload)]
  ensure
    body.close if body.respond_to?(:close)
  end

  def seed(scenario)
    owner = EmployeeRecord.create!(
      id: 1, name: "Owner", role_kind: "member", department: "eng", tenure_months: 12,
      annual_leave_total: scenario.fetch("annual_leave_total", 10), leave_used: scenario.fetch("leave_used", 0)
    )
    if scenario.fetch("same_actor", false)
      owner.update!(role_kind: scenario.fetch("actor_role", "member"),
                    department: scenario.fetch("same_department", true) ? "eng" : "sales")
      actor = owner
    else
      actor = EmployeeRecord.create!(
        id: 10, name: "Actor", role_kind: scenario.fetch("actor_role", "member"),
        department: scenario.fetch("same_department", true) ? "eng" : "sales",
        tenure_months: 36, annual_leave_total: 20, leave_used: 0
      )
    end
    request_record = if scenario.fetch("request_exists", true)
      LeaveRequestRecord.create!(
        id: 1, employee_id: owner.id, requested_days: scenario.fetch("requested_days", 2),
        approved_by_id: scenario.fetch("request_approved", false) ? 10 : nil
      )
    end
    [owner, actor, request_record]
  end

  def execute(scenario)
    observation = nil
    ActiveRecord::Base.transaction(requires_new: true) do
      owner, actor, request_record = seed(scenario)
      raise "cache clear failed" if Rails.cache.clear == false
      action = scenario.fetch("action", "approve")
      status, body = case action
                     when "approve"
                       request("POST", "/leave/requests/#{request_record.id}/approve", {}, actor)
                     when "create"
                       request("POST", "/leave/requests",
                               { employee_id: owner.id, requested_days: scenario.fetch("requested_days", 2),
                                 idempotency_key: scenario.fetch("idempotency_key", "probe-#{scenario.fetch('id')}") }, actor)
                     else
                       raise ArgumentError, "unknown action #{action.inspect}"
                     end
      observation = {
        "id" => scenario.fetch("id"),
        "action" => action,
        "http_status" => status,
        "body" => body,
        "actor_role" => actor.role_kind,
        "same_department" => actor.department == owner.department,
        "same_actor" => actor.id == owner.id,
        "requested_days" => scenario.fetch("requested_days", 2),
        "annual_leave_total" => owner.annual_leave_total,
        "leave_used_before" => scenario.fetch("leave_used", 0),
        "leave_used_after" => EmployeeRecord.find(owner.id).leave_used,
        "approved" => action == "approve" && status == 200,
        "denied" => status == 403,
        "allowed" => [200, 201].include?(status),
        "request_created" => action == "create" ? status == 201 : true,
        "variables" => {
          "actor_role" => actor.role_kind,
          "same_department" => (actor.department == owner.department).to_s,
          "same_actor" => (actor.id == owner.id).to_s,
          "allowed" => [200, 201].include?(status).to_s,
          "requested_days" => scenario.fetch("requested_days", 2).to_s,
          "leave_used" => EmployeeRecord.find(owner.id).leave_used.to_s,
          "annual_leave_total" => owner.annual_leave_total.to_s
        }
      }
      raise ActiveRecord::Rollback
    end
    observation
  end

  def run(input)
    scenarios = Array(input.fetch("scenarios"))
    observations = scenarios.map do |scenario|
      begin
        execute(scenario)
      rescue StandardError => error
        { "id" => scenario["id"], "status" => "error", "error" => "#{error.class}: #{error.message}" }
      end
    end
    complete = observations.any? && observations.none? { |row| row["status"] == "error" }
    {
      "status" => complete ? "ok" : "partial",
      "kind" => "rails_formal_real_leave_policy_execution",
      "database" => { "adapter" => ActiveRecord::Base.connection.adapter_name, "database" => ":memory:", "engine" => "SQLite" },
      "isolation" => { "database" => "transaction_rollback", "cache" => complete ? "cleared" : "unconfirmed",
                       "validity" => complete ? "valid" : "invalid",
                       "note" => "Each scenario runs in its own transaction and is rolled back; schema is recreated at process start." },
      "scenarios" => observations
    }
  end
end

input = JSON.parse(File.read(ARGV.fetch(0)))
puts JSON.generate(RailsLeavePolicyProbe.run(input))
