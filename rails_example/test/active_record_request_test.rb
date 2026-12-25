# frozen_string_literal: true

require "json"
require "rack/mock"
require "action_controller"
require "active_record"

ENV["RAILS_ENV"] = "test"
ENV["RAILS_EXAMPLE_EXTERNAL_SCHEMA"] = "1"
require_relative "../config/environment"
require_relative "../app/effects/leave_effects"

ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:", pool: 1)
Rails.application.env_config["action_dispatch.show_exceptions"] = :none

Rails.application.routes.draw do
  post "/leave/requests", to: "rails_leave_requests#create"
  post "/leave/requests/:request_id/approve", to: "rails_leave_requests#approve"
end

module RailsExampleRequest
  def self.call(method, path, params, user, json: false)
    env = if json
      Rack::MockRequest.env_for(path, method: method, input: JSON.generate(params),
                                "CONTENT_TYPE" => "application/json")
    else
      Rack::MockRequest.env_for(path, method: method, params: params)
    end
    env["example.current_user"] = user
    status, _headers, body = Rails.application.call(env)
    payload = body.each.to_a.join
    [status, payload.empty? ? {} : JSON.parse(payload)]
  ensure
    body.close if body.respond_to?(:close)
  end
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
  add_index :leave_requests, [:employee_id, :request_key], unique: true,
            where: "request_key IS NOT NULL", name: "idx_leave_requests_idempotency"
  create_table :leave_audit_logs, force: true do |t|
    t.string :event, null: false
    t.integer :actor_id, null: false
    t.integer :employee_id, null: false
    t.integer :request_id
    t.string :detail
  end
end

member = EmployeeRecord.create!(name: "Member", role_kind: "member", department: "eng", tenure_months: 12,
                                annual_leave_total: 4, leave_used: 0)
_, effects = LeaveEffects.subscribe do
  EmployeeRecord.find(member.id)
  LeaveRequestRecord.create!(employee_id: member.id, requested_days: 1)
end
raise "effect capture did not observe supported SQL" unless effects.any? && effects.all? { |event| LeaveEffects::EFFECTS.include?(event.kind) }
manager = EmployeeRecord.create!(name: "Manager", role_kind: "manager", department: "  ENG\u3000",
                                 tenure_months: 60, annual_leave_total: 20, leave_used: 0)
unless manager.to_verified_role == Authorization::Role::Manager.new("eng")
  raise "ActiveRecord manager role did not use the Lean department normalization boundary"
end
foreign_manager = EmployeeRecord.create!(name: "Foreign manager", role_kind: "manager", department: "finance",
                                         tenure_months: 60, annual_leave_total: 20, leave_used: 0)
member_user = member

status, = RailsExampleRequest.call("POST", "/leave/requests", { employee_id: member.id, requested_days: 1 }, nil)
raise "unauthenticated Rails request was not rejected" unless status == 401

["+#{member.id}", "#{member.id}_0", "1000000000001"].each do |invalid_id|
  status, = RailsExampleRequest.call(
    "POST", "/leave/requests", { employee_id: invalid_id, requested_days: 1 }, member_user
  )
  raise "invalid employee_id was not hidden as not found: #{invalid_id.inspect}" unless status == 404
  status, = RailsExampleRequest.call("POST", "/leave/requests/#{invalid_id}/approve", {}, manager)
  raise "invalid request_id was not hidden as not found: #{invalid_id.inspect}" unless status == 404
end

["+1", "1_0", "1000000000001"].each do |invalid_days|
  status, body = RailsExampleRequest.call(
    "POST", "/leave/requests", { employee_id: member.id, requested_days: invalid_days }, member_user
  )
  raise "invalid requested_days was accepted: #{invalid_days.inspect}" unless status == 400 && body["error"] == "invalid requested_days"
end
status, rejected = RailsExampleRequest.call(
  "POST", "/leave/requests", { employee_id: member.id, requested_days: "1000000000000" }, member_user
)
raise "NAT_MAX should parse before balance rejection: #{status} #{rejected}" unless status == 422 && rejected["status"] == "rejected"

[[], {}, 12].each do |invalid_key|
  status, body = RailsExampleRequest.call(
    "POST", "/leave/requests", { employee_id: member.id, requested_days: 1,
                                    idempotency_key: invalid_key }, member_user, json: true
  )
  unless status == 400 && body["error"] == "invalid idempotency key"
    raise "non-string idempotency key was not rejected as bad input: #{invalid_key.inspect}: #{status} #{body}"
  end
end

request_count = LeaveRequestRecord.count
response, effects = LeaveEffects.subscribe do
  RailsExampleRequest.call(
    "POST", "/leave/requests", { employee_id: member.id, requested_days: 5 }, member_user
  )
end
status, rejected = response
raise "over-balance create should be rejected: #{status} #{rejected}" unless status == 422 && rejected["status"] == "rejected"
unless effects.map(&:kind) == RailsEffectContract.trace("create_reject_without_key")
  raise "rejected create effect trace mismatch: #{effects.map(&:kind).inspect}"
end
raise "rejected create persisted a request row" unless LeaveRequestRecord.count == request_count

status, created = RailsExampleRequest.call("POST", "/leave/requests", { employee_id: member.id, requested_days: 2,
                                                                          idempotency_key: "retry-1" }, member_user)
raise "create response mismatch: #{status} #{created}" unless status == 201 && created["status"] == "pending"
status, retry_body = RailsExampleRequest.call("POST", "/leave/requests", { employee_id: member.id, requested_days: 2,
                                                                            idempotency_key: "retry-1" }, member_user)
raise "idempotency replay mismatch: #{status} #{retry_body}" unless status == 200 && retry_body["request_id"] == created["request_id"]

# Force an exception after the controller has updated both business rows and
# inserted the audit row. ActiveRecord must roll back all three writes.
rollback_request = LeaveRequestRecord.create!(employee_id: member.id, requested_days: 1)
before_rollback_audits = LeaveAuditRecord.count
observed_rollback_events = []
Thread.current[:force_rollback_after_audit_insert] = true
fail_after_audit_insert = Module.new do
  define_method(:create!) do |*args, **kwargs|
    inserted_audit_record = super(*args, **kwargs)
    if Thread.current[:force_rollback_after_audit_insert]
      raise "forced failure after audit insert"
    end

    inserted_audit_record
  end
end
LeaveAuditRecord.singleton_class.prepend(fail_after_audit_insert)
response_status = nil
raised_failure = false
rollback_observer = lambda do |_name, _started, _finished, _id, payload|
  next if payload[:name].to_s == "SCHEMA"

  classified = LeaveEffects.classify(payload.fetch(:sql, ""))
  observed_rollback_events << classified[0] if classified
end
begin
  ActiveSupport::Notifications.subscribed(rollback_observer, "sql.active_record") do
    response_status, = RailsExampleRequest.call(
      "POST", "/leave/requests/#{rollback_request.id}/approve", {}, manager
    )
  end
rescue RuntimeError => error
  raise unless error.message == "forced failure after audit insert"

  raised_failure = true
ensure
  Thread.current[:force_rollback_after_audit_insert] = false
end
unless raised_failure || response_status.to_i >= 500
  raise "injected in-transaction failure unexpectedly succeeded: #{response_status}"
end
raise "failed approval did not restore employee usage" unless member.reload.leave_used.zero?
raise "failed approval changed request state" unless rollback_request.reload.approved_by_id.nil?
raise "failed approval retained its audit row" unless LeaveAuditRecord.count == before_rollback_audits
expected_rollback_events = %w[
  request_read employee_read transaction_begin employee_read request_read employee_update request_update audit_insert
  transaction_rollback
]
unless observed_rollback_events == expected_rollback_events
  raise "rollback trace mismatch: expected #{expected_rollback_events.inspect}, got #{observed_rollback_events.inspect}"
end
if (trace_path = ENV["RAILS_ROLLBACK_TRACE_PATH"])
  File.write(trace_path, JSON.generate(observed_rollback_events))
end

status, = RailsExampleRequest.call("POST", "/leave/requests/#{created.fetch('request_id')}/approve", {}, member_user)
raise "owner self-approval was not forbidden" unless status == 403
status, = RailsExampleRequest.call("POST", "/leave/requests/#{created.fetch('request_id')}/approve", {}, foreign_manager)
raise "cross-department approval was not forbidden" unless status == 403
status, approved = RailsExampleRequest.call("POST", "/leave/requests/#{created.fetch('request_id')}/approve", {}, manager)
raise "approval mismatch: #{status} #{approved}" unless status == 200 && approved["leave_used"] == 2
status, replayed = RailsExampleRequest.call("POST", "/leave/requests/#{created.fetch('request_id')}/approve", {}, manager)
raise "approval retry mismatch: #{status} #{replayed}" unless status == 200 && replayed["replayed"] && member.reload.leave_used == 2
raise "audit trail mismatch" unless LeaveAuditRecord.where(event: "leave_approved").count == 1

puts "ACTIVE RECORD RAILS REQUEST TESTS PASSED (create, idempotent retry, approve, replay)."
