# frozen_string_literal: true

# Replays a Quint/RSpec operation sequence through the real Rails router,
# ActiveRecord models, and RailsLeaveRequestsController.
require "fileutils"
require "tmpdir"

replay_database_directory = Dir.mktmpdir("rails-formal-replay-db-")
at_exit do
  begin
    ActiveRecord::Base.connection_handler.clear_all_connections! if defined?(ActiveRecord::Base)
  rescue StandardError
    # Cleanup must not mask the replay result.
  end
  FileUtils.remove_entry(replay_database_directory) if File.directory?(replay_database_directory)
end
ENV["DATABASE_URL"] = "sqlite3:#{File.join(replay_database_directory, 'replay.sqlite3')}"

require_relative "../config/boot"
require "json"
require "rack/mock"
require "action_controller"
require "active_record"

ENV["RAILS_ENV"] = "test"
require_relative "../config/environment"
require_relative "../app/effects/leave_effects"

args = {}
ARGV.each_slice(2) { |key, value| args[key] = value }
actions = JSON.parse(args.fetch("--actions"))
total = Integer(args.fetch("--total"))
raise "actions must be a JSON array" unless actions.is_a?(Array)

Rails.application.routes.draw do
  post "/leave/requests", to: "rails_leave_requests#create"
  post "/leave/requests/:request_id/approve", to: "rails_leave_requests#approve"
end

ActiveRecord::Schema.verbose = false
ActiveRecord::Schema.define do
  # Drop dependent tables before their parent so the replay can run against a
  # database initialized by the request/RSpec tests without violating FKs.
  drop_table :leave_audit_logs, if_exists: true
  drop_table :leave_requests, if_exists: true
  drop_table :employees, if_exists: true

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

owner = EmployeeRecord.create!(id: 1, name: "Member", role_kind: "member", department: "eng",
                               tenure_months: 12, annual_leave_total: total, leave_used: 0)
manager = EmployeeRecord.create!(id: 10, name: "Manager", role_kind: "manager", department: "eng",
                                 tenure_months: 60, annual_leave_total: 20, leave_used: 0)
peer = EmployeeRecord.create!(id: 11, name: "Peer", role_kind: "member", department: "eng",
                              tenure_months: 24, annual_leave_total: 20, leave_used: 0)
actors = { 1 => owner, 10 => manager, 11 => peer }
requests = {}
created_by_key = {}
used = 0
last_status = nil
request_days = actions.find do |item|
  item["type"] == "approve" || item["type"] == "create_request"
end&.fetch("days", 1)
raise "scenario has no request operation" unless request_days
runtime_observations = []

observe_runtime = lambda do |operation, status, effects|
  owner.reload
  rows = LeaveRequestRecord.order(:id).map do |row|
    { id: row.id, employee_id: row.employee_id, requested_days: row.requested_days,
      request_key: row.request_key, approved_by_id: row.approved_by_id }
  end
  audit_events = LeaveAuditRecord.order(:id).pluck(:event)
  runtime_observations << {
    operation: operation, status: status, used: owner.leave_used,
    request_rows: rows,
    approved_request_ids: rows.filter_map { |row| row[:id] if row[:approved_by_id] },
    audit_events: audit_events, effects: effects,
    transaction_open: ActiveRecord::Base.connection.open_transactions.positive?
  }
end

def rails_call(method, path, params, actor)
  response, effects = LeaveEffects.subscribe do
    env = Rack::MockRequest.env_for(path, method: method, params: params)
    env["example.current_user"] = actor
    status, _headers, body = Rails.application.call(env)
    body_text = body.each.to_a.join
    [status, body_text.empty? ? {} : JSON.parse(body_text), body]
  end
  status, parsed_body, body = response
  [status, parsed_body, effects.map(&:kind)]
ensure
  body.close if body.respond_to?(:close)
end

actions.each_with_index do |action, index|
  case action.fetch("type")
  when "fixture_request"
    request_id = Integer(action.fetch("request_id"))
    key = "fixture-#{request_id}"
    status, body, effects = rails_call("POST", "/leave/requests",
      { employee_id: owner.id, requested_days: Integer(action.fetch("days", request_days)),
        idempotency_key: key }, owner)
    raise "fixture request creation failed: #{status} #{body}" unless status == 201
    if action.key?("expected_effects") && effects != action.fetch("expected_effects")
      raise "fixture #{request_id} effect trace differs: expected #{action.fetch('expected_effects').inspect}, got #{effects.inspect}"
    end
    requests[request_id] = LeaveRequestRecord.find(body.fetch("request_id"))
    observe_runtime.call("fixture_request", status, effects)
    puts JSON.generate(step: index + 1, operation: "fixture_request", status: status,
                       used: owner.reload.leave_used, request_id: request_id, effects: effects)
    next
  when "create_request"
    actor = actors.fetch(Integer(action.fetch("actor_id")))
    employee_id = Integer(action.fetch("employee_id"))
    request_id = Integer(action.fetch("request_id"))
    key = action.fetch("idempotency_key")
    status, body, effects = rails_call("POST", "/leave/requests",
                              { employee_id: employee_id, requested_days: Integer(action.fetch("days", request_days)),
                                idempotency_key: key }, actor)
    if created_by_key.key?(key)
      raise "Rails idempotent create returned a different request" unless body.fetch("request_id") == created_by_key.fetch(key)
    elsif status == 201
      created_by_key[key] = body.fetch("request_id")
    end
    requests[request_id] = LeaveRequestRecord.find(body.fetch("request_id")) if body["request_id"]
    used = owner.reload.leave_used
    last_status = status
    if action.key?("expected_effects") && effects != action.fetch("expected_effects")
      raise "step #{index + 1}: Rails effect trace differs: expected #{action.fetch('expected_effects').inspect}, got #{effects.inspect}"
    end
    puts JSON.generate(step: index + 1, operation: "create_request", status: status, used: used,
                       request_id: body["request_id"], effects: effects)
    observe_runtime.call("create_request", status, effects)
  when "approve"
    actor_id = Integer(action.fetch("actor_id"))
    request_id = Integer(action.fetch("request_id"))
    actor = actors.fetch(actor_id)
    request = requests[request_id]
    unless request
      request = owner.leave_request_records.create!(requested_days: Integer(action.fetch("days", request_days)))
      requests[request_id] = request
    end
    status, body, effects = rails_call("POST", "/leave/requests/#{request.id}/approve", {}, actor)
    used = owner.reload.leave_used
    last_status = status
    if action.key?("expected_status") && status != Integer(action.fetch("expected_status"))
      raise "step #{index + 1}: expected status #{action.fetch('expected_status')}, got #{status}"
    end
    if action.key?("expected_used") && used != Integer(action.fetch("expected_used"))
      raise "step #{index + 1}: expected used #{action.fetch('expected_used')}, got #{used}"
    end
    if action.key?("expected_effects") && effects != action.fetch("expected_effects")
      raise "step #{index + 1}: Rails effect trace differs: expected #{action.fetch('expected_effects').inspect}, got #{effects.inspect}"
    end
    raise "step #{index + 1}: used exceeds annual leave total" if used > total
    puts JSON.generate(step: index + 1, operation: "approve", status: status, used: used,
                       request_id: request_id, replayed: body["replayed"] == true, effects: effects)
    observe_runtime.call("approve", status, effects)
  else
    raise "unsupported Rails replay action: #{action.fetch('type')}"
  end
  if action.key?("expected_status") && last_status != Integer(action.fetch("expected_status"))
    raise "step #{index + 1}: expected status #{action.fetch('expected_status')}, got #{last_status}"
  end
  if action.key?("expected_used") && used != Integer(action.fetch("expected_used"))
    raise "step #{index + 1}: expected used #{action.fetch('expected_used')}, got #{used}"
  end
end

puts JSON.generate(result: "rails_replayed", steps: actions.length, last_status: last_status, used: used,
                   audit_events: LeaveAuditRecord.order(:id).pluck(:event),
                   runtime_observations: runtime_observations)
