#!/usr/bin/env ruby
# frozen_string_literal: true

# Real Rails boundary observations for issue #15.
#
# The Lean target bridge covers the ordered create/approve fragment.  This
# probe observes the boundaries that are deliberately outside that fragment:
# before_action authentication, rescue_from response classification, input
# validation, association scoping/restrict, transaction rollback, savepoint
# rollback, and after_commit firing.  It is a finite live-Rails observation,
# not a proof over all callbacks.

require "fileutils"
require "tmpdir"

database_directory = Dir.mktmpdir("rails-effect-boundary-")
at_exit do
  begin
    ActiveRecord::Base.connection_handler.clear_all_connections! if defined?(ActiveRecord::Base)
  rescue StandardError
    nil
  end
  FileUtils.remove_entry(database_directory) if File.directory?(database_directory)
end
ENV["DATABASE_URL"] = "sqlite3:#{File.join(database_directory, 'boundary.sqlite3')}"
ENV["RAILS_ENV"] = "test"

require_relative "../config/boot"
require_relative "../config/environment"
require "json"
require "rack/mock"

Rails.application.routes.draw do
  post "/leave/requests", to: "rails_leave_requests#create"
  post "/leave/requests/:request_id/approve", to: "rails_leave_requests#approve"
end

def define_schema!
  ActiveRecord::Schema.verbose = false
  ActiveRecord::Schema.define do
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
    create_table :leave_audit_logs, force: true do |t|
      t.string :event, null: false
      t.integer :actor_id, null: false
      t.integer :employee_id, null: false
      t.integer :request_id
    end
  end
  EmployeeRecord.create!(id: 1, name: "Member", role_kind: "member", department: "eng",
                         tenure_months: 12, annual_leave_total: 4, leave_used: 0)
  EmployeeRecord.create!(id: 10, name: "Manager", role_kind: "manager", department: "eng",
                         tenure_months: 60, annual_leave_total: 20, leave_used: 0)
  EmployeeRecord.create!(id: 11, name: "Peer", role_kind: "member", department: "eng",
                         tenure_months: 24, annual_leave_total: 20, leave_used: 0)
end

def rack_call(method, path, params, actor)
  env = Rack::MockRequest.env_for(path, method: method, params: params)
  env["example.current_user"] = actor
  status, _headers, body = Rails.application.call(env)
  text = body.each.to_a.join
  body.close if body.respond_to?(:close)
  [status, text.empty? ? {} : JSON.parse(text)]
rescue StandardError => error
  [500, { "exception" => "#{error.class}: #{error.message}" }]
end

define_schema!
owner = EmployeeRecord.find(1)
manager = EmployeeRecord.find(10)

observations = []
record = lambda do |name, kind, expected, observed, passed, details = {}|
  observations << { "name" => name, "kind" => kind, "expected" => expected,
                    "observed" => observed, "status" => passed ? "passed" : "failed" }.merge(details)
end

# 1. before_action authentication.
before_rows = LeaveRequestRecord.count
status, body = rack_call("POST", "/leave/requests", { employee_id: 1, requested_days: 1, idempotency_key: "unauth" }, nil)
record.call("before_action_unauthorized", "callback", 401, { "status" => status, "body" => body },
            status == 401 && LeaveRequestRecord.count == before_rows,
            "source" => "before_action :authenticate_example_user!")

# 2. rescue_from ActiveRecord::RecordNotFound.
status, body = rack_call("POST", "/leave/requests/9999/approve", {}, manager)
record.call("rescue_from_record_not_found", "callback", 404, { "status" => status, "body" => body },
            status == 404, "source" => "rescue_from ActiveRecord::RecordNotFound")

# 3. Input validation (StrictNat) and idempotency key validation.
before_rows = LeaveRequestRecord.count
status, body = rack_call("POST", "/leave/requests", { employee_id: 1, requested_days: "not-a-number", idempotency_key: "bad" }, owner)
record.call("validation_requested_days", "validation", 400, { "status" => status, "body" => body },
            status == 400 && LeaveRequestRecord.count == before_rows,
            "source" => "StrictNat.parse")

status, body = rack_call("POST", "/leave/requests", { employee_id: 1, requested_days: 1, idempotency_key: "bad key!" }, owner)
record.call("validation_idempotency_key", "validation", 400, { "status" => status, "body" => body },
            status == 400 && LeaveRequestRecord.count == before_rows,
            "source" => "REQUEST_KEY_PATTERN")

# 4. Association scoping and dependent restrict.
status, body = rack_call("POST", "/leave/requests", { employee_id: 1, requested_days: 1, idempotency_key: "assoc" }, owner)
request = LeaveRequestRecord.find(body.fetch("request_id"))
owner_requests = owner.leave_request_records.pluck(:id)
peer = EmployeeRecord.find(11)
peer.leave_request_records.create!(requested_days: 1, request_key: "peer-key")
peer_requests = peer.leave_request_records.pluck(:id)
restrict_error = begin
  owner.destroy!
  nil
rescue StandardError => error
  error.class.name
end
record.call("association_scoping_and_restrict", "association",
            { "owner_only" => true, "employee_roundtrip" => true, "restrict_raises" => true },
            { "owner_requests" => owner_requests, "peer_requests" => peer_requests,
              "employee_roundtrip" => request.employee.id == owner.id,
              "restrict_error" => restrict_error },
            !owner_requests.empty? && (owner_requests & peer_requests).empty? &&
              request.employee.id == owner.id && restrict_error.to_s.include?("DeleteRestriction"),
            "source" => "has_many :leave_request_records, dependent: :restrict_with_exception")

# 5. Transaction rollback on an injected failure inside the transaction.
owner.update!(leave_used: 0)
status, body = rack_call("POST", "/leave/requests", { employee_id: 1, requested_days: 2, idempotency_key: "rollback" }, owner)
request = LeaveRequestRecord.find(body.fetch("request_id"))
owner.reload
used_before = owner.leave_used
audit_singleton = class << LeaveAuditRecord; self; end
audit_singleton.alias_method(:__boundary_original_create!, :create!)
audit_singleton.define_method(:create!) { |*_args, **_kwargs| raise "injected audit failure" }
begin
  status, body = rack_call("POST", "/leave/requests/#{request.id}/approve", {}, manager)
ensure
  audit_singleton.alias_method(:create!, :__boundary_original_create!)
end
owner.reload
request.reload
record.call("transaction_rollback_on_injected_failure", "transaction",
            { "used_unchanged" => true, "not_approved" => true, "response_5xx" => true },
            { "status" => status, "exception" => body["exception"], "used" => owner.leave_used,
              "approved_by_id" => request.approved_by_id, "audit_rows" => LeaveAuditRecord.count },
            status >= 500 && owner.leave_used == used_before && request.approved_by_id.nil?,
            "source" => "EmployeeRecord.transaction do ... end")

# 6. Savepoint rollback keeps the outer write.
events = []
saved = LeaveRequestRecord.create!(employee_id: 1, requested_days: 1, request_key: "outer-savepoint")
LeaveRequestRecord.transaction do
  LeaveRequestRecord.create!(employee_id: 1, requested_days: 1, request_key: "outer-commit")
  LeaveRequestRecord.transaction(requires_new: true) do
    LeaveRequestRecord.create!(employee_id: 1, requested_days: 1, request_key: "inner-rollback")
    raise ActiveRecord::Rollback
  end
end
keys = LeaveRequestRecord.where(request_key: %w[outer-commit inner-rollback]).pluck(:request_key).sort
record.call("savepoint_rollback_keeps_outer_write", "transaction",
            ["outer-commit"], keys,
            keys == ["outer-commit"],
            "source" => "transaction(requires_new: true) savepoint")

# 7. after_commit fires once on commit and not on rollback.
fired = []
LeaveRequestRecord.after_commit { fired << "leave_request" }
LeaveRequestRecord.transaction do
  LeaveRequestRecord.create!(employee_id: 1, requested_days: 1, request_key: "after-commit-rollback")
  raise ActiveRecord::Rollback
end
after_rollback = fired.dup
LeaveRequestRecord.transaction do
  LeaveRequestRecord.create!(employee_id: 1, requested_days: 1, request_key: "after-commit-success")
end
after_commit = fired.dup
record.call("after_commit_commit_only", "transaction",
            { "rollback" => [], "commit" => ["leave_request"] },
            { "after_rollback" => after_rollback, "after_commit" => after_commit },
            after_rollback.empty? && after_commit == ["leave_request"],
            "source" => "after_commit on outermost commit")

# 8. Observe enqueueing on a private in-memory adapter. The strict Lean
# transaction handler must reject this effect, even when Rails can enqueue it.
require "active_job"
require "active_job/queue_adapters/test_adapter"
class BoundaryProbeJob < ActiveJob::Base
  self.queue_adapter = ActiveJob::QueueAdapters::TestAdapter.new
  queue_as :boundary_probe

  def perform(*)
    raise "the boundary probe must never dispatch a worker"
  end
end
adapter = BoundaryProbeJob.queue_adapter
before_jobs = adapter.enqueued_jobs.size
job = BoundaryProbeJob.perform_later("neutral-event", 7)
payload = adapter.enqueued_jobs.first
actual = {
  "before" => before_jobs, "after" => adapter.enqueued_jobs.size,
  "queue" => payload&.fetch(:queue), "arguments" => payload&.fetch(:args),
  "job_class" => payload&.fetch(:job)&.name, "performed" => adapter.performed_jobs.size,
  "successfully_enqueued" => job && job.successfully_enqueued?
}
expected = {
  "before" => 0, "after" => 1, "queue" => "boundary_probe", "arguments" => ["neutral-event", 7],
  "job_class" => "BoundaryProbeJob", "performed" => 0, "successfully_enqueued" => true
}
record.call("job_enqueue_unmodeled", "job",
            expected, actual, actual.eql?(expected),
            "source" => "ActiveJob::QueueAdapters::TestAdapter",
            "classification" => "unmodeled_fail_closed")

by_kind = observations.group_by { |observation| observation.fetch("kind") }
status = observations.all? { |observation| observation.fetch("status") == "passed" } ? "passed" : "failed"
puts JSON.generate(
  "schema_version" => 1,
  "kind" => "rails_formal_effect_boundary_probe",
  "provenance" => "live_rails_sqlite",
  "status" => status,
  "observations" => observations,
  "kinds" => by_kind.transform_values { |rows| rows.map { |row| row.fetch("name") } },
  "limitations" => [
    "These are finite observations of rails_example, not a proof over arbitrary callbacks or Rails versions.",
    "Model validation callbacks are still unmodeled; only the explicit controller checks and DB constraints are observed.",
    "Only in-memory Active Job enqueueing is exercised. Worker execution and production queue behavior remain unmodeled."
  ]
)
exit(status == "passed" ? 0 : 1)
