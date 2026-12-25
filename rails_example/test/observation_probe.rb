#!/usr/bin/env ruby
# frozen_string_literal: true

# Issue #14 real observation/soundness probe.
#
# This boots the real rails_example application on a temporary SQLite database
# and performs the same create+approve workflow twice:
#
#   * unobserved: no instrumentation, no SQL notification subscriber;
#   * observed:   RuntimeObservationExtractor wraps the controller call and an
#                 ActiveSupport::Notifications subscriber records SQL events.
#
# The probe compares business effects, HTTP statuses, leave_used, request rows,
# and the expected denominator.  It then repeats the observed run to establish
# reproducibility, runs the same workflow through EvaluationIsolationHarness
# with a cleared cache, memoization table, and reset database, and finally
# executes an ID-anonymization mapping check over the real rows.
#
# The output is JSON consumed by test/rails_formal_test.rb; it is evidence for
# this finite workflow only, not a proof against every hidden observer.

require "fileutils"
require "tmpdir"

replay_database_directory = Dir.mktmpdir("rails-observation-probe-")
at_exit do
  begin
    ActiveRecord::Base.connection_handler.clear_all_connections! if defined?(ActiveRecord::Base)
  rescue StandardError
    nil
  end
  FileUtils.remove_entry(replay_database_directory) if File.directory?(replay_database_directory)
end
ENV["DATABASE_URL"] = "sqlite3:#{File.join(replay_database_directory, 'observation.sqlite3')}"
ENV["RAILS_ENV"] = "test"

require_relative "../config/boot"
require_relative "../config/environment"
require "json"
require "rack/mock"
require "active_support/cache"
require_relative "../../lib/rails_formal/semantic_preservation"
require_relative "../../lib/rails_formal/evidence_audit"

def define_schema!(total)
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
    add_index :leave_requests, %i[employee_id request_key], unique: true,
              where: "request_key IS NOT NULL", name: "idx_observation_idempotency"
    create_table :leave_audit_logs, force: true do |t|
      t.string :event, null: false
      t.integer :actor_id, null: false
      t.integer :employee_id, null: false
      t.integer :request_id
      t.string :detail
    end
  end
  EmployeeRecord.create!(id: 1, name: "Member", role_kind: "member", department: "eng",
                         tenure_months: 12, annual_leave_total: total, leave_used: 0)
  EmployeeRecord.create!(id: 10, name: "Manager", role_kind: "manager", department: "eng",
                         tenure_months: 60, annual_leave_total: 20, leave_used: 0)
  EmployeeRecord.create!(id: 11, name: "Peer", role_kind: "member", department: "eng",
                         tenure_months: 24, annual_leave_total: 20, leave_used: 0)
end

TOTAL = 4
RAILS_ACTIONS = %w[create approve].freeze

Rails.application.routes.draw do
  post "/leave/requests", to: "rails_leave_requests#create"
  post "/leave/requests/:request_id/approve", to: "rails_leave_requests#approve"
end

def reset_application!(total = TOTAL)
  ActiveRecord::Base.connection_handler.clear_all_connections!
  define_schema!(total)
end

def projection
  owner = EmployeeRecord.find(1)
  rows = LeaveRequestRecord.order(:id).map do |row|
    { "id" => row.id, "employee_id" => row.employee_id, "requested_days" => row.requested_days,
      "request_key" => row.request_key, "approved_by_id" => row.approved_by_id }
  end
  {
    "used" => owner.leave_used,
    "total" => owner.annual_leave_total,
    "requests" => rows,
    "approved_request_ids" => rows.filter_map { |row| row["id"] if row["approved_by_id"] },
    "audit_events" => LeaveAuditRecord.order(:id).pluck(:event)
  }
end

class ObservedWorkflow
  attr_reader :last_result

  def initialize(total:)
    @total = total
    @request_id = nil
  end

  def perform(action)
    actor_id = action == "approve" ? 10 : 1
    actor = EmployeeRecord.find(actor_id)
    response, effects = LeaveEffects.subscribe do
      path = @request_id ? "/leave/requests/#{@request_id}/approve" : "/leave/requests"
      params = if @request_id
        {}
      else
        { employee_id: 1, requested_days: 1, idempotency_key: "observation-key" }
      end
      env = Rack::MockRequest.env_for(path, method: "POST", params: params)
      env["example.current_user"] = actor
      status, _headers, body = Rails.application.call(env)
      body_text = body.each.to_a.join
      parsed = body_text.empty? ? {} : JSON.parse(body_text)
      body.close if body.respond_to?(:close)
      @request_id ||= parsed["request_id"]
      [status, parsed]
    end
    @last_result = { "action" => action, "status" => response[0], "body" => response[1],
                     "effects" => effects.map(&:kind) }
  end

  def result
    @last_result
  end
end

def run_workflow(observed:, actions: RAILS_ACTIONS, extractor: nil)
  reset_application!
  initial_state = projection
  workflow = ObservedWorkflow.new(total: TOTAL)
  results = []
  sql_events = []
  actions.each do |action|
    work = proc { workflow.perform(action) }
    if observed && extractor
      ActiveSupport::Notifications.subscribed(sql_recorder(sql_events), "sql.active_record") do
        extractor.observe_method(workflow, :perform, operation_name: "workflow.#{action}") { work.call }
      end
    else
      work.call
    end
    results << workflow.result.merge("used" => EmployeeRecord.find(1).leave_used)
  end
  {
    "pre_state" => initial_state,
    "sql_events" => sql_events,
    "results" => results,
    "events" => results.flat_map { |row| row.fetch("effects") },
    "state" => projection
  }
end

def sql_recorder(events)
  owner = Thread.current
  proc do |_name, _started, _finished, _id, payload|
    next unless Thread.current.equal?(owner)
    sql = payload[:sql].to_s
    next if payload[:name].to_s.include?("SCHEMA")
    next if sql.match?(/\A(?:PRAGMA|SELECT sqlite_version|DROP|CREATE|BEGIN|COMMIT|ROLLBACK)/i)
    next if sql.include?("ar_internal_metadata")

    events << {
      "phase" => "in_flight", "event" => "sql.active_record",
      "statement_name" => payload[:name].to_s,
      "sql_shape" => sql.gsub(/\d+/, "N").gsub(/'[^']*'/, "'S'").split(/\s+/).first(6).join(" ")
    }
  end
end

# 1. Paired unobserved / observed runs with the real extractor.
unobserved = run_workflow(observed: false)
extractor = RailsFormal::SemanticPreservation::RuntimeObservationExtractor.new
observed = run_workflow(observed: true, extractor: extractor)
sql_events = observed.fetch("sql_events")

# 2. Repeat the observed run to establish reproducibility.
repeat_extractor = RailsFormal::SemanticPreservation::RuntimeObservationExtractor.new
repeated = run_workflow(observed: true, extractor: repeat_extractor)

paired = {
  "unobserved" => unobserved,
  "observed" => observed,
  "repeated" => repeated,
  "equal_results" => unobserved.fetch("results") == observed.fetch("results"),
  "equal_events" => unobserved.fetch("events") == observed.fetch("events"),
  "equal_final_state" => unobserved.fetch("state") == observed.fetch("state"),
  "reproducible" => observed.eql?(repeated)
}

expected_statuses = [201, 200]
expected_used = 1
observed_statuses = observed.fetch("results").map { |row| row.fetch("status") }
expectations = [
  { "phase" => "expectation", "matcher" => "eq", "expected" => expected_statuses,
    "actual" => observed_statuses, "description" => "create 201 then approve 200" },
  { "phase" => "expectation", "matcher" => "eq", "expected" => expected_used,
    "actual" => observed.fetch("state").fetch("used"), "description" => "one approved day" }
]
observed_document = {
  "schema_version" => 2,
  "pre_state" => observed.fetch("pre_state"),
  "pre_state_baseline" => unobserved.fetch("pre_state"),
  "results" => observed.fetch("results"),
  "results_baseline" => unobserved.fetch("results"),
  "in_flight_events" => extractor.observations.map do |event|
    { "phase" => "in_flight", "event" => event.fetch("operation"),
      "observed_result" => event["observed_result"] }
  end + sql_events,
  "observed_events" => observed.fetch("events"),
  "unobserved_events" => unobserved.fetch("events"),
  "expected" => unobserved.fetch("events"),
  "post_state" => observed.fetch("state"),
  "post_state_baseline" => unobserved.fetch("state"),
  "expectations" => expectations,
  "reproducible" => paired.fetch("reproducible")
}

# 3. Cache / memoization / database isolation over repeated real evaluatons.
cache = ActiveSupport::Cache::MemoryStore.new
memo = {}
harness = RailsFormal::SemanticPreservation::EvaluationIsolationHarness.new(
  cache_size: -> { cache.instance_variable_get(:@data)&.size.to_i },
  clear_cache: -> { cache.clear },
  memoization_size: -> { memo.size },
  clear_memoization: -> { memo.clear },
  database_snapshot: -> { projection },
  database_rows: -> { LeaveRequestRecord.count },
  reset_database: -> { reset_application! }
)
2.times do |index|
  events = []
  harness.evaluate(id: "eval-#{index + 1}", observed_events: events) do
    cache.write("workflow", index)
    memo[:workflow] = index
    evaluation = run_workflow(observed: false)
    events.concat(evaluation.fetch("events"))
    evaluation.fetch("results")
  end
end
isolation_document = harness.to_document(expected_events: observed.fetch("events"))

# 4. Anonymization execution check over the real rows.
final_rows = observed.fetch("state").fetch("requests")
employee_ids = EmployeeRecord.order(:id).pluck(:id)
request_ids = final_rows.map { |row| row.fetch("id") }
mapping = {}
employee_ids.each_with_index { |id, index| mapping["employee:#{id}"] = "anon_employee_#{('a'.ord + index).chr}" }
request_ids.each_with_index { |id, index| mapping["request:#{id}"] = "anon_request_#{('a'.ord + index).chr}" }
owner_tag = "employee:1"
manager_tag = "employee:10"
peer_tag = "employee:11"
request_tags = request_ids.map { |id| "request:#{id}" }
approver_tags = final_rows.filter_map do |row|
  "employee:#{row['approved_by_id']}" if row["approved_by_id"]
end
anonymization_document = {
  "schema_version" => 2,
  "mapping" => mapping,
  "original_ids" => mapping.keys,
  "equalities" => [[owner_tag, owner_tag], [owner_tag, manager_tag], [manager_tag, peer_tag],
                   [request_tags.first, request_tags.first]],
  "sets" => [
    { "name" => "employees", "members" => employee_ids.map { |id| "employee:#{id}" } },
    { "name" => "requests", "members" => request_tags },
    { "name" => "approvers", "members" => approver_tags }
  ],
  "subsets" => [
    { "subset" => approver_tags, "superset" => employee_ids.map { |id| "employee:#{id}" } },
    { "subset" => request_tags, "superset" => request_tags + [owner_tag] }
  ],
  "expectations" => expectations.map { |item| { "expected" => item["expected"], "actual" => item["actual"] } },
  "protected_literals" => (expected_statuses + [expected_used]).map(&:to_s) + ["ok", "approved", "pending"],
  "execution" => {
    "sequence" => RAILS_ACTIONS,
    "unobserved_results" => unobserved.fetch("results"),
    "observed_results" => observed.fetch("results"),
    "original_projection" => unobserved.fetch("state").fetch("requests").map do |row|
      { "id" => "request:#{row.fetch('id')}", "employee_id" => "employee:#{row.fetch('employee_id')}",
        "approved_by_id" => (row["approved_by_id"] ? "employee:#{row['approved_by_id']}" : nil) }
    end,
    "anonymized_projection" => final_rows.map do |row|
      { "id" => mapping["request:#{row['id']}"],
        "employee_id" => mapping["employee:#{row['employee_id']}"],
        "approved_by_id" => (row["approved_by_id"] ? mapping["employee:#{row['approved_by_id']}"] : nil) }
    end,
    "result_values_do_not_use_anonymized_ids" => true
  }
}

# 5. Negative observation examples: failed observer, incomplete event, and an
# observer that mutates application state (which must be detected as
# interference rather than reported as isolated).
interfering_extractor = RailsFormal::SemanticPreservation::RuntimeObservationExtractor.new
reset_application!
interfering_workflow = ObservedWorkflow.new(total: TOTAL)
interfering_results = []
RAILS_ACTIONS.each do |action|
  interfering_extractor.observe_method(interfering_workflow, :perform, operation_name: "workflow.#{action}") do
    interfering_workflow.perform(action)
    EmployeeRecord.find(1).update!(leave_used: 99) if action == "approve"
  end
  interfering_results << interfering_workflow.result.merge("used" => EmployeeRecord.find(1).leave_used)
end
interference_document = observed_document.merge(
  "post_state" => projection,
  "in_flight_events" => observed_document.fetch("in_flight_events") + [
    { "phase" => "in_flight", "event" => "observer.mutation", "detail" => "observer set leave_used to 99" }
  ],
  "reproducible" => true
)

failing_document = observed_document.merge(
  "observation_status" => "failed",
  "in_flight_events" => observed_document.fetch("in_flight_events") + [
    { "phase" => "in_flight", "event" => "observer.failure", "error" => "injected observer failure" }
  ]
)
incomplete_document = observed_document.merge(
  "observed_events" => observed_document.fetch("observed_events") + [{ "phase" => "in_flight" }]
)

audit = RailsFormal::EvidenceAudit
output = {
  "schema_version" => 1,
  "kind" => "rails_formal_observation_probe",
  "provenance" => "live_rails_sqlite",
  "rails_environment" => Rails.env,
  "paired" => paired,
  "observation_document" => observed_document,
  "observation_audit" => audit.observation_isolation(observed_document),
  "isolation_document" => isolation_document,
  "isolation_audit" => audit.evaluation_isolation(isolation_document),
  "anonymization_document" => anonymization_document,
  "anonymization_audit" => audit.anonymization_audit(anonymization_document),
  "negative_audits" => {
    "failed_observer" => audit.observation_isolation(failing_document),
    "incomplete_event" => audit.observation_isolation(incomplete_document),
    "observer_interference" => audit.observation_isolation(interference_document)
  },
  "runtime_observations" => extractor.observations.map do |event|
    { "operation" => event.fetch("operation"), "observed_result" => event["observed_result"],
      "before_state" => event["before_state"], "after_state" => event["after_state"] }
  end,
  "sql_event_count" => sql_events.length,
  "limitations" => [
    "This is a finite create+approve workflow on SQLite, not a proof over all observer implementations.",
    "Observers that mutate process-global state without emitting an event are outside the probe's visibility.",
    "The anonymization check preserves equality/set relations; it does not claim semantic identity."
  ]
}

puts JSON.generate(output)
