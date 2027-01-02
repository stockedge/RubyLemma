# frozen_string_literal: true

require "json"
require "open3"
require "rack/mock"
require "action_controller"
require "active_record"
require "fileutils"
require "tmpdir"

ENV["RAILS_ENV"] = "test"
ENV.delete("RAILS_EXAMPLE_EXTERNAL_SCHEMA")
database_directory = Dir.mktmpdir("rails-leave-request-")
database_path = File.join(database_directory, "application.sqlite3")
ENV["DATABASE_URL"] = "sqlite3:#{database_path}"
at_exit do
  begin
    ActiveRecord::Base.connection_pool.disconnect! if defined?(ActiveRecord::Base)
  ensure
    FileUtils.remove_entry(database_directory) if File.directory?(database_directory)
  end
end
require_relative "../config/environment"
require_relative "../app/effects/leave_effects"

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

module RailsExampleSchemaContract
  INDEX_NAME = "idx_leave_requests_idempotency"

  def self.verify!(connection)
    expected_columns = {
      employees: %w[name role_kind department tenure_months annual_leave_total leave_used created_at updated_at],
      leave_requests: %w[employee_id requested_days request_key approved_by_id remaining_after leave_used_after created_at updated_at],
      leave_audit_logs: %w[event actor_id employee_id request_id detail created_at updated_at]
    }
    expected_columns.each do |table, columns|
      actual = connection.columns(table).map(&:name)
      raise "Rails application schema mismatch for #{table}: #{actual.inspect}" unless (columns - actual).empty?
    end
    idempotency_index = connection.indexes(:leave_requests).find { |index| index.name == INDEX_NAME }
    normalized_predicate = idempotency_index&.where.to_s.gsub(/["`]/, "").gsub(/\s+/, " ").strip.downcase
    unless idempotency_index&.unique && idempotency_index.columns == ["employee_id", "request_key"] &&
           normalized_predicate == "request_key is not null"
      raise "Rails application idempotency index is missing or has changed"
    end
    employee_foreign_key = connection.foreign_keys(:leave_requests).find do |foreign_key|
      foreign_key.to_table == "employees" && foreign_key.column == "employee_id"
    end
    raise "Rails application employee foreign key is missing or has changed" unless employee_foreign_key
  end

  def self.verify_private_database!(connection, expected_path)
    main_database = connection.select_all("PRAGMA database_list").to_a.find { |row| row.fetch("name") == "main" }
    actual_path = main_database&.fetch("file", nil)
    unless actual_path && File.file?(expected_path) && File.identical?(actual_path, expected_path)
      raise "Refusing Rails request test writes: main SQLite database is not the private test database"
    end
  end

  def self.rejects_drift!(connection, expected_error)
    begin
      verify!(connection)
    rescue RuntimeError => error
      raise unless error.message == expected_error

      return
    end
    raise "schema drift was accepted: #{expected_error}"
  end
end

connection = ActiveRecord::Base.connection
RailsExampleSchemaContract.verify_private_database!(connection, database_path)
RailsExampleSchemaContract.verify!(connection)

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
rollback_employee_snapshot = EmployeeRecord.order(:id).pluck(
  :id, :name, :role_kind, :department, :tenure_months, :annual_leave_total, :leave_used
)
rollback_request_snapshot = LeaveRequestRecord.order(:id).pluck(
  :id, :employee_id, :requested_days, :request_key, :approved_by_id, :remaining_after, :leave_used_after
)
rollback_audit_snapshot = LeaveAuditRecord.order(:id).pluck(:id, :event, :actor_id, :employee_id, :request_id)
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
raise "failed approval did not restore all employee rows" unless
  EmployeeRecord.order(:id).pluck(:id, :name, :role_kind, :department, :tenure_months,
                                   :annual_leave_total, :leave_used) == rollback_employee_snapshot
raise "failed approval changed request or unrelated request rows" unless
  LeaveRequestRecord.order(:id).pluck(:id, :employee_id, :requested_days, :request_key, :approved_by_id,
                                       :remaining_after, :leave_used_after) == rollback_request_snapshot
raise "failed approval retained or changed an audit row" unless
  LeaveAuditRecord.order(:id).pluck(:id, :event, :actor_id, :employee_id, :request_id) == rollback_audit_snapshot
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

# Exercise crossed request/owner identities through the real Rails route. Each
# operation snapshots both employees and every test request so an association
# mix-up or collateral write cannot hide behind aggregate counts.
identity_lean_cases = []
identity_lean_negative_cases = []
identity_owners = 2.times.map do |index|
  EmployeeRecord.create!(id: 42_001 + index, name: "D11 identity owner #{index}", role_kind: "member", department: "eng",
                         tenure_months: 12, annual_leave_total: 10, leave_used: 0)
end
identity_requests = [identity_owners[0], identity_owners[1], identity_owners[0], identity_owners[1]].each_with_index.map do |owner, index|
  LeaveRequestRecord.create!(id: 17_001 + index, employee_id: owner.id, requested_days: 1)
end
identity_actor = EmployeeRecord.create!(id: 43_001, name: "D11 identity admin", role_kind: "admin", department: "ops",
                                        tenure_months: 12, annual_leave_total: 10, leave_used: 0)
employee_row = ->(employee) do
  [employee.id, employee.name, employee.role_kind, employee.department, employee.tenure_months,
   employee.annual_leave_total, employee.leave_used]
end
request_row = ->(request) do
  [request.id, request.employee_id, request.requested_days, request.request_key, request.approved_by_id,
   request.remaining_after, request.leave_used_after]
end
audit_row = ->(audit) { [audit.id, audit.event, audit.actor_id, audit.employee_id, audit.request_id] }
identity_requests.each do |request|
  owner = identity_owners.find { |candidate| candidate.id == request.employee_id }
  raise "D11 setup did not create crossed request/owner IDs" if request.id == owner.id

  employees_before = identity_owners.to_h { |employee| [employee.id, employee_row.call(employee.reload)] }
  requests_before = identity_requests.to_h { |candidate| [candidate.id, request_row.call(candidate.reload)] }
  audits_before = LeaveAuditRecord.where(request_id: identity_requests.map(&:id)).order(:id).map(&audit_row)
  status, body = RailsExampleRequest.call("POST", "/leave/requests/#{request.id}/approve", {}, identity_actor)
  raise "D11 crossed approval failed: #{status} #{body.inspect}" unless status == 200 && body["replayed"] == false

  employees_after = identity_owners.to_h { |employee| [employee.id, employee_row.call(employee.reload)] }
  requests_after = identity_requests.to_h { |candidate| [candidate.id, request_row.call(candidate.reload)] }
  identity_owners.each do |candidate_owner|
    expected_used = employees_before.fetch(candidate_owner.id).last + (candidate_owner.id == owner.id ? 1 : 0)
    expected_employee = employees_before.fetch(candidate_owner.id).dup
    expected_employee[-1] = expected_used
    raise "D11 changed unrelated employee row #{candidate_owner.id}" unless
      employees_after.fetch(candidate_owner.id) == expected_employee
  end
  target_used = employees_before.fetch(owner.id).last + 1
  identity_requests.each do |candidate|
    expected_request = if candidate.id == request.id
      [candidate.id, owner.id, 1, nil, identity_actor.id, owner.annual_leave_total - target_used, target_used]
    else
      requests_before.fetch(candidate.id)
    end
    raise "D11 changed unrelated request or wrong request owner #{candidate.id}" unless
      requests_after.fetch(candidate.id) == expected_request
  end
  new_audits = LeaveAuditRecord.where(request_id: identity_requests.map(&:id)).order(:id).map(&audit_row)
  audit = LeaveAuditRecord.find_by!(event: "leave_approved", request_id: request.id)
  expected_audit = [audit.id, "leave_approved", identity_actor.id, owner.id, request.id]
  raise "D11 approval audit identity mismatch: #{audit_row.call(audit).inspect}" unless audit_row.call(audit) == expected_audit
  raise "D11 approval inserted an unrelated or duplicate audit" unless new_audits == audits_before + [expected_audit]

  identity_lean_cases << "example : Rf36RailsD03.persistedIdentityMatches #{request.employee_id} #{owner.id} " \
    "{ eventCode := 1, actorId := #{audit.actor_id}, employeeId := #{audit.employee_id}, requestId := #{audit.request_id} } " \
    "1 #{identity_actor.id} #{request.id} = true := by decide"
  if identity_lean_negative_cases.empty?
    wrong_owner = identity_owners.find { |candidate| candidate.id != owner.id }
    identity_lean_negative_cases << "example : Rf36RailsD03.persistedIdentityMatches #{request.employee_id} #{wrong_owner.id} " \
      "{ eventCode := 1, actorId := #{audit.actor_id}, employeeId := #{audit.employee_id}, requestId := #{audit.request_id} } " \
      "1 #{identity_actor.id} #{request.id} = true := by decide"
  end

  retry_employees_before = identity_owners.to_h { |employee| [employee.id, employee_row.call(employee.reload)] }
  retry_requests_before = identity_requests.to_h { |candidate| [candidate.id, request_row.call(candidate.reload)] }
  retry_audits_before = LeaveAuditRecord.where(request_id: identity_requests.map(&:id)).order(:id).map(&audit_row)
  retry_status, retry_body = RailsExampleRequest.call("POST", "/leave/requests/#{request.id}/approve", {}, identity_actor)
  raise "D11 crossed retry mismatch: #{retry_status} #{retry_body.inspect}" unless
    retry_status == 200 && retry_body["replayed"] == true
  raise "D11 retry changed employee rows" unless
    identity_owners.to_h { |employee| [employee.id, employee_row.call(employee.reload)] } == retry_employees_before
  raise "D11 retry changed request rows" unless
    identity_requests.to_h { |candidate| [candidate.id, request_row.call(candidate.reload)] } == retry_requests_before
  raise "D11 retry changed audit rows" unless
    LeaveAuditRecord.where(request_id: identity_requests.map(&:id)).order(:id).map(&audit_row) == retry_audits_before
end

# A real policy rejection commits its rejection audit while leaving both
# business rows unchanged. This is distinct from the injected exception below.
rejection_owner = EmployeeRecord.create!(name: "D11 rejected owner", role_kind: "member", department: "eng",
                                         tenure_months: 12, annual_leave_total: 1, leave_used: 0)
rejection_request = LeaveRequestRecord.create!(employee_id: rejection_owner.id, requested_days: 2)
rejection_owner_before = employee_row.call(rejection_owner)
rejection_request_before = request_row.call(rejection_request)
rejection_audits_before = LeaveAuditRecord.where(request_id: rejection_request.id).map(&audit_row)
rejection_status, rejection_body = RailsExampleRequest.call(
  "POST", "/leave/requests/#{rejection_request.id}/approve", {}, identity_actor
)
raise "D11 balance rejection mismatch: #{rejection_status} #{rejection_body.inspect}" unless
  rejection_status == 422 && rejection_body["status"] == "rejected"
raise "D11 rejection changed business rows" unless employee_row.call(rejection_owner.reload) == rejection_owner_before &&
  request_row.call(rejection_request.reload) == rejection_request_before
rejection_audit = LeaveAuditRecord.find_by!(event: "leave_approval_rejected", request_id: rejection_request.id)
expected_rejection_audit = [rejection_audit.id, "leave_approval_rejected", identity_actor.id,
                            rejection_owner.id, rejection_request.id]
raise "D11 rejection audit identity mismatch" unless audit_row.call(rejection_audit) == expected_rejection_audit
raise "D11 rejection audit was not committed exactly once" unless
  LeaveAuditRecord.where(request_id: rejection_request.id).map(&audit_row) == rejection_audits_before + [expected_rejection_audit]
identity_lean_cases << "example : Rf36RailsD03.persistedIdentityMatches #{rejection_request.employee_id} #{rejection_owner.id} " \
  "{ eventCode := 2, actorId := #{rejection_audit.actor_id}, employeeId := #{rejection_audit.employee_id}, requestId := #{rejection_audit.request_id} } " \
  "2 #{identity_actor.id} #{rejection_request.id} = true := by decide"

# Independently enumerate this app's finite create domain. The expectation is
# the reviewed rule (owner-only request, positive days, tenure >= 6 months, and
# used + requested <= total), not a call to the production policy function.
finite_roles = %w[member manager admin]
lean_role = ->(role) { "Rf36RailsD03.Role.#{role}" }
d03_lean_cases = []
create_counts = Hash.new(0)
create_cases = 0
finite_roles.product(finite_roles, [true, false], [true, false], [5, 6], [0, 1, 3, 4]) do |actor_role, owner_role,
                                                                                   same_department, same_actor,
                                                                                   tenure_months, requested_days|
  next if same_actor && (actor_role != owner_role || !same_department)

  owner = EmployeeRecord.create!(name: "D03 create owner", role_kind: owner_role,
                                 department: "eng", tenure_months: tenure_months,
                                 annual_leave_total: 4, leave_used: 1)
  actor = if same_actor
    owner
  else
    EmployeeRecord.create!(name: "D03 create actor", role_kind: actor_role,
                           department: same_department ? "eng" : "finance", tenure_months: 12,
                           annual_leave_total: 4, leave_used: 0)
  end
  request_allowed = same_actor && requested_days.positive? && tenure_months >= 6 && 1 + requested_days <= 4
  expected_status = if !same_actor
    403
  elsif request_allowed
    201
  else
    422
  end
  before_requests = LeaveRequestRecord.count
  before_audits = LeaveAuditRecord.where(event: "leave_requested").count
  observed_status, response = RailsExampleRequest.call(
    "POST", "/leave/requests", { employee_id: owner.id, requested_days: requested_days }, actor
  )
  unless observed_status == expected_status
    raise "D03 create case mismatch: #{[actor_role, owner_role, same_department, same_actor,
                                          tenure_months, requested_days].inspect}: expected #{expected_status}, got #{observed_status}"
  end
  expected_delta = request_allowed ? 1 : 0
  unless LeaveRequestRecord.count == before_requests + expected_delta &&
         LeaveAuditRecord.where(event: "leave_requested").count == before_audits + expected_delta
    raise "D03 create case changed request/audit rows unexpectedly"
  end
  if request_allowed
    raise "D03 create positive response mismatch: #{response.inspect}" unless response["status"] == "pending"
  elsif expected_status == 422
    raise "D03 create rejection response mismatch: #{response.inspect}" unless response["status"] == "rejected"
  end
  d03_lean_cases << "example : Rf36RailsD03.createStatus #{lean_role.call(actor_role)} #{lean_role.call(owner_role)} " \
    "#{same_department} #{same_actor} #{tenure_months} 4 1 #{requested_days} = #{observed_status} := by decide"
  create_counts[observed_status] += 1
  create_cases += 1
end
unless create_cases == 168 && create_counts == { 201 => 6, 403 => 144, 422 => 18 }
  raise "D03 create domain count mismatch: cases=#{create_cases}, counts=#{create_counts.inspect}"
end

# Enumerate approval roles, owner roles, same/cross department, self/other
# identity, and within/exact/over balance states through the actual Rails route.
approval_counts = Hash.new(0)
approval_cases = 0
approval_effect_cases = []
approval_effect_negative_cases = []
option_nat = ->(value) { value.nil? ? "none" : "some #{value}" }
persisted_state = lambda do |used_days:, approved_by:, remaining_after:, used_after:, approved_audits:, rejected_audits:|
  "{ usedDays := #{used_days}, approvedBy := #{option_nat.call(approved_by)}, " \
    "remainingAfter := #{option_nat.call(remaining_after)}, usedAfter := #{option_nat.call(used_after)}, " \
    "approvedAuditCount := #{approved_audits}, rejectedAuditCount := #{rejected_audits} }"
end
persisted_step = lambda do |actor_role, owner_role, same_department, same_actor, requested, actor_id, state|
  "Rf36RailsD03.persistedApprovalStep #{lean_role.call(actor_role)} #{lean_role.call(owner_role)} " \
    "#{same_department} #{same_actor} 12 4 #{requested} #{actor_id} #{state}"
end
finite_roles.product(finite_roles, [true, false], [true, false]) do |actor_role, owner_role,
                                                                    same_department, same_actor|
  next if same_actor && (actor_role != owner_role || !same_department)

  [0, 1, 2].each do |used_days|
    owner = EmployeeRecord.create!(name: "D03 approval owner", role_kind: owner_role,
                                   department: "eng", tenure_months: 12,
                                   annual_leave_total: 4, leave_used: 0)
    actor = if same_actor
      owner
    else
      EmployeeRecord.create!(name: "D03 approval actor", role_kind: actor_role,
                             department: same_department ? "eng" : "finance", tenure_months: 12,
                             annual_leave_total: 4, leave_used: 0)
    end
    create_status, create_response = RailsExampleRequest.call(
      "POST", "/leave/requests", { employee_id: owner.id, requested_days: 3 }, owner
    )
    unless create_status == 201 && create_response["status"] == "pending"
      raise "D03 approval setup request failed: #{create_status} #{create_response.inspect}"
    end
    d03_lean_cases << "example : Rf36RailsD03.createStatus #{lean_role.call(owner_role)} #{lean_role.call(owner_role)} " \
      "true true 12 4 0 3 = #{create_status} := by decide"
    request = LeaveRequestRecord.find(create_response.fetch("request_id"))
    owner.update!(leave_used: used_days)

    role_allows = !same_actor && (actor_role == "admin" ||
      (actor_role == "manager" && owner_role == "member" && same_department))
    balance_allows = used_days + request.requested_days <= owner.annual_leave_total
    approval_allowed = role_allows && balance_allows
    expected_status = if !role_allows
      403
    elsif balance_allows
      200
    else
      422
    end
    observed_status, response = RailsExampleRequest.call(
      "POST", "/leave/requests/#{request.id}/approve", {}, actor
    )
    unless observed_status == expected_status
      raise "D03 approval case mismatch: #{[actor_role, owner_role, same_department, same_actor,
                                            used_days].inspect}: expected #{expected_status}, got #{observed_status}"
    end

    expected_used = approval_allowed ? used_days + request.requested_days : used_days
    unless owner.reload.leave_used == expected_used
      raise "D03 approval usage mismatch: expected #{expected_used}, got #{owner.leave_used}"
    end
    expected_approver = approval_allowed ? actor.id : nil
    unless request.reload.approved_by_id == expected_approver
      raise "D03 approval state mismatch: expected approver #{expected_approver.inspect}, got #{request.approved_by_id.inspect}"
    end
    approval_audits = LeaveAuditRecord.where(event: "leave_approved", request_id: request.id).count
    expected_audits = approval_allowed ? 1 : 0
    unless approval_audits == expected_audits
      raise "D03 approval audit mismatch: expected #{expected_audits}, got #{approval_audits}"
    end
    rejection_audits = LeaveAuditRecord.where(event: "leave_approval_rejected", request_id: request.id).count
    expected_rejection_audits = role_allows && !balance_allows ? 1 : 0
    unless rejection_audits == expected_rejection_audits
      raise "D03 rejection audit mismatch: expected #{expected_rejection_audits}, got #{rejection_audits}"
    end
    expected_remaining = approval_allowed ? owner.annual_leave_total - expected_used : nil
    expected_used_after = approval_allowed ? expected_used : nil
    request.reload
    unless request.remaining_after == expected_remaining && request.leave_used_after == expected_used_after
      raise "D03 persisted approval metadata mismatch: remaining=#{request.remaining_after.inspect}, " \
        "used_after=#{request.leave_used_after.inspect}"
    end
    raise "D03 first approval response marked replayed" if approval_allowed && response["replayed"] != false

    first_effect_state = {
      used_days: owner.reload.leave_used, approved_by: request.approved_by_id,
      remaining_after: request.remaining_after, used_after: request.leave_used_after,
      approved_audits: approval_audits, rejected_audits: rejection_audits
    }
    first_effect_input = persisted_state.call(
      used_days: used_days, approved_by: nil, remaining_after: nil, used_after: nil,
      approved_audits: 0, rejected_audits: 0
    )
    first_effect_expected = persisted_state.call(**first_effect_state)
    first_effect_call = persisted_step.call(
      actor_role, owner_role, same_department, same_actor, request.requested_days, actor.id, first_effect_input
    )
    approval_effect_cases << "example : #{first_effect_call} = " \
      "{ state := #{first_effect_expected}, status := #{observed_status}, replayed := false } := by decide"

    if approval_allowed && approval_effect_negative_cases.empty?
      wrong_counter = first_effect_state.merge(used_days: first_effect_state.fetch(:used_days) + 1)
      wrong_audit = first_effect_state.merge(approved_audits: first_effect_state.fetch(:approved_audits) + 1)
      [wrong_counter, wrong_audit].each do |wrong_state|
        approval_effect_negative_cases << "example : #{first_effect_call} = " \
          "{ state := #{persisted_state.call(**wrong_state)}, status := 200, replayed := false } := by decide"
      end
    end

    if approval_allowed
      retry_status, retry_response = RailsExampleRequest.call(
        "POST", "/leave/requests/#{request.id}/approve", {}, actor
      )
      raise "D03 approved retry response mismatch: #{retry_status} #{retry_response.inspect}" unless
        retry_status == 200 && retry_response["replayed"] == true &&
        retry_response["leave_used"] == expected_used && retry_response["remaining_after"] == expected_remaining

      retry_request = request.reload
      retry_approved_audits = LeaveAuditRecord.where(event: "leave_approved", request_id: request.id).count
      retry_rejected_audits = LeaveAuditRecord.where(event: "leave_approval_rejected", request_id: request.id).count
      retry_effect_state = {
        used_days: owner.reload.leave_used, approved_by: retry_request.approved_by_id,
        remaining_after: retry_request.remaining_after, used_after: retry_request.leave_used_after,
        approved_audits: retry_approved_audits, rejected_audits: retry_rejected_audits
      }
      unless retry_effect_state == first_effect_state
        raise "D03 approved retry changed persisted effects: before=#{first_effect_state.inspect}, " \
          "after=#{retry_effect_state.inspect}"
      end
      retry_effect_call = persisted_step.call(
        actor_role, owner_role, same_department, same_actor, request.requested_days, actor.id, first_effect_expected
      )
      retry_effect_expected = persisted_state.call(**retry_effect_state)
      approval_effect_cases << "example : #{retry_effect_call} = " \
        "{ state := #{retry_effect_expected}, status := #{retry_status}, replayed := true } := by decide"
    end
    if expected_status == 422
      raise "D03 balance rejection response mismatch: #{response.inspect}" unless response["status"] == "rejected"
    elsif approval_allowed
      raise "D03 approval response mismatch: #{response.inspect}" unless response["status"] == "approved"
    end
    d03_lean_cases << "example : Rf36RailsD03.approveStatus #{lean_role.call(actor_role)} #{lean_role.call(owner_role)} " \
      "#{same_department} #{same_actor} 12 4 #{used_days} #{request.requested_days} = #{observed_status} := by decide"
    approval_counts[observed_status] += 1
    approval_cases += 1
  end
end
unless approval_cases == 63 && approval_counts == { 200 => 14, 403 => 42, 422 => 7 }
  raise "D03 approval domain count mismatch: cases=#{approval_cases}, counts=#{approval_counts.inspect}"
end
unless d03_lean_cases.size == 294
  raise "D03 Lean case count mismatch: expected 294, got #{d03_lean_cases.size}"
end
expected_effect_cases = approval_cases + approval_counts.fetch(200)
unless approval_effect_cases.size == expected_effect_cases && approval_effect_negative_cases.size == 2
  raise "D03 persisted-effect Lean case count mismatch: cases=#{approval_effect_cases.size}, " \
    "negatives=#{approval_effect_negative_cases.size}"
end
unless identity_lean_cases.size == identity_requests.size + 1 && identity_lean_negative_cases.size == 1
  raise "D11 identity Lean case count mismatch: cases=#{identity_lean_cases.size}, " \
    "negatives=#{identity_lean_negative_cases.size}"
end
repository_root = File.expand_path("../..", __dir__)
lean_binary = ENV.fetch("LEAN_BIN", "lean")
lean_version, lean_version_status = Open3.capture2e(lean_binary, "--version", chdir: repository_root)
lean_version_match = lean_version.match(/\bLean \(version ([0-9]+\.[0-9]+\.[0-9]+)(?:,|\))/)
unless lean_version_status.success? && lean_version_match&.captures&.first == "4.36.0"
  raise "D03 Lean check requires Lean 4.36.0, got #{lean_version.inspect}"
end
model_path = File.expand_path("../../test/fixtures/rf36/RailsD03.lean", __dir__)
Dir.mktmpdir("rf36-d03-lean-") do |lean_directory|
  lean_case_path = File.join(lean_directory, "RailsD03Cases.lean")
  generated_cases = d03_lean_cases + approval_effect_cases + identity_lean_cases
  File.write(lean_case_path, File.read(model_path, encoding: "UTF-8") + "\n" +
    generated_cases.join("\n") + "\n", encoding: "UTF-8")
  lean_output, lean_status = Open3.capture2e(lean_binary, lean_case_path, chdir: repository_root)
  raise "D03 Lean decision and persisted-effect correspondence failed: #{lean_output}" unless lean_status.success?

  approval_effect_negative_cases.each_with_index do |negative_case, index|
    negative_path = File.join(lean_directory, "RailsD03EffectsNegative#{index}.lean")
    File.write(negative_path, File.read(model_path, encoding: "UTF-8") + "\n" +
      negative_case + "\n", encoding: "UTF-8")
    negative_output, negative_status = Open3.capture2e(lean_binary, negative_path, chdir: repository_root)
    rejected_false_observation = negative_output.include?("Tactic `decide` proved that the proposition") &&
      negative_output.include?("is false")
    unless !negative_status.success? && rejected_false_observation
      raise "D03 Lean negative control did not reject the altered persisted effect by decision: " \
        "index=#{index}, output=#{negative_output}"
    end
  end
  identity_lean_negative_cases.each_with_index do |negative_case, index|
    negative_path = File.join(lean_directory, "RailsD03IdentityNegative#{index}.lean")
    File.write(negative_path, File.read(model_path, encoding: "UTF-8") + "\n" +
      negative_case + "\n", encoding: "UTF-8")
    negative_output, negative_status = Open3.capture2e(lean_binary, negative_path, chdir: repository_root)
    rejected_false_observation = negative_output.include?("Tactic `decide` proved that the proposition") &&
      negative_output.include?("is false")
    unless !negative_status.success? && rejected_false_observation
      raise "D11 Lean negative control did not reject the wrong request-owner association by decision: " \
        "index=#{index}, output=#{negative_output}"
    end
  end
end

connection.remove_index(:leave_requests, name: RailsExampleSchemaContract::INDEX_NAME)
RailsExampleSchemaContract.rejects_drift!(connection, "Rails application idempotency index is missing or has changed")
connection.add_index(:leave_requests, [:employee_id, :request_key], unique: true,
                     where: "request_key IS NOT NULL", name: RailsExampleSchemaContract::INDEX_NAME)
connection.remove_foreign_key(:leave_requests, to_table: :employees)
RailsExampleSchemaContract.rejects_drift!(connection, "Rails application employee foreign key is missing or has changed")

puts "ACTIVE RECORD RAILS D03 FINITE CASES PASSED (create=#{create_cases}, approval=#{approval_cases}, lean=#{d03_lean_cases.size}, missing-index and missing-FK controls)."
