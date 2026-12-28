#!/usr/bin/env ruby
# frozen_string_literal: true

require_relative "support/action_controller_shim"

APP_DIR = File.expand_path("../app", __dir__)
%w[lean_runtime paid_leave payroll authorization].each { |name| require File.join(APP_DIR, "verified", name) }
%w[strict_nat department_name employee document leave_request leave_audit_log].each { |name| require File.join(APP_DIR, "models", name) }
%w[application leave_requests payroll documents].each do |name|
  require File.join(APP_DIR, "controllers", "#{name}_controller")
end
ApplicationController.prepend(ActionControllerShim::InjectedCurrentUser)

@count = 0

def assert_eq(expected, actual, msg)
  @count += 1
  return if expected == actual

  raise "FAIL [#{msg}]: expected #{expected.inspect}, got #{actual.inspect}"
end

def assert_true(cond, msg)
  @count += 1
  return if cond

  raise "FAIL [#{msg}]: expected truthy"
end

def assert_raises(error_class, message_pattern, msg)
  @count += 1
  yield
rescue error_class => e
  return if message_pattern.match?(e.message)

  raise "FAIL [#{msg}]: #{error_class} message #{e.message.inspect} does not match #{message_pattern.inspect}"
else
  raise "FAIL [#{msg}]: expected #{error_class}, nothing raised"
end

def call(controller_class, action, user: nil, **params)
  controller_class.new(params: params, current_user: user).dispatch(action)
end

# Releases `count` threads at the same moment so the requests really overlap.
def run_concurrently(count)
  start_gate = Queue.new
  threads = Array.new(count) do |index|
    Thread.new do
      start_gate.pop
      yield index
    end
  end
  count.times { start_gate << :go }
  threads.map(&:value)
end

# Without a thread switch between "read the balance" and "write the balance", MRI's GVL hides a
# missing lock. Sleeping right after the verified evaluation forces that switch, so the lock tests
# below fail when the lock is removed (see the unlocked-employee control).
$race_rendezvous = nil

module WidenRaceWindow
  def evaluate_leave_request(*)
    decision = super
    sleep(0.002)
    $race_rendezvous&.arrive_and_wait
    decision
  end
end

# Holds every worker between "evaluated" and "consumed" until all have evaluated, so the unlocked
# control overlaps deterministically instead of depending on thread scheduling. Never active for the
# locked scenarios: there the waiting workers cannot even reach the evaluation.
class Rendezvous
  def initialize(parties, timeout_seconds: 10)
    @parties = parties
    @timeout_seconds = timeout_seconds
    @arrived = 0
    @mutex = Mutex.new
    @all_arrived = ConditionVariable.new
  end

  def arrive_and_wait
    deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + @timeout_seconds
    @mutex.synchronize do
      @arrived += 1
      @all_arrived.broadcast if @arrived >= @parties
      until @arrived >= @parties
        remaining = deadline - Process.clock_gettime(Process::CLOCK_MONOTONIC)
        raise "rendezvous timed out with #{@arrived}/#{@parties} workers" if remaining <= 0

        @all_arrived.wait(@mutex, remaining)
      end
    end
  end
end
PaidLeave.singleton_class.prepend(WidenRaceWindow)

# Employee whose lock does nothing: proves the concurrency scenarios can detect a missing lock.
class UnlockedEmployee < Employee
  def with_leave_lock = yield
end

def build_leave_owner(id:, annual_leave_total:, leave_used: 0, employee_class: Employee)
  employee_class.new(
    id: id, name: "Owner#{id}", role_kind: :member, department: "ops",
    tenure_months: 24, annual_leave_total: annual_leave_total, leave_used: leave_used
  )
end

def create_pending_requests(owner, count)
  Array.new(count) do
    resp = call(LeaveRequestsController, :create, user: owner, employee_id: owner.id, requested_days: 1)
    assert_eq(201, resp.status, "setup: pending request created")
    resp.body.fetch(:request_id)
  end
end

Employee.reset_store!
Document.reset_store!
LeaveRequest.reset_store!

admin = Employee.new(
  id: 1, name: "Alice", role_kind: "admin", department: "exec",
  tenure_months: 48, annual_leave_total: 20, leave_used: 3,
  employment_kind: "full_time", base_monthly: 500_000
)
other_admin = Employee.new(
  id: 7, name: "Grace", role_kind: :admin, department: "exec",
  tenure_months: 60, annual_leave_total: 20, leave_used: 0
)
eng_member = Employee.new(
  id: 2, name: "Bob", role_kind: :member, department: "eng",
  tenure_months: 12, annual_leave_total: 20, leave_used: 15,
  employment_kind: :part_time, base_monthly: 120_000, hourly_rate: 2_500, overtime_rate: 3_000
)
new_hire = Employee.new(
  id: 3, name: "Carol", role_kind: :member, department: "eng",
  tenure_months: 2, annual_leave_total: 10, leave_used: 0,
  employment_kind: :contractor, base_monthly: 200_000, daily_rate: 40_000
)
finance_mgr = Employee.new(
  id: 4, name: "Dave", role_kind: :manager, department: "finance",
  tenure_months: 24, annual_leave_total: 20, leave_used: 0,
  employment_kind: :full_time, base_monthly: 400_000
)
eng_mgr = Employee.new(
  id: 6, name: "Frank", role_kind: :manager, department: "eng",
  tenure_months: 36, annual_leave_total: 20, leave_used: 0
)
other_eng_mgr = Employee.new(
  id: 8, name: "Heidi", role_kind: :manager, department: "eng",
  tenure_months: 36, annual_leave_total: 20, leave_used: 0
)

# 1. Authentication is the default; params and ids are validated strictly
[
  [LeaveRequestsController, :balance, { employee_id: 2 }],
  [LeaveRequestsController, :create, { employee_id: 2, requested_days: 1 }],
  [LeaveRequestsController, :approve, { request_id: 1 }],
  [PayrollController, :calculate, { employee_id: 2 }],
  [DocumentsController, :perform, { document_id: 10, action_type: "read" }]
].each do |controller_class, action, params|
  resp = call(controller_class, action, **params)
  assert_eq(401, resp.status, "unauthenticated #{controller_class}##{action} rejected")
  assert_eq({ error: "authentication required" }, resp.body, "unauthenticated #{controller_class}##{action} body")
end

# A new action that never mentions authentication is still protected; only an explicit opt-out opens it.
forgetful_controller = Class.new(ApplicationController) { def secret = render(json: { ok: true }, status: :ok) }
assert_eq(401, call(forgetful_controller, :secret).status, "action without its own auth check is fail-closed")
assert_eq(200, call(forgetful_controller, :secret, user: eng_member).status, "signed-in user reaches the action")
public_controller = Class.new(ApplicationController) do
  skip_before_action :require_authenticated_user!, only: [:health]
  def health = render(json: { ok: true }, status: :ok)
  def secret = render(json: { ok: true }, status: :ok)
end
assert_eq(200, call(public_controller, :health).status, "explicit skip_before_action opens only that action")
assert_eq(401, call(public_controller, :secret).status, "other actions of the same controller stay protected")

abstract_current_user = ApplicationController.instance_method(:current_user).super_method
assert_raises(NotImplementedError, /must implement #current_user/, "host app must implement current_user") do
  abstract_current_user.bind_call(ApplicationController.new)
end

assert_eq(%i[approve balance create], LeaveRequestsController.public_instance_methods(false).sort, "leave controller exposes only its actions")
assert_eq(%i[calculate], PayrollController.public_instance_methods(false), "payroll controller exposes only its action")
assert_eq(%i[perform], DocumentsController.public_instance_methods(false), "documents controller exposes only its action")
assert_eq(ActionController::API, ApplicationController.superclass, "ApplicationController is a plain ActionController::API subclass")

missing_param = call(LeaveRequestsController, :balance, user: eng_member)
assert_eq(400, missing_param.status, "missing param -> 400")
assert_eq({ error: "missing parameter: employee_id" }, missing_param.body, "missing param body names only the parameter")
assert_eq(404, call(LeaveRequestsController, :balance, user: admin, employee_id: 9999).status, "unknown employee -> 404")
assert_eq(404, call(LeaveRequestsController, :nonexistent_action, user: admin).status, "unknown action -> 404")
assert_eq(404, call(LeaveRequestsController, :require_authenticated_user!, user: admin).status, "private helper is not routable")

# 2. Id parsing is identical for models and controllers (StrictNat)
["5_0", " 5 ", "+5", "0x5", "5\n", "", "٥", "9" * 5000, 10**100_000, -1, 2.0, nil, [5], { "a" => 1 }].each do |bad_id|
  assert_raises(Employee::NotFoundError, /\AEmployee not found\z/, "Employee.find rejects #{bad_id.class}") { Employee.find(bad_id) }
  assert_raises(Document::NotFoundError, /\ADocument not found\z/, "Document.find rejects #{bad_id.class}") { Document.find(bad_id) }
end
assert_eq(2, Employee.find("2").id, "Employee.find accepts a base-10 string")
assert_eq(2, Employee.find(2).id, "Employee.find accepts an Integer")
assert_raises(Employee::DuplicateIdError, /Employee 2 already registered/, "Employee.register refuses a duplicate id") do
  Employee.new(id: 2, name: "Mallory", role_kind: :admin, department: "exec", tenure_months: 1, annual_leave_total: 1)
end
assert_eq("Bob", Employee.find(2).name, "failed duplicate registration does not replace the original")
assert_raises(ArgumentError, /id must be a non-negative Integer/, "negative id rejected at construction") do
  Employee.new(id: -1, name: "X", role_kind: :member, department: "eng", tenure_months: 1, annual_leave_total: 1, register_in_store: false)
end

assert_eq(10**12, StrictNat::NAT_MAX, "NAT_MAX")
assert_eq(10**12, StrictNat.parse("1000000000000", "n"), "NAT_MAX itself is accepted as a string")
assert_eq(10**12, StrictNat.parse(10**12, "n"), "NAT_MAX itself is accepted as an Integer")
assert_raises(StrictNat::InvalidError, /n must be between 0 and 1000000000000/, "above NAT_MAX (Integer)") { StrictNat.parse(10**12 + 1, "n") }
assert_raises(StrictNat::InvalidError, /n must be between 0 and 1000000000000/, "above NAT_MAX (String)") { StrictNat.parse("1000000000001", "n") }
assert_raises(StrictNat::InvalidError, /n must be between 0 and/, "negative Integer") { StrictNat.parse(-1, "n") }
started_at = Process.clock_gettime(Process::CLOCK_MONOTONIC)
assert_raises(StrictNat::InvalidError, /n must be between 0 and/, "enormous Integer") { StrictNat.parse(10**100_000, "n") }
assert_raises(StrictNat::InvalidError, /n must be a non-negative base-10 integer \(got String\)/, "enormous String") { StrictNat.parse("9" * 1_000_000, "n") }
assert_true(Process.clock_gettime(Process::CLOCK_MONOTONIC) - started_at < 1.0, "oversized numbers are rejected without big-number work")
assert_raises(StrictNat::InvalidError, /\An must be a non-negative base-10 integer \(got Float\)\z/, "type is named, value is not echoed") { StrictNat.parse(1.5, "n") }

# 3. LeaveRequestsController: balance visibility follows the Lean hierarchy
bal_resp = call(LeaveRequestsController, :balance, user: eng_member, "employee_id" => "2")
assert_eq(200, bal_resp.status, "balance status with string id")
assert_eq({ employee_id: 2, remaining_days: 5, carryover_days: 5 }, bal_resp.body, "balance body")
assert_eq(200, call(LeaveRequestsController, :balance, user: admin, employee_id: 3).status, "admin can inspect any member")
assert_eq(200, call(LeaveRequestsController, :balance, user: eng_mgr, employee_id: 2).status, "manager can inspect a member of the same department")

unknown_body = call(LeaveRequestsController, :balance, user: eng_member, employee_id: 9999).body
[
  [eng_member, 3, "member -> other member"],
  [finance_mgr, 2, "manager -> member of another department"],
  [eng_mgr, 1, "manager -> admin"],
  [eng_mgr, 8, "manager -> peer manager"],
  [eng_member, 6, "member -> own manager"]
].each do |viewer, target_id, label|
  resp = call(LeaveRequestsController, :balance, user: viewer, employee_id: target_id)
  assert_eq(404, resp.status, "balance hidden: #{label}")
  assert_eq(unknown_body, resp.body, "balance hidden is indistinguishable from unknown employee: #{label}")
end

# 4. create records a pending request for the owner only; it never moves the balance
audit_size_before_create = LeaveAuditLog.entries.size
evil_policy = PaidLeave::LeavePolicy.new(100, 0, true)
create_resp = call(
  LeaveRequestsController, :create, user: eng_member,
  "employee_id" => "2", "requested_days" => "3", policy: evil_policy
)
assert_eq(201, create_resp.status, "create returns 201")
assert_eq({ request_id: 1, status: "pending", requested_days: 3 }, create_resp.body, "create body is pending, not approved")
assert_eq(15, eng_member.leave_used, "create does not consume leave")
over_resp = call(LeaveRequestsController, :create, user: eng_member, employee_id: 2, requested_days: 6, policy: evil_policy)
assert_eq(422, over_resp.status, "insufficient balance status even when the caller injects an allow_negative policy")
assert_eq("insufficient_balance", over_resp.body[:reason], "insufficient balance reason")
tenure_resp = call(LeaveRequestsController, :create, user: new_hire, employee_id: 3, requested_days: 1)
assert_eq(422, tenure_resp.status, "insufficient tenure status")
assert_eq("insufficient_tenure", tenure_resp.body[:reason], "insufficient tenure reason")
assert_eq(
  [:leave_requested], LeaveAuditLog.entries.drop(audit_size_before_create).map(&:event),
  "only the successful request is audited as leave_requested"
)

# Nobody creates leave for someone else; the status only reveals what the caller may already see
assert_eq(403, call(LeaveRequestsController, :create, user: eng_mgr, employee_id: 2, requested_days: 1).status, "manager cannot request on behalf of a member")
assert_eq(403, call(LeaveRequestsController, :create, user: admin, employee_id: 2, requested_days: 1).status, "admin cannot request on behalf of a member")
assert_eq(404, call(LeaveRequestsController, :create, user: new_hire, employee_id: 2, requested_days: 1).status, "member cannot even see another member's leave")
assert_eq(15, eng_member.leave_used, "denied creates leave the balance untouched")

# Malformed or oversized numbers are rejected before any work is done
[-2, "5_0", " 5\n", "+5", 10**100_000, 10**12 + 1, "9" * 5000, 1.5, nil].each do |bad_days|
  resp = call(LeaveRequestsController, :create, user: eng_member, employee_id: 2, requested_days: bad_days)
  assert_eq(400, resp.status, "requested_days #{bad_days.inspect[0, 12]} rejected")
  assert_true(resp.body[:error].length < 120 && !resp.body[:error].include?("99999"), "error does not echo the input")
end
assert_eq(422, call(LeaveRequestsController, :create, user: eng_member, employee_id: 2, requested_days: 10**12).status, "NAT_MAX is a valid number (then rejected by balance)")

# Idempotency: a retried create returns the same request and never creates a second one
keyed = call(LeaveRequestsController, :create, user: eng_member, employee_id: 2, requested_days: 2, idempotency_key: "retry-1")
retried = call(LeaveRequestsController, :create, user: eng_member, employee_id: 2, requested_days: 2, idempotency_key: "retry-1")
assert_eq(201, keyed.status, "first keyed create")
assert_eq(200, retried.status, "retried keyed create")
assert_eq(keyed.body, retried.body, "retry returns the same request")
assert_eq(409, call(LeaveRequestsController, :create, user: eng_member, employee_id: 2, requested_days: 3, idempotency_key: "retry-1").status, "same key, different payload conflicts")
other_owner_key = call(LeaveRequestsController, :create, user: new_hire, employee_id: 3, requested_days: 1, idempotency_key: "retry-1")
assert_eq(422, other_owner_key.status, "idempotency keys are scoped per employee (Carol is evaluated on her own)")
["", "a b", "x" * 65, "ключ", 5, ["k"]].each do |bad_key|
  assert_eq(400, call(LeaveRequestsController, :create, user: eng_member, employee_id: 2, requested_days: 1, idempotency_key: bad_key).status, "bad idempotency_key #{bad_key.inspect[0, 12]}")
end

# 5. approve: separate approver, hierarchy from Lean, no self-approval, no double consumption
bobs_request_id = create_resp.body[:request_id]
approve_as = ->(user, request_id = bobs_request_id) { call(LeaveRequestsController, :approve, user: user, request_id: request_id) }

self_approval = approve_as.call(eng_member)
assert_eq(403, self_approval.status, "requester cannot approve their own request")
assert_eq(404, approve_as.call(new_hire).status, "peer member cannot approve (and cannot see it)")
assert_eq(404, approve_as.call(finance_mgr).status, "manager of another department cannot approve")
assert_eq(404, call(LeaveRequestsController, :approve, user: admin, request_id: 9999).status, "unknown request -> 404")
assert_eq(400, call(LeaveRequestsController, :approve, user: admin).status, "missing request_id -> 400")
assert_eq(15, eng_member.leave_used, "denied approvals leave the balance untouched")

audit_size_before_approve = LeaveAuditLog.entries.size
approved = approve_as.call(eng_mgr)
assert_eq(200, approved.status, "same-department manager approves a member's request")
assert_eq({ status: "approved", request_id: bobs_request_id, remaining_after: 2, leave_used: 18 }, approved.body, "approval body")
assert_eq(18, eng_member.leave_used, "approval consumes the days")
assert_eq(approved.body, approve_as.call(eng_mgr).body, "retried approval returns the recorded result")
assert_eq(approved.body, approve_as.call(admin).body, "approval by another authorized approver is also a no-op replay")
assert_eq(18, eng_member.leave_used, "replayed approvals do not consume again")
assert_eq(1, LeaveAuditLog.entries.drop(audit_size_before_approve).count { |e| e.event == :leave_approved }, "exactly one leave_approved audit entry")

# Rank: managers and admins are approved by admins only
managers_request = call(LeaveRequestsController, :create, user: eng_mgr, employee_id: 6, requested_days: 1).body.fetch(:request_id)
assert_eq(404, approve_as.call(other_eng_mgr, managers_request).status, "manager cannot approve a peer manager")
assert_eq(403, approve_as.call(eng_mgr, managers_request).status, "manager cannot approve their own request")
assert_eq(200, approve_as.call(admin, managers_request).status, "admin approves a manager's request")
admins_request = call(LeaveRequestsController, :create, user: admin, employee_id: 1, requested_days: 1).body.fetch(:request_id)
assert_eq(403, approve_as.call(admin, admins_request).status, "admin cannot approve their own request")
assert_eq(404, approve_as.call(eng_mgr, admins_request).status, "manager cannot approve an admin's request")
assert_eq(200, approve_as.call(other_admin, admins_request).status, "another admin approves an admin's request")

# The balance is checked again when approving
first_of_two = call(LeaveRequestsController, :create, user: eng_member, employee_id: 2, requested_days: 2).body.fetch(:request_id)
second_of_two = call(LeaveRequestsController, :create, user: eng_member, employee_id: 2, requested_days: 2).body.fetch(:request_id)
assert_eq(200, approve_as.call(eng_mgr, first_of_two).status, "first of two overlapping requests approved (2 of 2 remaining)")
over_approved = approve_as.call(eng_mgr, second_of_two)
assert_eq(422, over_approved.status, "second request no longer fits")
assert_eq("insufficient_balance", over_approved.body[:reason], "approval-time rejection reason")
assert_eq(20, eng_member.leave_used, "rejected approval consumes nothing")
assert_eq(0, eng_member.remaining_leave, "balance exhausted")

audit_events = LeaveAuditLog.entries
assert_true(audit_events.frozen? && audit_events.all?(&:frozen?), "audit log snapshots are immutable")
assert_true(!LeaveAuditLog.respond_to?(:reset!) && !LeaveAuditLog.respond_to?(:delete), "audit log is append-only")
assert_eq((1..audit_events.size).to_a, audit_events.map(&:sequence), "audit sequence is gap-free")
denial = audit_events.find { |e| e.event == :leave_access_denied && e.actor_id == 2 && e.detail == "approve" }
assert_true(!denial.nil? && denial.employee_id == 2 && denial.request_id == bobs_request_id, "self-approval attempt is audited with actor, subject and request")
assert_true(audit_events.any? { |e| e.event == :leave_approval_rejected && e.detail == "insufficient_balance" }, "rejected approval is audited")
assert_true(audit_events.any? { |e| e.event == :leave_access_denied && e.actor_id == 4 }, "cross-department attempt is audited")

# 6. Concurrency: 40 simultaneous approvals against 10 remaining days -> exactly 10 succeed
concurrent_owner = build_leave_owner(id: 20, annual_leave_total: 10)
request_ids = create_pending_requests(concurrent_owner, 40)
statuses = run_concurrently(40) do |i|
  call(LeaveRequestsController, :approve, user: admin, request_id: request_ids.fetch(i)).status
end
assert_eq(10, statuses.count(200), "exactly the remaining 10 requests are approved")
assert_eq(30, statuses.count(422), "all others are rejected")
assert_eq(10, concurrent_owner.leave_used, "leave_used equals the total, never above")

unlocked_owner = build_leave_owner(id: 21, annual_leave_total: 10, employee_class: UnlockedEmployee)
unlocked_request_ids = create_pending_requests(unlocked_owner, 40)
$race_rendezvous = Rendezvous.new(40)
unlocked_statuses = begin
  run_concurrently(40) do |i|
    call(LeaveRequestsController, :approve, user: admin, request_id: unlocked_request_ids.fetch(i)).status
  end
ensure
  $race_rendezvous = nil
end
# Missing the lock can either over-approve or lose updates. The observable
# control is that more than the locked capacity of requests are accepted; the
# counter value itself is scheduling-dependent (lost updates may leave it low).
assert_true(unlocked_statuses.count(200) > 10, "control: the same scenario exceeds locked capacity without the lock (#{unlocked_statuses.count(200)} approved, used=#{unlocked_owner.leave_used})")

# One request approved by 30 approvers at once consumes its days exactly once
shared_owner = build_leave_owner(id: 22, annual_leave_total: 10)
shared_request_id = call(LeaveRequestsController, :create, user: shared_owner, employee_id: 22, requested_days: 3).body.fetch(:request_id)
audit_size_before_race = LeaveAuditLog.entries.size
race_responses = run_concurrently(30) do |i|
  call(LeaveRequestsController, :approve, user: i.even? ? admin : other_admin, request_id: shared_request_id)
end
assert_eq([200], race_responses.map(&:status).uniq, "every concurrent approval of one request answers 200")
assert_eq(1, race_responses.map(&:body).uniq.size, "all answers are identical")
assert_eq(3, shared_owner.leave_used, "the days are consumed once")
assert_eq(1, LeaveAuditLog.entries.drop(audit_size_before_race).count { |e| e.event == :leave_approved }, "one approval audited")

# One idempotency key sent 30 times at once creates one request
key_owner = build_leave_owner(id: 23, annual_leave_total: 10)
key_responses = run_concurrently(30) do
  call(LeaveRequestsController, :create, user: key_owner, employee_id: 23, requested_days: 1, idempotency_key: "burst")
end
assert_eq(1, key_responses.count { |r| r.status == 201 }, "exactly one create wins")
assert_eq(29, key_responses.count { |r| r.status == 200 }, "the rest are replays")
assert_eq(1, key_responses.map { |r| r.body[:request_id] }.uniq.size, "all point at the same request")

# 7. PayrollController (authorizes BEFORE validating inputs, server-side tax/rate)
pay_ok = call(
  PayrollController, :calculate, user: finance_mgr,
  employee_id: 2, overtime_hours: "10", tax_percent: 0, overtime_rate: 99_999, deduction: 15_000
)
assert_eq(200, pay_ok.status, "finance manager payroll status")
# Server policy: tax 20% (the tax_percent param is ignored), part-time uses the employee's own hourly rate
assert_eq({ employee_id: 2, gross_pay: 145_000, tax_amount: 29_000, net_pay: 101_000 }, pay_ok.body, "part-time payslip ignores caller tax/rate")
assert_eq(200, call(PayrollController, :calculate, user: admin, employee_id: 2).status, "admin can run payroll")

assert_eq(403, call(PayrollController, :calculate, user: eng_member, employee_id: 2, overtime_hours: -1).status, "member gets 403 before validation")
assert_eq(403, call(PayrollController, :calculate, user: eng_mgr, employee_id: 2).status, "manager of another department gets 403")
assert_eq(400, call(PayrollController, :calculate, user: finance_mgr, employee_id: 2, overtime_hours: -1).status, "negative overtime rejected")
assert_eq(404, call(PayrollController, :calculate, user: finance_mgr, employee_id: 9999).status, "unknown payroll target -> 404")
assert_eq(400, call(PayrollController, :calculate, user: finance_mgr).status, "missing employee_id -> 400")
assert_eq(403, call(PayrollController, :calculate, user: finance_mgr, employee_id: 2, overtime_hours: 1_000_000).status, "gross above the ledger limit is forbidden")
assert_eq(403, call(PayrollController, :calculate, user: finance_mgr, employee_id: 2, overtime_hours: "1000000000000").status, "NAT_MAX overtime parses, then the limit applies")
[10**12 + 1, 10**100_000, "9" * 5000, "1000000000001"].each do |bad_hours|
  resp = call(PayrollController, :calculate, user: finance_mgr, employee_id: 2, overtime_hours: bad_hours)
  assert_eq(400, resp.status, "overtime_hours #{bad_hours.inspect[0, 12]} rejected")
  assert_true(resp.body[:error].length < 120, "payroll error stays short")
end
assert_eq(400, call(PayrollController, :calculate, user: finance_mgr, employee_id: 2, deduction: 10**12 + 1).status, "deduction above NAT_MAX rejected")

Employee.new(
  id: 5, name: "Eve", role_kind: :member, department: "eng",
  tenure_months: 12, annual_leave_total: 10, leave_used: 0,
  employment_kind: :part_time, base_monthly: 100_000, hourly_rate: -50
)
# Corrupted server-side data is a bug, not bad input: it must surface as an error (500), not a 400.
assert_raises(ArgumentError, /non-negative Integer/, "corrupted server employee data raises ArgumentError") do
  call(PayrollController, :calculate, user: finance_mgr, employee_id: 5, overtime_hours: 1, deduction: 0)
end

# 8. DocumentsController: unreadable documents do not exist for the caller; amounts come from the document
Document.new(id: 10, title: "Q4 Budget", department: "finance", archived: false, approval_limit: 500_000, amount: 300_000)
Document.new(id: 11, title: "2023 Audit", department: "finance", archived: true, approval_limit: 500_000, amount: 1)
Document.new(id: 12, title: "Big Purchase", department: "finance", archived: false, approval_limit: 500_000, amount: 600_000)
Document.new(id: 13, title: "At the limit", department: "finance", archived: false, approval_limit: 500_000, amount: 500_000)
Document.new(id: 14, title: "Just over", department: "finance", archived: false, approval_limit: 500_000, amount: 500_001)
assert_raises(Document::DuplicateIdError, /Document 10 already registered/, "Document.register refuses a duplicate id") do
  Document.new(id: 10, title: "Hijack", department: "eng")
end
assert_eq("Q4 Budget", Document.find(10).title, "failed duplicate registration does not replace the original")

approve_doc = ->(user, id, **extra) { call(DocumentsController, :perform, user: user, document_id: id, action_type: "approve", **extra) }
assert_eq(200, approve_doc.call(finance_mgr, "10").status, "manager approves within the limit (string id)")
assert_eq(403, approve_doc.call(finance_mgr, 12).status, "manager blocked above approval_limit")
assert_eq(200, approve_doc.call(finance_mgr, 13).status, "amount == limit is allowed")
assert_eq(403, approve_doc.call(finance_mgr, 14).status, "amount == limit + 1 is refused")
assert_eq(200, approve_doc.call(finance_mgr, 10, amount: 999_999_999).status, "caller-supplied amount is ignored (cannot be raised)")
assert_eq(403, approve_doc.call(finance_mgr, 12, amount: 1).status, "caller-supplied amount is ignored (cannot be lowered)")
assert_eq(403, call(DocumentsController, :perform, user: finance_mgr, document_id: 10, action_type: "delete").status, "manager cannot delete (Lean theorem)")
assert_eq(404, approve_doc.call(eng_member, 10).status, "member of another department sees nothing")

spoofed_doc = Document.new(id: 9999, title: "Spoof", department: "finance", archived: false, approval_limit: 999_999, register_in_store: false)
spoof_resp = approve_doc.call(admin, 11, document: spoofed_doc)
assert_eq(403, spoof_resp.status, "even admin cannot approve a stored archived document (Lean theorem)")
assert_eq(200, call(DocumentsController, :perform, user: admin, document_id: 11, action_type: "read").status, "admin can always read (Lean theorem)")

missing_doc = call(DocumentsController, :perform, user: eng_member, document_id: 4242, action_type: "read")
assert_eq(404, missing_doc.status, "unknown document -> 404")
[
  [eng_member, 10, "member of another department"],
  [new_hire, 10, "another member of another department"],
  [eng_mgr, 10, "manager of another department"],
  [eng_mgr, 11, "manager of another department, archived"]
].each do |viewer, id, label|
  %w[read approve delete bogus].each do |action_type|
    resp = call(DocumentsController, :perform, user: viewer, document_id: id, action_type: action_type)
    assert_eq(404, resp.status, "#{label}: #{action_type} -> 404, same as a missing document")
    assert_eq(missing_doc.body, resp.body, "#{label}: #{action_type} body matches the missing-document body")
  end
end
finance_member = Employee.new(
  id: 9, name: "Ivan", role_kind: :member, department: "finance", tenure_months: 12, annual_leave_total: 10
)
assert_eq(404, call(DocumentsController, :perform, user: finance_member, document_id: 11, action_type: "read").status, "member cannot read an archived document of their own department")
assert_eq(200, call(DocumentsController, :perform, user: finance_member, document_id: 10, action_type: "read").status, "member can read a live document of their own department")
assert_eq(403, approve_doc.call(finance_member, 10).status, "member can read but not approve")
assert_eq(400, call(DocumentsController, :perform, user: finance_mgr, document_id: 10, action_type: "bogus").status, "readable document with an unknown action -> 400")
assert_eq(400, call(DocumentsController, :perform, user: finance_mgr, document_id: 10).status, "readable document without action_type -> 400")

giant_action = "x" * 5000
res_giant = call(DocumentsController, :perform, user: admin, document_id: 11, action_type: giant_action)
assert_eq(400, res_giant.status, "invalid giant action_type rejected")
assert_eq({ error: "unknown action_type" }, res_giant.body, "error does not echo the 5000-char payload")
assert_eq(404, call(DocumentsController, :perform, user: admin, document_id: "1_0", action_type: "read").status, "underscore id -> 404")

# 9. Department names are normalized once at the boundary; Lean itself compares byte-exactly
{
  "finance" => "finance", "Finance" => "finance", "  FINANCE\t\n" => "finance",
  "\u3000Finance\u3000" => "finance", "ＦＩＮＡＮＣＥ" => "finance", "日本語 部" => "日本語 部", "ﾃｽﾄ" => "テスト"
}.each do |raw, expected|
  assert_eq(expected, DepartmentName.normalize(raw, "department"), "DepartmentName.normalize(#{raw.inspect})")
end
assert_true(DepartmentName.normalize("Finance", "department").frozen?, "normalized department is frozen")
[nil, 5, :finance, ["finance"], "", "   ", "\u3000\t", "fin\xFFance", "finance".b, "finance".encode("UTF-16LE")].each do |bad_department|
  expected_message = bad_department.is_a?(String) && bad_department.valid_encoding? && bad_department.encoding == Encoding::UTF_8 ? /\Adepartment must not be blank\z/ : /\Adepartment must be a valid UTF-8 String\z/
  assert_raises(DepartmentName::InvalidError, expected_message, "DepartmentName.normalize rejects #{bad_department.inspect}") do
    DepartmentName.normalize(bad_department, "department")
  end
end
assert_raises(DepartmentName::InvalidError, /\Adepartment must not be blank\z/, "Employee rejects a blank department") do
  Employee.new(id: 9030, name: "Blank", role_kind: :member, department: " ", tenure_months: 1, annual_leave_total: 1, register_in_store: false)
end
assert_raises(DepartmentName::InvalidError, /\Adepartment must be a valid UTF-8 String\z/, "Document rejects a nil department") do
  Document.new(id: 9030, title: "No dept", department: nil, register_in_store: false)
end

noisy_finance_mgr = Employee.new(
  id: 9020, name: "Noisy", role_kind: :manager, department: "\u3000ＦＩＮＡＮＣＥ ", tenure_months: 12, annual_leave_total: 10
)
assert_eq("finance", noisy_finance_mgr.department, "Employee stores the normalized department")
assert_eq(Authorization::Role::Manager.new("finance"), noisy_finance_mgr.to_verified_role, "verified role carries the normalized department")
noisy_finance_doc = Document.new(id: 9015, title: "Noisy dept", department: " Finance\t", archived: false, approval_limit: 100, amount: 100)
assert_eq("finance", noisy_finance_doc.department, "Document stores the normalized department")
assert_eq(200, approve_doc.call(noisy_finance_mgr, 9015).status, "differently written department names meet at the same Lean department")
assert_eq(200, approve_doc.call(finance_mgr, 9015).status, "a manager registered as 'finance' can approve the noisy document")

# A value that skipped the boundary is a different department to Lean (it does not fall back to a looser match).
unnormalized_resource = Authorization::Resource.new("Finance ", false, 100)
assert_eq(false, Authorization.authorize(finance_mgr.to_verified_role, Authorization::Action::Read.new, unnormalized_resource), "Lean does not match an unnormalized department")
assert_eq(false, Authorization.authorize(Authorization::Role::Manager.new("Finance"), Authorization::Action::Read.new, noisy_finance_doc.to_verified_resource), "Lean does not match an unnormalized role department")
assert_eq(true, Authorization.authorize(noisy_finance_mgr.to_verified_role, Authorization::Action::Read.new, noisy_finance_doc.to_verified_resource), "normalized values match")
noisy_eng_member = Employee.new(
  id: 9021, name: "NoisyMember", role_kind: :member, department: " ENG ", tenure_months: 12, annual_leave_total: 10
)
assert_eq(true, Authorization.supervises(eng_mgr.to_verified_role, noisy_eng_member.to_verified_role), "supervision uses the normalized department")
assert_eq(200, call(LeaveRequestsController, :balance, user: eng_mgr, employee_id: 9021).status, "manager sees a member whose department was written differently")
assert_eq(404, call(LeaveRequestsController, :balance, user: finance_mgr, employee_id: 9021).status, "manager of another department still cannot")

puts "RAILS INTEGRATION TESTS PASSED (#{@count} assertions)."
