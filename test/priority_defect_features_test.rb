# frozen_string_literal: true

# W-RF02.2 independent neutral tests for the ten priority Rails defect classes.
# Expected outcomes come from the approved normative requirements in
# rails_formal/defects/priority_classes.json (authored from issue #199
# W-RF02.2), not from reverse-engineering the fixture implementation.

require "fileutils"
require "minitest/autorun"
require "tmpdir"
require "active_record"

require_relative "fixtures/priority_defects/neutral_feature_app/app"

class PriorityDefectFeaturesTest < Minitest::Test
  F = PriorityDefectFeatures

  def setup
    @tmpdir = Dir.mktmpdir("priority-defect-features-")
    @database = File.join(@tmpdir, "features.sqlite3")
    ActiveRecord::Base.establish_connection(
      adapter: "sqlite3", database: @database, pool: 5, timeout: 5000
    )
    ActiveRecord::Base.connection.execute("PRAGMA busy_timeout = 5000")
    F.reset_schema!
  end

  def teardown
    ActiveRecord::Base.connection_handler.clear_all_connections!
    FileUtils.remove_entry(@tmpdir) if @tmpdir && Dir.exist?(@tmpdir)
  rescue StandardError
    nil
  end

  def member(tenant_id:, role:, department:, name:)
    F::Member.create!(tenant_id: tenant_id, role: role, department: department, name: name)
  end

  def test_authorization_omission_denies_unauthorized_member_and_preserves_state
    owner = member(tenant_id: 1, role: "member", department: "eng", name: "Owner")
    unauthorized = member(tenant_id: 1, role: "member", department: "eng", name: "Peer")
    manager = member(tenant_id: 1, role: "manager", department: "eng", name: "Manager")
    account = F::Account.create!(tenant_id: 1, balance: 1)
    request = F::LeaveRequest.create!(tenant_id: 1, account_id: account.id, requester_id: owner.id,
                                      days: 1, status: "pending")

    denied = F.approve_leave_request!(actor: unauthorized, request_id: request.id)
    assert_equal "forbidden", denied["status"]
    assert_equal false, denied["allowed"]
    assert_equal false, denied["debited"]
    assert_nil request.reload.approved_by_id
    assert_equal "pending", request.status
    assert_equal 1, account.reload.balance
    assert_equal 0, F::AuditEntry.count

    allowed = F.approve_leave_request!(actor: manager, request_id: request.id)
    assert_equal "approved", allowed["status"]
    assert_equal true, allowed["debited"]
    assert_equal manager.id, request.reload.approved_by_id
    assert_equal 0, account.reload.balance
  end

  def test_tenant_boundary_member_of_tenant_a_cannot_update_tenant_b_record
    actor = member(tenant_id: 1, role: "member", department: "eng", name: "TenantAMember")
    foreign = F::TenantRecord.create!(tenant_id: 2, body: "tenant-b-original", version: 4)
    before = { "id" => foreign.id, "tenant_id" => 2, "body" => "tenant-b-original", "version" => 4 }

    denied = F.update_tenant_record(actor: actor, record_id: foreign.id, body: "tampered-by-a")
    assert_equal "forbidden", denied["status"]
    assert_equal false, denied["allowed"]
    record = F::TenantRecord.find(foreign.id)
    assert_equal before, { "id" => record.id, "tenant_id" => record.tenant_id,
                           "body" => record.body, "version" => record.version }

    own = F::TenantRecord.create!(tenant_id: 1, body: "tenant-a-original", version: 0)
    allowed = F.update_tenant_record(actor: actor, record_id: own.id, body: "tenant-a-updated")
    assert_equal "ok", allowed["status"]
    assert_equal true, allowed["allowed"]
    assert_equal "tenant-a-updated", own.reload.body
    assert_equal 1, own.version
  end

  def test_scope_null_tenant_query_excludes_other_tenants_and_null_rows
    actor = member(tenant_id: 1, role: "member", department: "eng", name: "TenantAMember")
    own = F::TenantRecord.create!(tenant_id: 1, body: "a-original", version: 0)
    other = F::TenantRecord.create!(tenant_id: 2, body: "b-original", version: 0)
    orphan = F::TenantRecord.create!(tenant_id: nil, body: "null-original", version: 0)

    visible = F.visible_tenant_records(actor: actor).order(:id).pluck(:id)
    assert_equal [own.id], visible
    refute_includes visible, other.id
    refute_includes visible, orphan.id

    changed = F.update_visible_tenant_records(actor: actor, body: "a-scoped")
    assert_equal 1, changed
    assert_equal "a-scoped", own.reload.body
    assert_equal "b-original", other.reload.body
    assert_equal "null-original", orphan.reload.body
  end

  def test_boundary_value_allows_exact_balance_and_rejects_zero_or_over_balance
    owner = member(tenant_id: 1, role: "member", department: "eng", name: "Owner")
    manager = member(tenant_id: 1, role: "manager", department: "eng", name: "Manager")
    account = F::Account.create!(tenant_id: 1, balance: 3)
    zero = F::LeaveRequest.create!(tenant_id: 1, account_id: account.id, requester_id: owner.id,
                                   days: 0, status: "pending")
    over = F::LeaveRequest.create!(tenant_id: 1, account_id: account.id, requester_id: owner.id,
                                   days: 4, status: "pending")
    exact = F::LeaveRequest.create!(tenant_id: 1, account_id: account.id, requester_id: owner.id,
                                    days: 3, status: "pending")

    zero_result = F.approve_leave_request!(actor: manager, request_id: zero.id)
    assert_equal "rejected", zero_result["status"]
    assert_equal false, zero_result["debited"]
    assert_equal 3, account.reload.balance

    over_result = F.approve_leave_request!(actor: manager, request_id: over.id)
    assert_equal "rejected", over_result["status"]
    assert_equal false, over_result["debited"]
    assert_equal 3, account.reload.balance

    exact_result = F.approve_leave_request!(actor: manager, request_id: exact.id)
    assert_equal "approved", exact_result["status"]
    assert_equal true, exact_result["debited"]
    assert_equal 0, account.reload.balance
  end

  def test_double_approval_debits_balance_once_and_replays
    owner = member(tenant_id: 1, role: "member", department: "eng", name: "Owner")
    manager = member(tenant_id: 1, role: "manager", department: "eng", name: "Manager")
    account = F::Account.create!(tenant_id: 1, balance: 2)
    request = F::LeaveRequest.create!(tenant_id: 1, account_id: account.id, requester_id: owner.id,
                                      days: 2, status: "pending")

    first = F.approve_leave_request!(actor: manager, request_id: request.id)
    second = F.approve_leave_request!(actor: manager, request_id: request.id)
    assert_equal "approved", first["status"]
    assert_equal true, first["debited"]
    assert_equal "replayed", second["status"]
    assert_equal false, second["debited"]
    assert_equal 0, account.reload.balance
    assert_equal manager.id, request.reload.approved_by_id
    assert_equal 1, F::AuditEntry.where(event: "leave_approved").count
  end

  def test_partial_commit_rollback_reverts_business_and_audit_rows
    owner = member(tenant_id: 1, role: "member", department: "eng", name: "Owner")
    account = F::Account.create!(tenant_id: 1, balance: 5)
    raised = false
    begin
      F.write_request_and_audit!(tenant_id: 1, account_id: account.id, requester_id: owner.id,
                                 days: 1, inject_failure: true)
    rescue RuntimeError => error
      raise unless error.message == "injected transaction failure"

      raised = true
    end
    assert raised
    assert_equal 0, F::LeaveRequest.count
    assert_equal 0, F::AuditEntry.count

    control = F.write_request_and_audit!(tenant_id: 1, account_id: account.id, requester_id: owner.id,
                                         days: 1, inject_failure: false)
    assert_equal 1, F::LeaveRequest.count
    assert_equal 1, F::AuditEntry.count
    assert_equal "pending", control.reload.status
  end

  def test_retry_duplication_duplicate_idempotency_key_updates_db_once
    writes = []
    observer = lambda do |_name, _started, _finished, _id, payload|
      next if payload[:name].to_s == "SCHEMA"

      sql = payload[:sql].to_s
      if sql.match?(/\A\s*(?:INSERT|UPDATE|DELETE)\b/i) && sql.include?("pd_idempotent_writes")
        writes << sql
      end
    end

    first = nil
    second = nil
    ActiveSupport::Notifications.subscribed(observer, "sql.active_record") do
      first = F.idempotent_write!(tenant_id: 1, idempotency_key: "key-123", payload: "same-payload")
      second = F.idempotent_write!(tenant_id: 1, idempotency_key: "key-123", payload: "same-payload")
    end

    assert_equal "created", first["status"]
    assert_equal true, first["wrote"]
    assert_equal "replayed", second["status"]
    assert_equal false, second["wrote"]
    assert_equal first["id"], second["id"]
    assert_equal 1, F::IdempotentWrite.count
    assert_equal 1, F::IdempotentWrite.find(first["id"]).writes
    assert_equal 1, F::AuditEntry.where(event: "idempotent_written").count
    assert_equal 1, writes.length, "duplicate idempotency key must perform exactly one DB write: #{writes.inspect}"
  end

  def test_toctou_race_balance_one_two_concurrent_requests_approve_at_most_one
    owner = member(tenant_id: 1, role: "member", department: "eng", name: "Owner")
    manager = member(tenant_id: 1, role: "manager", department: "eng", name: "Manager")
    account = F::Account.create!(tenant_id: 1, balance: 1)
    requests = [
      F::LeaveRequest.create!(tenant_id: 1, account_id: account.id, requester_id: owner.id,
                              days: 1, status: "pending"),
      F::LeaveRequest.create!(tenant_id: 1, account_id: account.id, requester_id: owner.id,
                              days: 1, status: "pending")
    ]

    start = Queue.new
    outcomes = Queue.new
    threads = requests.map do |request|
      Thread.new do
        ActiveRecord::Base.connection_pool.with_connection do
          ActiveRecord::Base.connection.execute("PRAGMA busy_timeout = 5000")
          actor = F::Member.find(manager.id)
          start.pop
          begin
            outcomes << F.approve_leave_request!(actor: actor, request_id: request.id)
          rescue StandardError => error
            outcomes << { "status" => "error", "error_class" => error.class.name, "error" => error.message }
          end
        end
      end
    end
    requests.length.times { start << true }
    threads.each(&:join)

    results = []
    results << outcomes.pop until outcomes.empty?
    assert results.none? { |row| row["status"] == "error" }, "concurrent workers errored: #{results.inspect}"
    approved = results.count { |row| row["status"] == "approved" }
    assert_operator approved, :<=, 1, "at most one concurrent approval may succeed: #{results.inspect}"
    assert_equal 1, approved, "the available balance should be granted once: #{results.inspect}"
    approved_days = F::LeaveRequest.where.not(approved_by_id: nil).sum(:days)
    assert_operator approved_days, :<=, 1
    balance = F::Account.find(account.id).balance
    assert_operator balance, :>=, 0
    assert_equal 1 - approved_days, balance
    assert_equal approved, F::AuditEntry.where(event: "leave_approved").count
  end

  def test_callback_job_commit_failure_enqueues_no_job
    raised = false
    begin
      F.commit_work_item!(tenant_id: 1, label: "rollback-only", inject_failure: true)
    rescue RuntimeError => error
      raise unless error.message == "injected commit failure"

      raised = true
    end
    assert raised
    assert_equal 0, F::WorkItem.count
    assert_equal 0, F::AuditEntry.count
    assert_equal 0, F::BackgroundJob.count

    item = F.commit_work_item!(tenant_id: 1, label: "committed", inject_failure: false)
    assert_equal 1, F::WorkItem.count
    assert_equal 1, F::AuditEntry.count
    assert_equal 1, F::BackgroundJob.count
    job = F::BackgroundJob.first
    assert_equal item.id, job.work_item_id
    assert_equal "work_item_created", job.kind
  end

  def test_cache_invalidation_read_after_write_observes_new_balance
    account = F::Account.create!(tenant_id: 1, balance: 3)
    assert_equal 3, F.read_cached_balance(account.id)
    assert_equal 3, F::CacheEntry.find_by(entry_key: "account:#{account.id}:balance").value

    F.debit_account_and_invalidate_cache!(account_id: account.id, amount: 1)
    assert_equal 2, F::Account.find(account.id).balance
    assert_equal 0, F::CacheEntry.where(entry_key: "account:#{account.id}:balance").count
    observed = F.read_cached_balance(account.id)
    assert_equal 2, observed
    refute_equal 3, observed
    assert_equal 2, F::CacheEntry.find_by(entry_key: "account:#{account.id}:balance").value
  end
end
