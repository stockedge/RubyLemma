# frozen_string_literal: true

# Neutral feature implementations used by W-RF02.2 independent defect-class
# tests. The normative requirements and expected outcomes live in
# rails_formal/defects/priority_classes.json and the independent test file; this
# fixture encodes no customer, tenant, or proprietary rule.

require "active_record"

module PriorityDefectFeatures
  module_function

  def reset_schema!
    ActiveRecord::Schema.verbose = false
    ActiveRecord::Schema.define do
      create_table :pd_members, force: true do |t|
        t.integer :tenant_id, null: false
        t.string :role, null: false
        t.string :department, null: false
        t.string :name, null: false
      end
      create_table :pd_tenant_records, force: true do |t|
        t.integer :tenant_id
        t.string :body, null: false
        t.integer :version, null: false, default: 0
      end
      create_table :pd_accounts, force: true do |t|
        t.integer :tenant_id, null: false
        t.integer :balance, null: false
      end
      create_table :pd_leave_requests, force: true do |t|
        t.integer :tenant_id, null: false
        t.integer :account_id, null: false
        t.integer :requester_id, null: false
        t.integer :days, null: false
        t.integer :approved_by_id
        t.string :status, null: false, default: "pending"
      end
      create_table :pd_audit_entries, force: true do |t|
        t.integer :tenant_id, null: false
        t.integer :account_id, null: false
        t.string :event, null: false
        t.integer :request_id
      end
      create_table :pd_idempotent_writes, force: true do |t|
        t.integer :tenant_id, null: false
        t.string :idempotency_key, null: false
        t.string :payload, null: false
        t.integer :writes, null: false, default: 0
      end
      add_index :pd_idempotent_writes, %i[tenant_id idempotency_key], unique: true,
                name: "idx_pd_idempotent_writes_key"
      create_table :pd_work_items, force: true do |t|
        t.integer :tenant_id, null: false
        t.string :label, null: false
      end
      create_table :pd_background_jobs, force: true do |t|
        t.integer :tenant_id, null: false
        t.integer :work_item_id, null: false
        t.string :kind, null: false
      end
      create_table :pd_cache_entries, force: true do |t|
        t.string :entry_key, null: false
        t.integer :value, null: false
        t.integer :version, null: false
      end
      add_index :pd_cache_entries, :entry_key, unique: true, name: "idx_pd_cache_entries_key"
    end
  end

  class Member < ActiveRecord::Base
    self.table_name = "pd_members"
  end

  class TenantRecord < ActiveRecord::Base
    self.table_name = "pd_tenant_records"
  end

  class Account < ActiveRecord::Base
    self.table_name = "pd_accounts"
    validates :balance, numericality: { greater_than_or_equal_to: 0 }
  end

  class LeaveRequest < ActiveRecord::Base
    self.table_name = "pd_leave_requests"
  end

  class AuditEntry < ActiveRecord::Base
    self.table_name = "pd_audit_entries"
  end

  class IdempotentWrite < ActiveRecord::Base
    self.table_name = "pd_idempotent_writes"
  end

  class WorkItem < ActiveRecord::Base
    self.table_name = "pd_work_items"
    after_commit :enqueue_background_job, on: :create

    def enqueue_background_job
      BackgroundJob.create!(tenant_id: tenant_id, work_item_id: id, kind: "work_item_created")
    end
  end

  class BackgroundJob < ActiveRecord::Base
    self.table_name = "pd_background_jobs"
  end

  class CacheEntry < ActiveRecord::Base
    self.table_name = "pd_cache_entries"
  end

  def update_tenant_record(actor:, record_id:, body:)
    record = TenantRecord.find_by(id: record_id)
    return { "status" => "not_found", "allowed" => false } unless record

    if record.tenant_id.nil? || record.tenant_id != actor.tenant_id
      return { "status" => "forbidden", "allowed" => false, "record" => record_snapshot(record) }
    end

    record.update!(body: body, version: record.version + 1)
    { "status" => "ok", "allowed" => true, "record" => record_snapshot(record.reload) }
  end

  def record_snapshot(record)
    { "id" => record.id, "tenant_id" => record.tenant_id, "body" => record.body, "version" => record.version }
  end

  def visible_tenant_records(actor:)
    TenantRecord.where(tenant_id: actor.tenant_id)
  end

  def update_visible_tenant_records(actor:, body:)
    TenantRecord.where(tenant_id: actor.tenant_id).update_all(["body = ?", body])
  end

  def authorized_to_approve?(actor, owner)
    return false if actor.id == owner.id

    actor.role == "admin" ||
      (actor.role == "manager" && owner.role == "member" && actor.department == owner.department)
  end

  def approve_leave_request!(actor:, request_id:)
    request = LeaveRequest.find(request_id)
    owner = Member.find(request.requester_id)
    unless authorized_to_approve?(actor, owner)
      return { "status" => "forbidden", "allowed" => false, "debited" => false }
    end

    ActiveRecord::Base.transaction do
      request.lock!
      if request.approved_by_id
        return { "status" => "replayed", "allowed" => true, "debited" => false,
                 "request_id" => request.id, "approved_by_id" => request.approved_by_id }
      end

      if request.days <= 0
        AuditEntry.create!(tenant_id: request.tenant_id, account_id: request.account_id,
                           event: "leave_approval_rejected", request_id: request.id)
        return { "status" => "rejected", "allowed" => true, "debited" => false, "reason" => "non_positive_days" }
      end

      changed = Account.where(id: request.account_id).where("balance >= ?", request.days)
                       .update_all(["balance = balance - ?", request.days])
      if changed == 1
        request.update!(approved_by_id: actor.id, status: "approved")
        AuditEntry.create!(tenant_id: request.tenant_id, account_id: request.account_id,
                           event: "leave_approved", request_id: request.id)
        { "status" => "approved", "allowed" => true, "debited" => true,
          "request_id" => request.id, "approved_by_id" => actor.id }
      else
        AuditEntry.create!(tenant_id: request.tenant_id, account_id: request.account_id,
                           event: "leave_approval_rejected", request_id: request.id)
        { "status" => "rejected", "allowed" => true, "debited" => false, "reason" => "insufficient_balance" }
      end
    end
  end

  def write_request_and_audit!(tenant_id:, account_id:, requester_id:, days:, inject_failure:)
    request = nil
    ActiveRecord::Base.transaction do
      request = LeaveRequest.create!(tenant_id: tenant_id, account_id: account_id,
                                     requester_id: requester_id, days: days, status: "pending")
      AuditEntry.create!(tenant_id: tenant_id, account_id: account_id,
                         event: "leave_requested", request_id: request.id)
      raise "injected transaction failure" if inject_failure
    end
    request
  end

  def idempotent_write!(tenant_id:, idempotency_key:, payload:)
    ActiveRecord::Base.transaction do
      existing = IdempotentWrite.lock.find_by(tenant_id: tenant_id, idempotency_key: idempotency_key)
      if existing
        return { "status" => "replayed", "wrote" => false, "id" => existing.id, "writes" => existing.writes }
      end

      record = IdempotentWrite.create!(tenant_id: tenant_id, idempotency_key: idempotency_key,
                                       payload: payload, writes: 1)
      AuditEntry.create!(tenant_id: tenant_id, account_id: 0, event: "idempotent_written", request_id: nil)
      { "status" => "created", "wrote" => true, "id" => record.id, "writes" => record.writes }
    end
  end

  def commit_work_item!(tenant_id:, label:, inject_failure:)
    item = nil
    ActiveRecord::Base.transaction do
      item = WorkItem.create!(tenant_id: tenant_id, label: label)
      AuditEntry.create!(tenant_id: tenant_id, account_id: 0, event: "work_item_created", request_id: nil)
      raise "injected commit failure" if inject_failure
    end
    item
  end

  def read_cached_balance(account_id)
    key = "account:#{account_id}:balance"
    entry = CacheEntry.find_by(entry_key: key)
    return entry.value if entry

    value = Account.find(account_id).balance
    CacheEntry.create!(entry_key: key, value: value, version: 1)
    value
  end

  def debit_account_and_invalidate_cache!(account_id:, amount:)
    raise ArgumentError, "amount must be positive" unless amount.is_a?(Integer) && amount.positive?

    ActiveRecord::Base.transaction do
      account = Account.lock.find(account_id)
      raise ArgumentError, "insufficient balance" if amount > account.balance

      account.update!(balance: account.balance - amount)
      CacheEntry.where(entry_key: "account:#{account_id}:balance").delete_all
    end
    true
  end
end
