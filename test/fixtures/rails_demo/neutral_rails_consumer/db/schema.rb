# frozen_string_literal: true

ActiveRecord::Schema.define do
  create_table :tenants, force: true do |t|
    t.string :key, null: false
  end

  create_table :users, force: true do |t|
    t.string :tenant_key, null: false
    t.string :role, null: false
    t.string :name, null: false
  end

  create_table :approval_requests, force: true do |t|
    t.string :tenant_key, null: false
    t.integer :requester_id, null: false
    t.integer :amount, null: false
    t.string :status, null: false
    t.integer :approved_by_id
  end

  create_table :audit_events, force: true do |t|
    t.string :tenant_key, null: false
    t.integer :actor_id, null: false
    t.integer :request_id, null: false
    t.string :event, null: false
  end

  create_table :sync_records, force: true do |t|
    t.string :tenant_key, null: false
    t.integer :request_id, null: false
    t.string :status, null: false
  end

  add_index :approval_requests, %i[tenant_key id], unique: true, name: "idx_approval_requests_tenant_id"
  add_index :sync_records, %i[tenant_key request_id], unique: true, name: "idx_sync_records_tenant_request"
end
