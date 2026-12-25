# frozen_string_literal: true

class CreateApprovalWorkflow < ActiveRecord::Migration[8.0]
  def change
    create_table :tenants do |t|
      t.string :key, null: false
    end
    create_table :users do |t|
      t.string :tenant_key, null: false
      t.string :role, null: false
      t.string :name, null: false
    end
    create_table :approval_requests do |t|
      t.string :tenant_key, null: false
      t.integer :requester_id, null: false
      t.integer :amount, null: false
      t.string :status, null: false
      t.integer :approved_by_id
    end
    create_table :audit_events do |t|
      t.string :tenant_key, null: false
      t.integer :actor_id, null: false
      t.integer :request_id, null: false
      t.string :event, null: false
    end
    create_table :sync_records do |t|
      t.string :tenant_key, null: false
      t.integer :request_id, null: false
      t.string :status, null: false
    end
    add_index :sync_records, %i[tenant_key request_id], unique: true
  end
end
