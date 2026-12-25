# frozen_string_literal: true

class CreateApprovalRequests < ActiveRecord::Migration[8.0]
  def change
    create_table :approval_requests do |t|
      t.string :tenant_key, null: false
      t.integer :amount, null: false
      t.string :status, null: false
    end
  end
end
