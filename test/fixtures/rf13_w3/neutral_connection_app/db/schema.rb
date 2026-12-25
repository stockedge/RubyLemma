# frozen_string_literal: true

ActiveRecord::Schema[8.0].define(version: 2026_12_15_000001) do
  create_table "approval_requests", force: :cascade do |t|
    t.string "tenant_key", null: false
    t.integer "amount", null: false
    t.string "status", null: false
  end
  add_index :approval_requests, %i[tenant_key id], unique: true
end
