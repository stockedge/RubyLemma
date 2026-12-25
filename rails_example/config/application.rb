require_relative "boot"
require "rails"
require "action_controller/railtie"
require "active_record/railtie"

module VerifiedRailsExample
  class Application < Rails::Application
    config.load_defaults 8.0
    config.eager_load = false
    config.secret_key_base = "a" * 64
    config.logger = Logger.new($stdout, level: Logger::ERROR)
    config.active_record.verbose_query_logs = false
    config.active_record.sqlite3.represent_boolean_as_integer = true if config.active_record.sqlite3.respond_to?(:represent_boolean_as_integer=)
    config.autoload_paths << root.join("app/verified")
    config.autoload_paths << root.join("app/models")
    config.autoload_paths << root.join("app/controllers")
    config.api_only = true
    config.paths["config/database"] = [root.join("config/database.yml")]
    config.paths["config/database.yml"] = [root.join("config/database.yml")]
    config.active_record.schema_format = :ruby
    config.after_initialize do
      next if ENV["RAILS_EXAMPLE_EXTERNAL_SCHEMA"] == "1"

      ActiveRecord::Schema.verbose = false
      ActiveRecord::Schema.define do
        create_table :employees, if_not_exists: true do |t|
          t.string :name, null: false
          t.string :role_kind, null: false
          t.string :department, null: false
          t.integer :tenure_months, null: false
          t.integer :annual_leave_total, null: false
          t.integer :leave_used, null: false, default: 0
          t.timestamps
        end
        create_table :leave_requests, if_not_exists: true do |t|
          t.references :employee, null: false, foreign_key: true
          t.integer :requested_days, null: false
          t.string :request_key
          t.integer :approved_by_id
          t.integer :remaining_after
          t.integer :leave_used_after
          t.timestamps
        end
        add_index :leave_requests, [:employee_id, :request_key], unique: true,
                  where: "request_key IS NOT NULL", name: "idx_leave_requests_idempotency",
                  if_not_exists: true
        create_table :leave_audit_logs, if_not_exists: true do |t|
          t.string :event, null: false
          t.integer :actor_id, null: false
          t.integer :employee_id, null: false
          t.integer :request_id
          t.string :detail
          t.timestamps
        end
      end
    end

    config.middleware.insert_before 0, Rack::Head
  end
end
