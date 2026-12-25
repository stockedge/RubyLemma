# frozen_string_literal: true

require_relative "boot"
require "rails"
require "action_controller/railtie"
require "active_record/railtie"

module RF03NeutralRailsApp
  class Application < Rails::Application
    config.load_defaults 8.0
    config.eager_load = false
    config.secret_key_base = "b" * 64
    config.logger = Logger.new(File::NULL)
    config.log_level = :fatal
    config.api_only = true
    config.paths["config/database"] = [root.join("config/database.yml")]
    config.paths["config/database.yml"] = [root.join("config/database.yml")]
    config.active_record.schema_format = :ruby
    %w[app/models app/controllers app/policies app/services app/callbacks app/domain].each do |directory|
      path = root.join(directory)
      config.autoload_paths << path if Dir.exist?(path)
    end
    config.after_initialize do
      ActiveRecord::Schema.verbose = false
      ActiveRecord::Schema.define do
        create_table :employees, if_not_exists: true do |t|
          t.string :role
          t.string :department
          t.integer :annual_leave_total
          t.integer :leave_used
        end
        create_table :leave_requests, if_not_exists: true do |t|
          t.integer :employee_id
          t.integer :requested_days
          t.integer :approved_by_id, default: 0
          t.string :request_key
          t.string :status
        end
      end
    end
  end
end
