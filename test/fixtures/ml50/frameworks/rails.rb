require "bundler/setup"
require "rails"
require "action_controller/railtie"
require "active_record"
require "rack/mock"

class NeutralApp < Rails::Application
  config.root = Dir.pwd
  config.eager_load = false
  config.secret_key_base = "synthetic-in-memory-fixture-" * 4
  config.hosts.clear
  config.logger = Logger.new(File::NULL)
end
NeutralApp.initialize!
class ApplicationController < ActionController::API; end
class ApplicationRecord < ActiveRecord::Base
  self.abstract_class = true
end
class Employee < ApplicationRecord; end
require_relative "app/models/leave_request"
require_relative "app/policies/leave_policy"
require_relative "app/controllers/leave_requests_controller"
ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:")
ActiveRecord::Schema.verbose = false
ActiveRecord::Schema.define do
  create_table(:employees) { |t| t.integer :leave_balance }
  create_table(:leave_requests) do |t|
    t.integer :days
    t.string :reason
    t.integer :employee_id
    t.boolean :approved, default: false
  end
end
employee = Employee.create!(leave_balance: 10)
client = Rack::MockRequest.new(Rails.application)
[1, 11, 0].each do |days|
  item = LeaveRequest.new(employee: employee, days: days, reason: "fixture")
  if item.save
    result = client.post("/leave_requests/#{item.id}/approve")
    puts JSON.generate([days, result.status, result.body == "approved", item.reload.approved])
  else
    raise unless item.errors.of_kind?(:days, :greater_than)
    puts JSON.generate([days, "validation", false, false])
  end
end
index = client.get("/leave_requests")
puts JSON.generate(["index", index.status, index.body == "2"])
