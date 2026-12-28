# frozen_string_literal: true

# Runs only inside the isolated neutral consumer process.
module NeutralRack
  module_function

  module RescueObservation
    def rescue_with_handler(exception, *args, **kwargs)
      super.tap do |handled|
        Thread.current[:neutral_rescued_exception] = exception.class.name if handled
      end
    end
  end

  def boot!(database_path)
    require "bundler/setup"
    require "rack/mock"
    require File.expand_path("config/environment")
    config = ActiveRecord::Base.connection_db_config
    unless config.adapter == "sqlite3" && File.expand_path(config.database) == File.expand_path(database_path)
      abort "unexpected neutral consumer database"
    end
    ApplicationController.prepend(RescueObservation)
    ApplicationController.define_method(:current_user) do
      User.find_by(id: request.get_header("HTTP_X_ACTOR_ID"))
    end
    ActiveRecord::Schema.verbose = false
  end

  def snapshot(models)
    models.transform_values { |model| model.order(:id).map(&:attributes) }
  end

  def execute(scenario, tables)
    load Rails.root.join("db/schema.rb")
    models = [Tenant, User, ApprovalRequest, AuditEvent, SyncRecord].to_h { |model| [model.table_name, model] }
    tables.each { |name, rows| rows.each { |row| models.fetch(name).create!(row) } }
    before = snapshot(models)
    params = scenario.fetch(:params).dup
    route = case [scenario.fetch(:controller), scenario.fetch(:action)]
            when [:requests, :create] then "/requests"
            when [:requests, :approve] then "/requests/#{params.delete(:request_id)}/approve"
            when [:syncs, :create] then "/syncs"
            else raise ArgumentError, "unsupported neutral route"
            end
    Thread.current[:neutral_rescued_exception] = nil
    rack = Rack::MockRequest.new(Rails.application)
    response = rack.post(route, "HTTP_X_ACTOR_ID" => scenario.fetch(:actor_id).to_s, params: params)
    rescued = Thread.current[:neutral_rescued_exception]
    body = response.body.empty? ? {} : JSON.parse(response.body)
    [before, snapshot(models), nil, response.status, body, nil, rescued]
  end
end
