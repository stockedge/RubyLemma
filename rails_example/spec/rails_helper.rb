# frozen_string_literal: true

ENV["RAILS_ENV"] ||= "test"
require_relative "../config/environment"
require "rack/mock"
require "rspec/rails"
require "json"
require_relative "../app/effects/leave_effects"

Rails.application.routes.draw do
  post "/leave/requests", to: "rails_leave_requests#create"
  post "/leave/requests/:request_id/approve", to: "rails_leave_requests#approve"
end

module LeaveApprovalRSpecDSL
  def initial(total:, request_days:)
    LeaveAuditRecord.delete_all
    LeaveRequestRecord.delete_all
    EmployeeRecord.delete_all

    @owner = EmployeeRecord.create!(id: 1, name: "Member", role_kind: "member", department: "eng",
                                    tenure_months: 12, annual_leave_total: total, leave_used: 0)
    @manager = EmployeeRecord.create!(id: 10, name: "Manager", role_kind: "manager", department: "eng",
                                      tenure_months: 60, annual_leave_total: 20, leave_used: 0)
    @peer = EmployeeRecord.create!(id: 11, name: "Peer", role_kind: "member", department: "eng",
                                   tenure_months: 24, annual_leave_total: 20, leave_used: 0)
    @request_days = request_days
    @requests = {}
    @last_status = 200
  end

  def create_request(request_id:, employee_id:, actor_id:, idempotency_key:)
    owner = EmployeeRecord.find(employee_id)
    actor = EmployeeRecord.find(actor_id)
    @last_status, body, effects = rails_request(
      "POST", "/leave/requests",
      { employee_id: employee_id, requested_days: @request_days, idempotency_key: idempotency_key }, actor
    )
    trace_name = { 201 => "create_insert_with_key", 200 => "create_retry_with_key", 422 => "create_reject_with_key" }[@last_status]
    raise "unexpected Rails create status for effect comparison: #{@last_status}" unless trace_name
    assert_lean_effect_trace!(effects, trace_name)
    @requests[request_id] = LeaveRequestRecord.find(body.fetch("request_id")) if body["request_id"]
    owner.reload
  end

  def approve(actor_id = nil, request_id = nil, **options)
    actor_id ||= options.fetch(:actor_id)
    request_id ||= options.fetch(:request_id)
    owner = EmployeeRecord.find(1)
    actor = EmployeeRecord.find(actor_id)
    request = @requests[request_id] ||= LeaveRequestRecord.create!(
      id: request_id, employee_id: owner.id, requested_days: @request_days
    )
    @last_status, body, effects = rails_request("POST", "/leave/requests/#{request.id}/approve", {}, actor)
    trace_name = if @last_status == 403
                   "approve_unauthorized"
                 elsif @last_status == 422
                   "approve_reject"
                 elsif @last_status == 200 && body["replayed"]
                   "approve_retry"
                 elsif @last_status == 200
                   "approve_insert"
                 end
    raise "unexpected Rails approval status for effect comparison: #{@last_status}" unless trace_name
    assert_lean_effect_trace!(effects, trace_name)
    owner.reload
  end

  def status
    @last_status
  end

  def used
    EmployeeRecord.find(1).leave_used
  end

  private

  def assert_lean_effect_trace!(events, trace_name)
    actual = events.map(&:kind)
    expected = RailsEffectContract.trace(trace_name)
    return if actual == expected

    raise "observed Rails SQL trace differs from Lean abstract trace #{trace_name}: expected #{expected.inspect}, got #{actual.inspect}"
  end

  def rails_request(method, path, params, actor)
    env = Rack::MockRequest.env_for(path, method: method, params: params)
    env["example.current_user"] = actor
    result, events = LeaveEffects.subscribe do
      response_status, _headers, response = Rails.application.call(env)
      body = response.each.to_a.join
      [response_status, body.empty? ? {} : JSON.parse(body), response]
    end
    response_status, body, response = result
    [response_status, body, events]
  ensure
    response.close if response.respond_to?(:close)
  end
end

RSpec.configure do |config|
  config.include LeaveApprovalRSpecDSL
end
