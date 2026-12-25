# frozen_string_literal: true

require_relative "rails_helper"

RSpec.describe "Rails leave approval effect trace" do
  it "forbids a same-department member from approving a leave request" do
    initial(total: 4, request_days: 2)
    approve 11, 1
    expect(status).to eq(403)
    expect(used).to eq(0)
  end

  it "creates an idempotent request without duplicating its database row" do
    initial(total: 4, request_days: 1)
    create_request(request_id: 1, employee_id: 1, actor_id: 1, idempotency_key: "same-request")
    expect(status).to eq(201)
    expect(used).to eq(0)
    create_request(request_id: 1, employee_id: 1, actor_id: 1, idempotency_key: "same-request")
    expect(status).to eq(200)
    expect(used).to eq(0)
  end

  it "rejects an over-balance request without creating a row" do
    initial(total: 1, request_days: 2)
    create_request(request_id: 1, employee_id: 1, actor_id: 1, idempotency_key: "too-many-days")
    expect(status).to eq(422)
    expect(used).to eq(0)
    create_request(request_id: 1, employee_id: 1, actor_id: 1, idempotency_key: "too-many-days")
    expect(status).to eq(422)
    expect(used).to eq(0)
  end

  it "creates once, approves once, and replays without consuming again" do
    initial(total: 4, request_days: 2)
    create_request(request_id: 1, employee_id: 1, actor_id: 1, idempotency_key: "retry-1")
    expect(status).to eq(201)
    approve actor_id: 10, request_id: 1
    expect(status).to eq(200)
    expect(used).to eq(2)
    approve actor_id: 10, request_id: 1
    expect(status).to eq(200)
    expect(used).to eq(2)
  end
end
