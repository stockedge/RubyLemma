# frozen_string_literal: true

require_relative "rails_helper"

RSpec.describe "Leave approval" do
  it "two requests compete for the remaining balance" do
    initial(total: 2, request_days: 2)
    approve 10, 1
    expect(status).to eq(200)
    expect(used).to eq(2)
    approve 10, 2
    expect(status).to eq(422)
    expect(used).to eq(2)
  end

  it "approval retry is idempotent" do
    initial(total: 5, request_days: 2)
    approve 10, 1
    expect(status).to eq(200)
    expect(used).to eq(2)
    approve 10, 1
    expect(status).to eq(200)
    expect(used).to eq(2)
  end

  it "refines a long mixed operation sequence" do
    initial(total: 3, request_days: 2)
    create_request request_id: 1, employee_id: 1, actor_id: 1, idempotency_key: "long-sequence-first"
    expect(status).to eq(201)
    expect(used).to eq(0)
    create_request request_id: 1, employee_id: 1, actor_id: 1, idempotency_key: "long-sequence-first"
    expect(status).to eq(200)
    expect(used).to eq(0)
    approve 10, 1
    expect(status).to eq(200)
    expect(used).to eq(2)
    approve 10, 1
    expect(status).to eq(200)
    expect(used).to eq(2)
    create_request request_id: 2, employee_id: 1, actor_id: 1, idempotency_key: "long-sequence-second"
    expect(status).to eq(422)
    expect(used).to eq(2)
    create_request request_id: 2, employee_id: 1, actor_id: 1, idempotency_key: "long-sequence-second"
    expect(status).to eq(422)
    expect(used).to eq(2)
    approve 11, 1
    expect(status).to eq(403)
    expect(used).to eq(2)
    approve 10, 1
    expect(status).to eq(200)
    expect(used).to eq(2)
  end
end
