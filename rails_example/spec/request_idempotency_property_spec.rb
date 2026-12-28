# frozen_string_literal: true

require_relative "rails_helper"

RSpec.describe "request_idempotency generated Rails requests" do
  # The successful-operation effect contract deliberately excludes rollback.
  # Observe the conflict directly at the HTTP and SQLite boundaries.
  def expect_conflict(params)
    sql = []
    record = ->(*args) { sql << args.last.fetch(:sql).strip }
    response = ActiveSupport::Notifications.subscribed(record, "sql.active_record") do
      Rack::MockRequest.new(Rails.application).post(
        "/leave/requests", params: params, "example.current_user" => @owner
      )
    end
    expect(response.status).to eq(409)
    expect(JSON.parse(response.body).fetch("error")).to eq("idempotency key payload conflict")
    expect(sql.grep(/\A(?:BEGIN|ROLLBACK|COMMIT)\b/i).map { |s| s.split.first.upcase })
      .to eq(%w[BEGIN ROLLBACK])
    expect(sql.grep(/\A(?:INSERT|UPDATE|DELETE)\b/i)).to be_empty
    response.status
  end

  def observe_request(trace, params, status)
    return unless ENV["RF33_TRACE"]

    row = LeaveRequestRecord.sole
    trace << { key: params.fetch(:idempotency_key), days: params.fetch(:requested_days),
               status: status, stored_key: row.request_key, stored_days: row.requested_days,
               audits: LeaveAuditRecord.count, used: @owner.reload.leave_used }
  end

  seed = 33
  rng = Random.new(seed)
  alphabet = ("a".."z").to_a + ("A".."Z").to_a + ("0".."9").to_a + %w[_ -]

  32.times do |trial|
    length = [1, 64, rng.rand(2..63)].fetch(trial % 3)
    key = Array.new(length) { alphabet.sample(random: rng) }.join
    days, other = (1..4).to_a.sample(2, random: rng)
    retries = [days, other, days, other].shuffle(random: rng)

    it "preserves one row and audit for seed #{seed}, trial #{trial}, key #{key}, days #{days}, retries #{retries}" do
      initial(total: 4, request_days: days)
      params = { employee_id: @owner.id, requested_days: days, idempotency_key: key }
      code, body, effects = rails_request("POST", "/leave/requests", params, @owner)
      expect(code).to eq(201)
      assert_lean_effect_trace!(effects, "create_insert_with_key")
      id = body.fetch("request_id")

      trace = []
      observe_request(trace, params, code)
      retries.each do |payload|
        if payload == days
          code, reply, effects = rails_request("POST", "/leave/requests", params, @owner)
          assert_lean_effect_trace!(effects, "create_retry_with_key")
          expect(code).to eq(200)
          expect(reply).to eq(body)
        else
          code = expect_conflict(params.merge(requested_days: payload))
        end
        expect(LeaveRequestRecord.pluck(:id, :employee_id, :request_key, :requested_days))
          .to eq([[id, @owner.id, key, days]])
        expect(LeaveAuditRecord.pluck(:request_id, :event)).to eq([[id, "leave_requested"]])
        expect(@owner.reload.leave_used).to eq(0)
        observe_request(trace, params.merge(requested_days: payload), code)
      end
      if (dir = ENV["RF33_TRACE"])
        File.open(File.join(dir, "#{trial}.json"), "wx") { |file| file.write(JSON.generate(trace)) }
      end
    end
  end
end
