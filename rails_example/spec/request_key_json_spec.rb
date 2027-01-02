# frozen_string_literal: true

require_relative "rails_helper"

RSpec.describe "JSON request key boundaries" do
  def submit(fields)
    payload = { employee_id: @owner.id, requested_days: 1 }.merge(fields)
    response = Rack::MockRequest.new(Rails.application).post(
      "/leave/requests", "CONTENT_TYPE" => "application/json", input: JSON.generate(payload),
      "example.current_user" => @owner
    )
    if (path = ENV["RF33_JSON_TRACE"])
      row = { example: RSpec.current_example.id, fields: fields, status: response.status }
      File.open(path, "ab") { |file| file.puts JSON.generate(row) }
    end
    response
  end

  before { initial(total: 4, request_days: 1) }

  [false, true, 0, [], {}, "", "a" * 65, "a\n", "a b", "\uFF21"].each do |key|
    it "rejects #{key.inspect} before writing a request or audit" do
      response = submit(idempotency_key: key)
      expect([response.status, LeaveRequestRecord.count, LeaveAuditRecord.count, @owner.reload.leave_used])
        .to eq([400, 0, 0, 0])
      expect(JSON.parse(response.body)).to eq("error" => "invalid idempotency key")
    end
  end

  ["0", "false", "A_-" + "z" * 61].each do |key|
    it "preserves and replays the string #{key.inspect}" do
      responses = Array.new(2) { submit(idempotency_key: key) }
      expect(responses.map(&:status)).to eq([201, 200])
      expect(LeaveRequestRecord.sole.request_key).to eq(key)
      expect(LeaveAuditRecord.count).to eq(1)
    end
  end

  it "rejects seeded single-character corruptions of otherwise valid keys" do
    rng = Random.new(33)
    alphabet = ("a".."z").to_a + ("0".."9").to_a + %w[_ -]
    corruptions = [" ", "/", ".", "\n", "\u0000", "\u00e9", "\u200b", "\uFF10"]
    32.times do |trial|
      length = rng.rand(1..64)
      key = Array.new(length) { alphabet.sample(random: rng) }.join
      key[rng.rand(length)] = corruptions.fetch(trial % corruptions.size)
      response = submit(idempotency_key: key)
      expect(response.status).to eq(400), "seed 33 trial #{trial} key #{key.inspect}"
      expect(JSON.parse(response.body)).to eq("error" => "invalid idempotency key")
    end
    expect([LeaveRequestRecord.count, LeaveAuditRecord.count, @owner.reload.leave_used]).to eq([0, 0, 0])
  end

  it "keeps omitted keys optional" do
    expect(submit({}).status).to eq(201)
    expect(LeaveRequestRecord.sole.request_key).to be_nil
  end
end
