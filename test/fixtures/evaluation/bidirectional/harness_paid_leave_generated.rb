# frozen_string_literal: true

require "json"

artifact, vectors_path = ARGV
raise ArgumentError, "usage: harness GENERATED_PAID_LEAVE VECTORS_JSON" if artifact.nil? || vectors_path.nil?

require File.expand_path(artifact)
vectors = JSON.parse(File.read(vectors_path)).fetch("vectors")

def policy(cap)
  PaidLeave::LeavePolicy.new(cap, 0, false)
end

results = vectors.map do |vector|
  begin
    args = vector.fetch("args")
    value = case vector.fetch("method")
    when "remaining"
      PaidLeave.remaining_leave(*args)
    when "carryover"
      PaidLeave.carryover_days(args.fetch(0), policy(args.fetch(1)))
    when "can_request"
      # The generated core exposes a request decision rather than the imported
      # helper's boolean. The mapping is limited to unblocked, non-zero
      # requests, which is exactly what the reduced vectors assert.
      decision = PaidLeave.evaluate_leave_request(args.fetch(0), 0, args.fetch(1), 12, policy(0))
      decision.is_a?(PaidLeave::LeaveDecision::Approved)
    when "balance_after_request"
      left = PaidLeave.remaining_leave(args.fetch(0), args.fetch(1))
      args.fetch(2) <= left ? left - args.fetch(2) : left
    else raise ArgumentError, "unknown method #{vector.fetch('method').inspect}"
    end
    { "id" => vector.fetch("id"), "value" => value }
  rescue StandardError => error
    { "id" => vector.fetch("id"), "error" => error.class.name.split("::").last, "message" => error.message }
  end
end

puts JSON.generate({ "results" => results })
