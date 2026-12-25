# frozen_string_literal: true

require "json"

artifact, vectors_path = ARGV
raise ArgumentError, "usage: harness GENERATED_PAID_LEAVE VECTORS_JSON" if artifact.nil? || vectors_path.nil?

require File.expand_path(artifact)
vectors = JSON.parse(File.read(vectors_path)).fetch("vectors")

def policy
  PaidLeave::LeavePolicy.new(5, 0, false)
end

def approved?(total, used, days)
  PaidLeave.evaluate_leave_request(total, used, days, 12, policy).is_a?(PaidLeave::LeaveDecision::Approved)
end

results = vectors.map do |vector|
  begin
    args = vector.fetch("args")
    value = case vector.fetch("method")
    when "create_decision"
      total, used, days = args
      approved?(total, used, days) ? [201, used] : [422, used]
    when "approve_decision"
      total, used, days, already_approved = args
      if already_approved == true
        [200, used]
      elsif approved?(total, used, days)
        [200, used + days]
      else
        [422, used]
      end
    else raise ArgumentError, "unknown method #{vector.fetch('method').inspect}"
    end
    { "id" => vector.fetch("id"), "value" => value }
  rescue StandardError => error
    { "id" => vector.fetch("id"), "error" => error.class.name.split("::").last, "message" => error.message }
  end
end

puts JSON.generate({ "results" => results })
