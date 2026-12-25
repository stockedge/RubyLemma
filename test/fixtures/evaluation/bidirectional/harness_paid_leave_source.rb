# frozen_string_literal: true

require "json"

artifact, vectors_path = ARGV
raise ArgumentError, "usage: harness PAID_LEAVE_SOURCE VECTORS_JSON" if artifact.nil? || vectors_path.nil?

require File.expand_path(artifact)
vectors = JSON.parse(File.read(vectors_path)).fetch("vectors")

results = vectors.map do |vector|
  begin
    args = vector.fetch("args")
    value = case vector.fetch("method")
    when "remaining" then PaidLeave.remaining(*args)
    when "carryover" then PaidLeave.carryover(*args)
    when "can_request" then PaidLeave.can_request?(args[0], args[1], false)
    when "balance_after_request" then PaidLeave.balance_after_request(*args)
    else raise ArgumentError, "unknown method #{vector.fetch('method').inspect}"
    end
    { "id" => vector.fetch("id"), "value" => value }
  rescue StandardError => error
    { "id" => vector.fetch("id"), "error" => error.class.name.split("::").last, "message" => error.message }
  end
end

puts JSON.generate({ "results" => results })
