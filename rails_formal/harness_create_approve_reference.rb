# frozen_string_literal: true

require "json"

artifact, vectors_path = ARGV
raise ArgumentError, "usage: harness CREATE_APPROVE_REFERENCE VECTORS_JSON" if artifact.nil? || vectors_path.nil?

require File.expand_path(artifact)
vectors = JSON.parse(File.read(vectors_path)).fetch("vectors")

results = vectors.map do |vector|
  begin
    args = vector.fetch("args")
    value = case vector.fetch("method")
    when "create_decision"
      CreateApproveReference.create_decision(*args)
    when "approve_decision"
      CreateApproveReference.approve_decision(*args)
    else raise ArgumentError, "unknown method #{vector.fetch('method').inspect}"
    end
    { "id" => vector.fetch("id"), "value" => value }
  rescue StandardError => error
    { "id" => vector.fetch("id"), "error" => error.class.name.split("::").last, "message" => error.message }
  end
end

puts JSON.generate({ "results" => results })
