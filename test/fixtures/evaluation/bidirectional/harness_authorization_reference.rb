# frozen_string_literal: true

require "json"

artifact, vectors_path = ARGV
raise ArgumentError, "usage: harness AUTHORIZATION_REFERENCE VECTORS_JSON" if artifact.nil? || vectors_path.nil?

require File.expand_path(artifact)
vectors = JSON.parse(File.read(vectors_path)).fetch("vectors")

def symbolize(value)
  case value
  when Hash then value.to_h { |key, child| [key.to_sym, symbolize(child)] }
  when Array then value.map { |child| symbolize(child) }
  else value
  end
end

results = vectors.map do |raw|
  vector = symbolize(raw)
  id = raw.fetch("id")
  begin
    value = if vector.fetch(:method, :authorize).to_sym == :authorize_leave
      NeutralAuthorizationReference.authorize_leave(
        actor: vector.fetch(:actor),
        action: vector.fetch(:action),
        owner: vector.fetch(:owner)
      )
    else
      NeutralAuthorizationReference.authorize(
        role: vector.fetch(:role),
        action: vector.fetch(:action),
        resource: vector.fetch(:resource)
      )
    end
    { "id" => id, "value" => value }
  rescue StandardError => error
    { "id" => id, "error" => error.class.name.split("::").last, "message" => error.message }
  end
end

puts JSON.generate({ "results" => results })
