# frozen_string_literal: true

require "json"

artifact, vectors_path = ARGV
raise ArgumentError, "usage: harness GENERATED_AUTHORIZATION VECTORS_JSON" if artifact.nil? || vectors_path.nil?

require File.expand_path(artifact)
vectors = JSON.parse(File.read(vectors_path)).fetch("vectors")

def build_role(value)
  case value.fetch("kind")
  when "admin" then Authorization::Role::Admin.new
  when "manager" then Authorization::Role::Manager.new(value.fetch("department"))
  when "member" then Authorization::Role::Member.new(value.fetch("department"))
  else raise ArgumentError, "unknown role kind #{value.fetch('kind').inspect}"
  end
end

def build_action(value)
  case value.fetch("kind")
  when "read" then Authorization::Action::Read.new
  when "approve" then Authorization::Action::Approve.new(value.fetch("amount"))
  when "delete" then Authorization::Action::Delete.new
  else raise ArgumentError, "unknown action kind #{value.fetch('kind').inspect}"
  end
end

def build_leave_action(value)
  case value.fetch("kind")
  when "view" then Authorization::LeaveAction::View.new
  when "request" then Authorization::LeaveAction::Request.new
  when "approve" then Authorization::LeaveAction::Approve.new
  else raise ArgumentError, "unknown leave action kind #{value.fetch('kind').inspect}"
  end
end

def build_party(value)
  Authorization::LeaveParty.new(value.fetch("employee_id"), build_role(value.fetch("role")))
end

def build_resource(value)
  Authorization::Resource.new(
    value.fetch("department"),
    value.fetch("archived"),
    value.fetch("approval_limit")
  )
end

results = vectors.map do |vector|
  begin
    if vector["invalid"] == "role"
      # Deliberately pass a plain String to the generated boundary guard.
      value = Authorization.authorize("admin", build_action(vector.fetch("action")), build_resource(vector.fetch("resource")))
    elsif vector.fetch("method", "authorize") == "authorize_leave"
      value = Authorization.authorize_leave(
        build_party(vector.fetch("actor")),
        build_leave_action(vector.fetch("action")),
        build_party(vector.fetch("owner"))
      )
    else
      value = Authorization.authorize(
        build_role(vector.fetch("role")),
        build_action(vector.fetch("action")),
        build_resource(vector.fetch("resource"))
      )
    end
    { "id" => vector.fetch("id"), "value" => value }
  rescue StandardError => error
    { "id" => vector.fetch("id"), "error" => error.class.name.split("::").last, "message" => error.message }
  end
end

puts JSON.generate({ "results" => results })
