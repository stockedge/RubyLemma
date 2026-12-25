# frozen_string_literal: true

require "json"

module RailsFormal
  # Decodes the operation histories emitted by the Rails leave Quint model into
  # the common Rails action contract shared by live replay and the stateful
  # adapter.  It is deliberately strict: unsupported actors, operations, or
  # effect segments abort instead of guessing.
  module RailsItfPlan
    class InvalidTrace < ArgumentError; end

    ACTOR_IDS = { "manager" => 10, "owner" => 1, "peer" => 11 }.freeze
    REQUEST_IDS = { "first" => 1, "second" => 2 }.freeze

    module_function

    def load(path)
      document = JSON.parse(File.read(path, encoding: "utf-8"))
      states = document.fetch("states")
      raise InvalidTrace, "ITF contains no states" unless states.is_a?(Array) && !states.empty?

      decode(states)
    end

    def decode(states)
      final_state = states.max_by { |state| state.fetch("operationHistory", state.fetch("trace", [])).length }
      raise InvalidTrace, "ITF contains no transition state" unless final_state

      operation_names = final_state.fetch("operationHistory", Array.new(final_state.fetch("trace", []).length, "approve"))
      requests = final_state.fetch("operationRequestHistory", final_state.fetch("requestHistory", []))
      actors = final_state.fetch("operationActorHistory", final_state.fetch("actorHistory", []))
      days = final_state.fetch("operationDayHistory", final_state.fetch("dayTrace", []))
      count = requests.length
      raise InvalidTrace, "ITF action histories have different lengths" unless actors.length == count &&
                                                                             days.length == count &&
                                                                             operation_names.length == count
      raise InvalidTrace, "ITF has no modeled operations" if count.zero?

      statuses = final_state.fetch("statusHistory", []).last(count)
      usage = final_state.fetch("usedHistory", []).last(count)
      raise InvalidTrace, "ITF is missing per-action status/usage history" unless statuses.length == count &&
                                                                                    usage.length == count

      effect_segments = []
      effect_values = final_state.fetch("effectTrace", [])
      effect_offset = 0
      count.times do |index|
        if statuses.fetch(index).fetch("#bigint").to_i == 403
          segment = effect_values.slice(effect_offset, 2)
          raise InvalidTrace, "Quint unauthorized effect trace differs from the modeled Rails read path" unless
            segment == ["request_read", "employee_read"]

          effect_offset += segment.length
          effect_segments << segment
        else
          commit_offset = effect_values.each_index.find do |offset|
            offset >= effect_offset && effect_values[offset] == "transaction_commit"
          end
          raise InvalidTrace, "ITF effect trace ends in an open transaction" unless commit_offset

          effect_segments << effect_values.slice(effect_offset, commit_offset - effect_offset + 1)
          effect_offset = commit_offset + 1
        end
      end
      raise InvalidTrace, "ITF effect trace has unassigned effects" unless effect_offset == effect_values.length
      raise InvalidTrace, "ITF effect and action trace lengths differ" unless effect_segments.length == count

      actions = requests.each_index.map do |index|
        actor_tag = actors.fetch(index).fetch("tag")
        request_tag = requests.fetch(index).fetch("tag")
        actor_id = ACTOR_IDS[actor_tag] or raise InvalidTrace, "unsupported ITF actor: #{actor_tag}"
        request_id = REQUEST_IDS[request_tag] or raise InvalidTrace, "unsupported ITF request: #{request_tag}"
        operation = operation_names.fetch(index)
        type = case operation
               when "approve" then "approve"
               when "create_request" then "create_request"
               else raise InvalidTrace, "unsupported ITF operation: #{operation}"
               end
        action = {
          "type" => type,
          "actor_id" => actor_id,
          "request_id" => request_id,
          "days" => days.fetch(index).fetch("#bigint").to_i,
          "expected_effects" => effect_segments.fetch(index),
          "expected_status" => statuses.fetch(index).fetch("#bigint").to_i,
          "expected_used" => usage.fetch(index).fetch("#bigint").to_i
        }
        if type == "create_request"
          raise InvalidTrace, "Quint create operation must use the modeled owner" unless actor_id == 1

          action["employee_id"] = 1
          action["idempotency_key"] = "model-key-#{request_tag}"
        end
        action
      end
      created_ids = actions.select { |action| action.fetch("type") == "create_request" }.map { |action| action.fetch("request_id") }
      approval_ids = actions.select { |action| action.fetch("type") == "approve" }.map { |action| action.fetch("request_id") }.uniq
      fixtures = (approval_ids - created_ids).map do |request_id|
        { "type" => "fixture_request", "request_id" => request_id,
          "days" => actions.find { |action| action.fetch("request_id") == request_id }.fetch("days") }
      end
      {
        "actions" => actions,
        "fixture_actions" => fixtures,
        "live_actions" => fixtures + actions,
        "operation_count" => count,
        "final_state_keys" => final_state.keys.sort
      }
    end
  end
end
