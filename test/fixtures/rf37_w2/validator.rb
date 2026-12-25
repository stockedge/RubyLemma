# frozen_string_literal: true

# Operation-contract and input-domain validator for the neutral RF37.W2
# scenarios. It is intentionally independent from both replay oracles.
module RF37Validator
  TOTALS = {
    "two_tenant_authorization" => 4,
    "double_approval" => 4,
    "toctou" => 3
  }.freeze

  module_function

  def valid_candidate?(scenario:, actions:, values:)
    return false unless TOTALS.key?(scenario)
    return false unless actions.is_a?(Array) && !actions.empty?
    return false unless values.is_a?(Hash) && values.keys == ["total"]
    return false unless values["total"].is_a?(Integer) && values["total"] == TOTALS.fetch(scenario)

    created = []
    pending = {}
    actions.all? do |action|
      next false unless valid_shape?(action)

      case action.fetch("type")
      when "noop"
        true
      when "create_request"
        request_id = action.fetch("request_id")
        next false if created.include?(request_id)

        created << request_id
        true
      when "approve"
        created.include?(action.fetch("request_id"))
      when "read_check"
        worker = action.fetch("worker")
        next false unless created.include?(action.fetch("request_id"))
        next false if pending.key?(worker)

        pending[worker] = [action.fetch("actor_id"), action.fetch("request_id")]
        true
      when "commit_approve"
        worker = action.fetch("worker")
        expected = pending.delete(worker)
        expected == [action.fetch("actor_id"), action.fetch("request_id")]
      else
        false
      end
    end
  rescue StandardError
    false
  end

  def valid_shape?(action)
    return false unless action.is_a?(Hash) && action["type"].is_a?(String)

    case action["type"]
    when "noop"
      action.keys == ["type"]
    when "create_request"
      action.keys.sort == %w[actor_id days request_id type] &&
        integer_between?(action["actor_id"], 1, 4) &&
        integer_between?(action["request_id"], 1, 3) &&
        integer_between?(action["days"], 1, 4)
    when "approve"
      action.keys.sort == %w[actor_id request_id type] &&
        integer_between?(action["actor_id"], 1, 4) &&
        integer_between?(action["request_id"], 1, 3)
    when "read_check", "commit_approve"
      action.keys.sort == %w[actor_id request_id type worker] &&
        integer_between?(action["worker"], 0, 1) &&
        integer_between?(action["actor_id"], 1, 4) &&
        integer_between?(action["request_id"], 1, 3)
    else
      false
    end
  end

  def integer_between?(value, minimum, maximum)
    value.is_a?(Integer) && value.between?(minimum, maximum)
  end
end
