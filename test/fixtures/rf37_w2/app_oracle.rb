# frozen_string_literal: true

# Neutral stateful application oracle for RF37.W2. It intentionally contains
# injectable defect switches for three neutral scenarios: cross-tenant
# authorization, duplicate approval debits, and a stale-read TOCTOU commit.
# It is independent of test/fixtures/rf37_w2/model_oracle.rb and contains no
# customer or proprietary policy.
module RF37AppOracle
  ACTORS = {
    1 => { tenant: 1, role: "member" },
    2 => { tenant: 1, role: "manager" },
    3 => { tenant: 2, role: "member" },
    4 => { tenant: 2, role: "manager" }
  }.freeze

  SCENARIOS = %w[two_tenant_authorization double_approval toctou].freeze
  MODES = %w[buggy fixed].freeze

  module_function

  def replay(scenario:, actions:, values:, mode: "buggy")
    raise ArgumentError, "unknown scenario #{scenario.inspect}" unless SCENARIOS.include?(scenario)
    raise ArgumentError, "unknown mode #{mode.inspect}" unless MODES.include?(mode)
    raise ArgumentError, "actions must be an array" unless actions.is_a?(Array)
    raise ArgumentError, "values must be an object" unless values.is_a?(Hash)

    total = Integer(values.fetch("total"))
    state = {
      "used" => 0,
      "requests" => {},
      "approval_log" => [],
      "pending_reads" => {}
    }
    actions.each do |action|
      apply(action, state, scenario: scenario, mode: mode, total: total)
    end
    signature = violation_signature(scenario, state, total: total, mode: mode)
    {
      "status" => signature ? "violation" : "safe",
      "violation_signature" => signature,
      "state" => snapshot(state, total)
    }
  end

  def apply(action, state, scenario:, mode:, total:)
    raise ArgumentError, "action must be an object" unless action.is_a?(Hash)

    type = action.fetch("type")
    case type
    when "noop"
      raise ArgumentError, "unexpected noop fields" unless action.keys == ["type"]
    when "create_request"
      actor_id = Integer(action.fetch("actor_id"))
      request_id = Integer(action.fetch("request_id"))
      days = Integer(action.fetch("days"))
      actor = ACTORS.fetch(actor_id) { raise ArgumentError, "unknown actor" }
      raise ArgumentError, "invalid request days" unless days.positive?
      key = request_id.to_s
      return if state.fetch("requests").key?(key)

      state.fetch("requests")[key] = {
        "owner_id" => actor_id,
        "tenant" => actor.fetch(:tenant),
        "days" => days,
        "approved" => false,
        "approvals" => 0
      }
    when "approve"
      actor_id = Integer(action.fetch("actor_id"))
      request_id = Integer(action.fetch("request_id"))
      actor = ACTORS.fetch(actor_id) { raise ArgumentError, "unknown actor" }
      request = state.fetch("requests")[request_id.to_s]
      return unless request
      return unless actor.fetch(:role) == "manager"
      if scenario == "two_tenant_authorization" && mode == "buggy"
        # Defect: the tenant boundary check is omitted for this scenario.
      else
        return unless actor.fetch(:tenant) == request.fetch("tenant")
      end

      if request.fetch("approved")
        if scenario == "double_approval" && mode == "buggy"
          # Defect: an already-approved request debits again.
          state["used"] += request.fetch("days")
          request["approvals"] += 1
          state.fetch("approval_log") << {
            "actor_id" => actor_id, "request_id" => request_id,
            "actor_tenant" => actor.fetch(:tenant), "owner_tenant" => request.fetch("tenant")
          }
        end
        return
      end
      return if state.fetch("used") + request.fetch("days") > total

      state["used"] += request.fetch("days")
      request["approved"] = true
      request["approvals"] += 1
      state.fetch("approval_log") << {
        "actor_id" => actor_id, "request_id" => request_id,
        "actor_tenant" => actor.fetch(:tenant), "owner_tenant" => request.fetch("tenant")
      }
    when "read_check"
      worker = Integer(action.fetch("worker"))
      actor_id = Integer(action.fetch("actor_id"))
      request_id = Integer(action.fetch("request_id"))
      actor = ACTORS.fetch(actor_id) { raise ArgumentError, "unknown actor" }
      request = state.fetch("requests")[request_id.to_s]
      return unless request
      return unless actor.fetch(:role) == "manager" && actor.fetch(:tenant) == request.fetch("tenant")
      return if request.fetch("approved")
      return if state.fetch("used") + request.fetch("days") > total

      state.fetch("pending_reads")[worker.to_s] = {
        "actor_id" => actor_id, "request_id" => request_id,
        "observed_used" => state.fetch("used")
      }
    when "commit_approve"
      worker = Integer(action.fetch("worker"))
      actor_id = Integer(action.fetch("actor_id"))
      request_id = Integer(action.fetch("request_id"))
      pending = state.fetch("pending_reads").delete(worker.to_s)
      return unless pending && pending.fetch("actor_id") == actor_id && pending.fetch("request_id") == request_id

      request = state.fetch("requests")[request_id.to_s]
      return unless request
      return if request.fetch("approved")
      if mode == "fixed"
        # Fixed path: re-check the current balance under the lock.
        return if state.fetch("used") + request.fetch("days") > total
      end
      state["used"] += request.fetch("days")
      request["approved"] = true
      request["approvals"] += 1
      state.fetch("approval_log") << {
        "actor_id" => actor_id, "request_id" => request_id,
        "actor_tenant" => ACTORS.fetch(actor_id).fetch(:tenant),
        "owner_tenant" => request.fetch("tenant")
      }
    else
      raise ArgumentError, "unsupported action #{type.inspect}"
    end
  end

  def violation_signature(scenario, state, total:, mode:)
    return nil if mode == "fixed"

    case scenario
    when "two_tenant_authorization"
      cross = state.fetch("approval_log").any? do |entry|
        entry.fetch("actor_tenant") != entry.fetch("owner_tenant")
      end
      cross ? "two_tenant_authorization:cross_tenant_approval" : nil
    when "double_approval"
      duplicate = state.fetch("requests").values.any? { |request| request.fetch("approvals") > 1 }
      duplicate ? "double_approval:duplicate_approval_consumed_balance" : nil
    when "toctou"
      state.fetch("used") > total ? "toctou:stale_read_commit_exceeds_total" : nil
    end
  end

  def snapshot(state, total)
    {
      "used" => state.fetch("used"),
      "remaining" => total - state.fetch("used"),
      "requests" => state.fetch("requests").sort.to_h { |key, request| [key, request.dup] },
      "approval_log" => state.fetch("approval_log").map(&:dup),
      "pending_reads" => state.fetch("pending_reads").sort.to_h { |key, pending| [key, pending.dup] }
    }
  end
end
