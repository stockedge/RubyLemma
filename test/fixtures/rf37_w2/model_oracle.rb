# frozen_string_literal: true

# Independent functional transition model for the neutral RF37.W2 scenarios.
# It is intentionally implemented separately from app_oracle.rb; both must
# independently agree on the violated property signature and final state.
module RF37ModelOracle
  ACTORS = {
    1 => { "tenant" => 1, "role" => "member" },
    2 => { "tenant" => 1, "role" => "manager" },
    3 => { "tenant" => 2, "role" => "member" },
    4 => { "tenant" => 2, "role" => "manager" }
  }.freeze

  module_function

  def replay(scenario:, actions:, values:, mode: "buggy")
    raise ArgumentError, "unknown scenario #{scenario.inspect}" unless
      %w[two_tenant_authorization double_approval toctou].include?(scenario)
    raise ArgumentError, "unknown mode #{mode.inspect}" unless %w[buggy fixed].include?(mode)
    raise ArgumentError, "actions must be an array" unless actions.is_a?(Array)
    raise ArgumentError, "values must be an object" unless values.is_a?(Hash)

    initial = {
      used: 0,
      requests: {},
      approval_log: [],
      pending_reads: {},
      total: Integer(values.fetch("total"))
    }
    state = actions.reduce(initial) do |memo, action|
      step(memo, action, scenario: scenario, mode: mode)
    end
    signature = violation(scenario, state, mode: mode)
    {
      "status" => signature ? "violation" : "safe",
      "violation_signature" => signature,
      "state" => present(state)
    }
  end

  def step(state, action, scenario:, mode:)
    raise ArgumentError, "action must be an object" unless action.is_a?(Hash)

    case action.fetch("type")
    when "noop"
      raise ArgumentError, "unexpected noop fields" unless action.keys == ["type"]

      state
    when "create_request"
      actor_id = Integer(action.fetch("actor_id"))
      request_id = Integer(action.fetch("request_id"))
      days = Integer(action.fetch("days"))
      actor = actor_for(actor_id)
      raise ArgumentError, "invalid request days" unless days.positive?

      key = request_id.to_s
      return state if state.fetch(:requests).key?(key)

      requests = state.fetch(:requests).merge(
        key => { "owner_id" => actor_id, "tenant" => actor.fetch("tenant"),
                 "days" => days, "approved" => false, "approvals" => 0 }
      )
      state.merge(requests: requests)
    when "approve"
      actor_id = Integer(action.fetch("actor_id"))
      request_id = Integer(action.fetch("request_id"))
      actor = actor_for(actor_id)
      key = request_id.to_s
      request = state.fetch(:requests)[key]
      return state unless request
      return state unless actor.fetch("role") == "manager"

      tenant_ok = if scenario == "two_tenant_authorization" && mode == "buggy"
        true
      else
        actor.fetch("tenant") == request.fetch("tenant")
      end
      return state unless tenant_ok

      if request.fetch("approved")
        duplicate_debit = scenario == "double_approval" && mode == "buggy"
        return state unless duplicate_debit

        updated = request.merge("approvals" => request.fetch("approvals") + 1)
        return debit(state, key, updated, actor_id, request_id, actor)
      end
      return state if state.fetch(:used) + request.fetch("days") > state.fetch(:total)

      updated = request.merge("approved" => true, "approvals" => request.fetch("approvals") + 1)
      debit(state, key, updated, actor_id, request_id, actor)
    when "read_check"
      worker = Integer(action.fetch("worker"))
      actor_id = Integer(action.fetch("actor_id"))
      request_id = Integer(action.fetch("request_id"))
      actor = actor_for(actor_id)
      request = state.fetch(:requests)[request_id.to_s]
      return state unless request
      return state unless actor.fetch("role") == "manager" && actor.fetch("tenant") == request.fetch("tenant")
      return state if request.fetch("approved")
      return state if state.fetch(:used) + request.fetch("days") > state.fetch(:total)

      reads = state.fetch(:pending_reads).merge(
        worker.to_s => { "actor_id" => actor_id, "request_id" => request_id,
                         "observed_used" => state.fetch(:used) }
      )
      state.merge(pending_reads: reads)
    when "commit_approve"
      worker = Integer(action.fetch("worker"))
      actor_id = Integer(action.fetch("actor_id"))
      request_id = Integer(action.fetch("request_id"))
      key = worker.to_s
      pending = state.fetch(:pending_reads)[key]
      return state unless pending && pending.fetch("actor_id") == actor_id && pending.fetch("request_id") == request_id

      request = state.fetch(:requests)[request_id.to_s]
      return state unless request
      return state if request.fetch("approved")
      if mode == "fixed" && state.fetch(:used) + request.fetch("days") > state.fetch(:total)
        return state.merge(pending_reads: state.fetch(:pending_reads).reject { |name, _| name == key })
      end

      actor = actor_for(actor_id)
      after = state.merge(pending_reads: state.fetch(:pending_reads).reject { |name, _| name == key })
      updated = request.merge("approved" => true, "approvals" => request.fetch("approvals") + 1)
      debit(after, request_id.to_s, updated, actor_id, request_id, actor)
    else
      raise ArgumentError, "unsupported action #{action.fetch('type').inspect}"
    end
  end

  def debit(state, key, request, actor_id, request_id, actor)
    state.merge(
      used: state.fetch(:used) + request.fetch("days"),
      requests: state.fetch(:requests).merge(key => request),
      approval_log: state.fetch(:approval_log) + [
        { "actor_id" => actor_id, "request_id" => request_id,
          "actor_tenant" => actor.fetch("tenant"), "owner_tenant" => request.fetch("tenant") }
      ]
    )
  end

  def actor_for(actor_id)
    ACTORS.fetch(actor_id) { raise ArgumentError, "unknown actor" }
  end

  def violation(scenario, state, mode:)
    return nil if mode == "fixed"

    case scenario
    when "two_tenant_authorization"
      state.fetch(:approval_log).any? do |entry|
        entry.fetch("actor_tenant") != entry.fetch("owner_tenant")
      end ? "two_tenant_authorization:cross_tenant_approval" : nil
    when "double_approval"
      state.fetch(:requests).values.any? { |request| request.fetch("approvals") > 1 } ?
        "double_approval:duplicate_approval_consumed_balance" : nil
    when "toctou"
      state.fetch(:used) > state.fetch(:total) ? "toctou:stale_read_commit_exceeds_total" : nil
    end
  end

  def present(state)
    total = state.fetch(:total)
    {
      "used" => state.fetch(:used),
      "remaining" => total - state.fetch(:used),
      "requests" => state.fetch(:requests).sort.to_h { |key, value| [key, value.dup] },
      "approval_log" => state.fetch(:approval_log).map(&:dup),
      "pending_reads" => state.fetch(:pending_reads).sort.to_h { |key, value| [key, value.dup] }
    }
  end
end
