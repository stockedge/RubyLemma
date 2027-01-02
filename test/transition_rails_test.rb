# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/rails_formal/domain_synthesis"
require_relative "support/rails_leave_policy_probe_client"

# #27 Unobserved-transition search and replay against the real Rails app. The
# synthesized model is derived from real pre/post snapshots; the search finds a
# transition the observations did not cover; the replay constructs the pre-state
# in the real database and executes the operation. A mismatch is reported, not
# converted into a pass.
class TransitionRailsTest < Minitest::Test
  D = RailsFormal::DomainSynthesis
  Client = RailsLeavePolicyProbeClient

  def setup
    skip "Rails fixture is unavailable" unless Client.available?

    @probe = Client.run(observation_scenarios)
  rescue RuntimeError => error
    skip "real Rails database is unavailable: #{error.message.lines.first}" if error.message.match?(/sqlite3|LoadError|cannot load such file/i)

    raise
  end

  def observation_scenarios
    [
      { "id" => "create-zero", "action" => "create", "actor_role" => "member", "same_department" => true,
        "same_actor" => true, "leave_used" => 0, "request_exists" => false, "requested_days" => 2, "annual_leave_total" => 100 },
      { "id" => "create-four", "action" => "create", "actor_role" => "member", "same_department" => true,
        "same_actor" => true, "leave_used" => 4, "request_exists" => false, "requested_days" => 2, "annual_leave_total" => 100 },
      { "id" => "approve-zero", "action" => "approve", "actor_role" => "manager", "same_department" => true,
        "same_actor" => false, "leave_used" => 0, "request_exists" => true, "requested_days" => 2, "annual_leave_total" => 100 },
      { "id" => "approve-six", "action" => "approve", "actor_role" => "manager", "same_department" => true,
        "same_actor" => false, "leave_used" => 6, "request_exists" => true, "requested_days" => 2, "annual_leave_total" => 100 }
    ]
  end

  def snapshot(observation)
    {
      "used" => observation.fetch("leave_used_after"),
      "created" => observation.fetch("request_created"),
      "pending" => observation.fetch("request_created") && !observation.fetch("approved"),
      "status" => observation.fetch("http_status")
    }
  end

  def observations
    @probe.fetch("scenarios").map do |scenario|
      before = {
        "used" => scenario.fetch("leave_used_before"),
        "created" => scenario.fetch("action") == "approve",
        "pending" => scenario.fetch("action") == "approve",
        "status" => scenario.fetch("action") == "approve" ? 201 : 0
      }
      { "id" => scenario.fetch("id"), "operation" => scenario.fetch("action"), "snapshot_before" => before,
        "snapshot_after" => snapshot(scenario), "result" => scenario.fetch("denied") ? "denied" : "ok",
        "effects" => effects(scenario) }
    end
  end

  def effects(scenario)
    return [] if scenario.fetch("denied")

    case scenario.fetch("action")
    when "create" then ["insert:leave_request"]
    when "approve"
      scenario.fetch("approved") ? ["update:employee_used", "update:leave_request"] : []
    else []
    end
  end

  def real_executor(step)
    before = step.fetch("before")
    operation = step.fetch("operation")
    scenario = if operation == "create"
      { "id" => "replay-#{operation}", "action" => "create", "actor_role" => "member", "same_department" => true,
        "same_actor" => true, "leave_used" => before.fetch("used"), "request_exists" => false,
        "requested_days" => 2, "annual_leave_total" => 100, "idempotency_key" => "replay-key" }
    else
      { "id" => "replay-#{operation}", "action" => "approve", "actor_role" => "manager", "same_department" => true,
        "same_actor" => false, "leave_used" => before.fetch("used"), "request_exists" => before.fetch("created"),
        "request_approved" => !before.fetch("pending"), "requested_days" => 2, "annual_leave_total" => 100 }
    end
    observation = Client.run([scenario]).fetch("scenarios").first
    raise "replay failed: #{observation.inspect}" if observation["status"] == "error"

    created = operation == "create" ? observation.fetch("request_created") : before.fetch("created")
    {
      "status" => "observed",
      "after" => {
        "used" => observation.fetch("leave_used_after"),
        "created" => created,
        "pending" => created && !observation.fetch("approved"),
        "status" => observation.fetch("http_status")
      },
      "effects" => effects(observation)
    }
  end

  def test_unobserved_transition_is_found_and_replayed_against_real_rails
    ir = D::TransitionIR.from_observations(observations)
    model = D::TransitionSynthesis.new(ir).synthesize
    search = model.fetch("unobserved_transitions")
    assert_operator search.fetch("unobserved_transition_count"), :>, 0
    # A successor beyond the budget triggers truncation before it enters the queue.
    assert_equal "truncated", search.fetch("status")
    assert_equal "bounded_truncated", search.fetch("reachability_status")
    assert_equal 64, search.fetch("limit")
    assert_equal 64, search.fetch("states_explored")
    assert_equal({ "limit" => 64, "states_explored" => 64, "exhausted" => true }, search.fetch("search_budget"))

    candidate = search.fetch("transitions").find do |transition|
      transition.fetch("kind") == "unobserved_transition" &&
        transition.fetch("operation") == "approve" &&
        transition.dig("before", "pending") == true &&
        transition.dig("before", "used") == 4
    end
    assert candidate, "expected an unobserved approve transition from used=4"

    plan = D::NeutralWorkflowReplay.plan(model, [{ "operation" => candidate.fetch("operation"), "before" => candidate.fetch("before") }])
    assert_equal "enabled", plan.fetch("steps").first.fetch("status")
    replayed = D::NeutralWorkflowReplay.replay(plan, executor: ->(operation, before, step) {
      next real_executor(step) if operation == step.fetch("operation") && before == step.fetch("before")

      raise "executor received an unexpected step"
    })
    step = replayed.fetch("steps").first
    assert_equal "replayed", step.fetch("replay_status"), step.inspect
    assert_equal candidate.dig("before", "used") + 2, step.dig("observed_after", "used")
    assert_equal false, step.dig("observed_after", "pending")
    assert_equal 200, step.dig("observed_after", "status")
  end
end
