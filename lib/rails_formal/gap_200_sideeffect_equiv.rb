# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "time"
require "tmpdir"

require_relative "extraction_candidates"
require_relative "extraction_effectiveness"
require_relative "extraction_equivalence"

module RailsFormal
  # Issue #200 / GAP.200: extended semantic-preservation observation traces for
  # before/after extraction refactorings.
  #
  # The W-RF03.3 equivalence artifact compares return values, effects, and
  # isolated Rails replay. GAP.200 additionally fixes the observation contract
  # for side effects, DB write order and rollback, exception type/message,
  # emitted event order/payload, transaction boundaries, external calls, and
  # optimistic-lock/idempotency concurrency outcomes. Equal return values alone
  # are never treated as equivalence. Negative mutations (missing DB write,
  # swallowed exception, partial update on failure, missing/reordered events,
  # duplicate concurrent execution) must be rejected as non_equivalent.
  # Unobserved channels and unverified/out-of-scope external I/O stay
  # unverified/out_of_scope and are never promoted to semantic preservation.
  module Gap200SideeffectEquiv
    VERSION = "1.0.0"
    SCHEMA_VERSION = 1
    KIND = "rails_formal_gap_200_sideeffect_equiv"
    ISSUE_ID = 200
    WORK_IDS = %w[GAP.200.1 GAP.200.2].freeze
    ENGINE_ROOT = File.expand_path("../..", __dir__)
    DEFAULT_FIXTURE_ROOT = File.join(ENGINE_ROOT, "test", "fixtures", "extraction_candidates", "neutral_rails_app")

    REQUIRED_OBSERVATION_CHANNELS = %w[
      input_domain
      aliases
      preconditions
      return_value
      side_effects
      db_updates
      exceptions
      events
      external_calls
      external_io
      transaction_boundary
      concurrency
    ].freeze

    EVIDENCE_STATUSES = %w[
      semantic_preservation_verified
      non_equivalent
      unverified
      out_of_scope
      not_run
      implemented_not_run
      blocked
      rejected
    ].freeze

    COMPARISON_STATUSES = %w[equivalent non_equivalent unverified out_of_scope].freeze

    MUTATIONS = {
      "db_update_omitted" => {
        "scenario" => "approve_allowed",
        "expected_channel" => "db",
        "expected_token" => "db_update",
        "description" => "same return/events, but the leave_requests DB update is omitted"
      },
      "partial_update_on_exception" => {
        "scenario" => "approve_failure_rollback",
        "expected_channel" => "db",
        "expected_token" => "db_",
        "description" => "exception path leaves a partial DB update instead of rolling back"
      },
      "exception_swallowed" => {
        "scenario" => "approve_failure_rollback",
        "expected_channel" => "exceptions",
        "expected_token" => "exception_swallowed",
        "description" => "persistence exception is swallowed and turned into a normal response"
      },
      "event_missing" => {
        "scenario" => "approve_allowed",
        "expected_channel" => "events",
        "expected_token" => "event_missing",
        "description" => "same return and DB update, but the approval notification event is missing"
      },
      "event_order_reversed" => {
        "scenario" => "approve_allowed",
        "expected_channel" => "events",
        "expected_token" => "event_order",
        "description" => "same events and payloads, but emission order is reversed"
      },
      "concurrent_double_execution" => {
        "scenario" => "concurrent_approve_idempotent",
        "expected_channel" => "concurrency",
        "expected_token" => "concurrent_double_execution",
        "description" => "idempotent replay executes the approval twice and emits duplicate writes/events"
      }
    }.freeze

    RULE_CANDIDATES = [
      {
        "id" => "gap200-leave-authorized",
        "rule_id" => "RF-RULE-AUTH-001",
        "proposed_function" => {
          "name" => "leave_authorized",
          "source_expression" => 'actor.role == "manager" && actor.department == owner.department',
          "body_expression" => 'actor_role == "manager" && actor_department == owner_department',
          "parameters" => [
            { "name" => "actor_role", "type" => "String", "domain" => %w[manager member admin other] },
            { "name" => "actor_department", "type" => "String", "domain" => %w[sales ops other] },
            { "name" => "owner_department", "type" => "String", "domain" => %w[sales ops other] }
          ]
        }
      },
      {
        "id" => "gap200-fee-within-limit",
        "rule_id" => "RF-RULE-CALC-001",
        "proposed_function" => {
          "name" => "fee_within_limit",
          "source_expression" => "amount <= 250",
          "body_expression" => "amount <= 250",
          "parameters" => [
            { "name" => "amount", "type" => "Integer", "domain" => [0, 1, 10, 249, 250, 251, 374, 375, 750, 751] }
          ]
        }
      },
      {
        "id" => "gap200-balance-sufficient",
        "rule_id" => "RF-RULE-CALC-001",
        "proposed_function" => {
          "name" => "balance_sufficient",
          "source_expression" => "used + requested_days <= total",
          "body_expression" => "used + requested_days <= total",
          "parameters" => [
            { "name" => "used", "type" => "Integer", "domain" => [0, 1, 4, 5] },
            { "name" => "requested_days", "type" => "Integer", "domain" => [0, 1, 5, 6] },
            { "name" => "total", "type" => "Integer", "domain" => [0, 5, 10] }
          ]
        }
      },
      {
        "id" => "gap200-approval-open",
        "rule_id" => "RF-RULE-APPROVAL-001",
        "proposed_function" => {
          "name" => "approval_open",
          "source_expression" => "approved_by_id == 0",
          "body_expression" => "approved_by_id == 0",
          "parameters" => [
            { "name" => "approved_by_id", "type" => "Integer", "domain" => [0, 1, 7] }
          ]
        }
      }
    ].freeze

    SCENARIOS = [
      {
        "id" => "balance_allowed",
        "operation" => "balance",
        "actor" => { "id" => 2, "role" => "manager", "department" => "sales" },
        "employee_id" => 1
      },
      {
        "id" => "balance_forbidden",
        "operation" => "balance",
        "actor" => { "id" => 1, "role" => "member", "department" => "sales" },
        "employee_id" => 1
      },
      {
        "id" => "create_allowed_boundary",
        "operation" => "create",
        "actor" => { "id" => 2, "role" => "manager", "department" => "sales" },
        "employee_id" => 1,
        "amount" => 250,
        "idempotency_key" => "key-1"
      },
      {
        "id" => "create_amount_limit_rejected",
        "operation" => "create",
        "actor" => { "id" => 2, "role" => "manager", "department" => "sales" },
        "employee_id" => 1,
        "amount" => 251,
        "idempotency_key" => "key-2"
      },
      {
        "id" => "approve_allowed",
        "operation" => "approve",
        "actor" => { "id" => 2, "role" => "manager", "department" => "sales" },
        "request_id" => 1,
        "idempotency_key" => "approve-key-1"
      },
      {
        "id" => "approve_conflict_already_approved",
        "operation" => "approve",
        "actor" => { "id" => 2, "role" => "manager", "department" => "sales" },
        "request_id" => 2,
        "idempotency_key" => "approve-key-2"
      },
      {
        "id" => "approve_failure_rollback",
        "operation" => "approve",
        "actor" => { "id" => 2, "role" => "manager", "department" => "sales" },
        "request_id" => 1,
        "idempotency_key" => "approve-fail",
        "inject_failure" => true
      },
      {
        "id" => "concurrent_approve_idempotent",
        "operation" => "concurrent_approve",
        "actor" => { "id" => 2, "role" => "manager", "department" => "sales" },
        "request_id" => 1,
        "attempts" => [
          { "idempotency_key" => "concurrent-key-1", "expected_lock_version" => 0 },
          { "idempotency_key" => "concurrent-key-1", "expected_lock_version" => 1 }
        ]
      },
      {
        "id" => "concurrent_approve_conflict",
        "operation" => "concurrent_approve",
        "actor" => { "id" => 2, "role" => "manager", "department" => "sales" },
        "request_id" => 1,
        "attempts" => [
          { "idempotency_key" => "conflict-key-1", "expected_lock_version" => 0 },
          { "idempotency_key" => "conflict-key-2", "expected_lock_version" => 1 }
        ]
      }
    ].freeze

    SCENARIO_BY_ID = SCENARIOS.to_h { |scenario| [scenario.fetch("id"), scenario] }.freeze
    SCENARIO_IDS = SCENARIOS.map { |scenario| scenario.fetch("id") }.freeze

    class InvalidInput < ArgumentError; end
    class ApprovalPersistenceError < StandardError; end

    module_function

    def deep_copy(value)
      JSON.parse(JSON.generate(value))
    end

    def canonical_value(value)
      case value
      when Hash
        value.keys.map(&:to_s).sort.to_h do |key|
          [key, canonical_value(value.key?(key) ? value[key] : value[key.to_sym])]
        end
      when Array
        value.map { |item| canonical_value(item) }
      else
        value
      end
    end

    def canonical_equal?(left, right)
      canonical_value(left) == canonical_value(right)
    end

    def canonical_sha256(value)
      ExtractionEffectiveness.canonical_sha256(canonical_value(value))
    end

    def default_initial_state
      {
        "employees" => {
          "1" => {
            "id" => 1, "role" => "member", "department" => "sales",
            "annual_leave_total" => 20, "leave_used" => 5
          },
          "2" => {
            "id" => 2, "role" => "manager", "department" => "sales",
            "annual_leave_total" => 20, "leave_used" => 0
          },
          "3" => {
            "id" => 3, "role" => "manager", "department" => "ops",
            "annual_leave_total" => 20, "leave_used" => 0
          }
        },
        "leave_requests" => {
          "1" => {
            "id" => 1, "employee_id" => 1, "requested_days" => 2,
            "approved_by_id" => 0, "request_key" => nil,
            "status" => "pending", "lock_version" => 0
          },
          "2" => {
            "id" => 2, "employee_id" => 1, "requested_days" => 2,
            "approved_by_id" => 2, "request_key" => "existing",
            "status" => "approved", "lock_version" => 1
          }
        }
      }
    end

    # GAP.200.1: fixed input domain, aliases, preconditions, return values,
    # exceptions, DB diff, event order/count, external calls, transaction
    # boundary, concurrency allowed results, and explicit tolerances.
    def default_contract
      {
        "schema_version" => 1,
        "kind" => "rails_formal_gap_200_observation_contract",
        "contract_version" => "1.0.0",
        "input_domain" => {
          "actor_role" => %w[manager member admin other],
          "actor_department" => %w[sales ops other],
          "owner_department" => %w[sales ops other],
          "amount" => [0, 1, 10, 249, 250, 251, 374, 375, 750, 751],
          "used" => [0, 1, 4, 5],
          "requested_days" => [0, 1, 5, 6],
          "total" => [0, 5, 10],
          "approved_by_id" => [0, 1, 7],
          "request_id" => [1, 2],
          "idempotency_key" => %w[approve-key-1 approve-key-2 concurrent-key-1 conflict-key-1 conflict-key-2]
        },
        "aliases" => {
          "actor.role" => "actor_role",
          "actor.department" => "actor_department",
          "owner.department" => "owner_department",
          "request.approved_by_id" => "approved_by_id",
          "request.lock_version" => "lock_version",
          "current_user.id" => "actor_id",
          "params[:amount]" => "amount",
          "params[:idempotency_key]" => "idempotency_key"
        },
        "preconditions" => [
          "actor is non-nil and authenticated before the operation body",
          "owner/request records exist in the declared neutral initial DB state",
          "amount is a non-negative Integer inside the declared input domain",
          "approved_by_id is an Integer with 0 meaning open and non-zero meaning approved",
          "external calls use the deterministic neutral ExternalGateway stub, never a real remote endpoint",
          "time and randomness are deterministic within the isolated replay"
        ],
        "return_values" => {
          "balance_allowed" => { "status" => 200, "body" => { "remaining" => 15 } },
          "balance_forbidden" => { "status" => 403, "body" => { "error" => "forbidden" } },
          "create_allowed_boundary" => {
            "status" => 200,
            "body" => { "fee" => 30, "request_key" => "aaaaaaaaaaaaaaaa", "quote" => 1250, "at" => 1_767_225_600 }
          },
          "create_amount_limit_rejected" => { "status" => 400, "body" => { "error" => "bad_request" } },
          "approve_allowed" => { "status" => 200, "body" => { "status" => "approved" } },
          "approve_conflict_already_approved" => { "status" => 409, "body" => { "error" => "conflict" } },
          "approve_failure_rollback" => nil,
          "concurrent_approve_idempotent" => { "status" => 200, "body" => { "status" => "approved" } },
          "concurrent_approve_conflict" => { "status" => 409, "body" => { "error" => "conflict" } }
        },
        "exceptions" => {
          "approve_failure_rollback" => {
            "class" => "RailsFormal::Gap200SideeffectEquiv::ApprovalPersistenceError",
            "message" => "approval persistence failed"
          }
        },
        "db_diff" => {
          "compare" => %w[initial_state writes final_state rollback partial_updates],
          "allow_partial_updates" => false,
          "allow_rollback_mismatch" => false,
          "write_order_matters" => true
        },
        "events" => {
          "ordered" => true,
          "compare" => %w[name payload count],
          "duplicates_forbidden_for_idempotent_replay" => true
        },
        "external_calls" => {
          "ordered" => true,
          "compare" => %w[target operation arguments result status],
          "real_remote_network" => "out_of_scope"
        },
        "transaction_boundary" => {
          "required_sequence_for_commit" => %w[begin commit],
          "required_sequence_for_failure" => %w[begin rollback],
          "rollback_must_restore_state" => true
        },
        "concurrency" => {
          "allowed_results" => %w[ok idempotent_replay conflict],
          "optimistic_lock_required" => true,
          "idempotency_required" => true,
          "double_execution_allowed" => false,
          "out_of_scope" => [
            "arbitrary multi-process race scheduling",
            "database isolation levels other than declared optimistic lock/idempotency replay"
          ]
        },
        "required_channels" => REQUIRED_OBSERVATION_CHANNELS,
        "scenario_expectations" => {
          "approve_allowed" => {
            "expected_return_value" => { "status" => 200, "body" => { "status" => "approved" } },
            "expected_rollback" => false,
            "expected_events" => [
              { "name" => "approval_audited", "payload" => { "request_id" => 1, "actor_id" => 2 } },
              { "name" => "approval_notified", "payload" => { "request_id" => 1, "status" => "approved" } }
            ]
          },
          "approve_failure_rollback" => {
            "expected_exception" => {
              "class" => "RailsFormal::Gap200SideeffectEquiv::ApprovalPersistenceError",
              "message" => "approval persistence failed"
            },
            "expected_rollback" => true,
            "allowed_return_values" => [nil]
          },
          "concurrent_approve_idempotent" => {
            "allowed_results" => %w[ok idempotent_replay],
            "allowed_return_values" => [{ "status" => 200, "body" => { "status" => "approved" } }],
            "double_execution_allowed" => false,
            "expected_rollback" => false
          },
          "concurrent_approve_conflict" => {
            "allowed_results" => %w[ok conflict],
            "allowed_return_values" => [{ "status" => 409, "body" => { "error" => "conflict" } }],
            "double_execution_allowed" => false,
            "expected_rollback" => false
          }
        },
        "tolerances" => {
          "sql_count" => {
            "allowed_delta" => 0,
            "approved" => false,
            "basis" => "No SQL-count tolerance is approved; exact effect/DB sequence is required."
          },
          "performance" => {
            "approved" => false,
            "basis" => "Performance is not an observation channel and remains out_of_scope."
          }
        },
        "unobserved" => [
          "real production network latency and availability",
          "arbitrary database isolation/race schedules beyond the declared concurrency scenarios",
          "background jobs, dynamic dispatch, and metaprogramming outside the neutral fixture",
          "performance and wall-clock timing"
        ],
        "external_io" => {
          "required_status" => "stubbed_observed",
          "unverified_statuses" => %w[unverified unknown],
          "out_of_scope_statuses" => %w[out_of_scope unsupported]
        }
      }
    end

    # Renders and loads the centralized rules through the existing W-RF03.3
    # renderer so the "after" variant executes the extracted module rather than
    # repeating inline guards.
    def rendered_domain_module
      @rendered_domain_module ||= begin
        source = ExtractionEquivalence.render_domain_module(RULE_CANDIDATES)
        inner = source.sub(/\A.*?^module ExtractionDomainRules\n/m, "").sub(/\nend\s*\z/, "")
        loaded = Module.new
        loaded.module_eval(inner, "(gap200_rendered_domain_rules)", 1)
        loaded
      end
    end

    def rendered_domain_module_source
      ExtractionEquivalence.render_domain_module(RULE_CANDIDATES)
    end

    class NeutralExecutor
      def initialize(variant:, mutation: nil)
        @variant = variant.to_s
        @mutation = mutation ? mutation.to_s : nil
        @state = Gap200SideeffectEquiv.deep_copy(Gap200SideeffectEquiv.default_initial_state)
        @initial_state = Gap200SideeffectEquiv.deep_copy(@state)
        @effects = []
        @events = []
        @db_writes = []
        @transactions = []
        @external_calls = []
        @exceptions = []
        @idempotency = {}
        @idempotent_replays = 0
        @executions = 0
        @attempts = 1
        @concurrency = {}
      end

      def run(scenario)
        result = case scenario.fetch("operation")
                 when "balance" then run_balance(scenario)
                 when "create" then run_create(scenario)
                 when "approve" then run_approve(scenario)
                 when "concurrent_approve" then run_concurrent_approve(scenario)
                 else raise InvalidInput, "unknown scenario operation #{scenario['operation'].inspect}"
                 end
        build_trace(scenario, result)
      end

      private

      def deep_copy(value)
        Gap200SideeffectEquiv.deep_copy(value)
      end

      def snapshot_db
        deep_copy(@state)
      end

      def record_effect(kind, operation)
        @effects << {
          "order" => @effects.length + 1,
          "kind" => kind,
          "operation" => operation
        }
      end

      def record_event(name, payload)
        return if @mutation == "event_missing" && name == "approval_notified"

        @events << {
          "order" => @events.length + 1,
          "name" => name,
          "event" => name,
          "payload" => deep_copy(payload)
        }
      end

      def record_exception(error)
        @exceptions << {
          "order" => @exceptions.length + 1,
          "class" => error.class.name,
          "message" => error.message
        }
      end

      def record_transaction(boundary, state_restored)
        @transactions << {
          "order" => @transactions.length + 1,
          "boundary" => boundary,
          "state_restored" => state_restored
        }
      end

      def apply_db_write(table, record_id, attributes)
        return if @mutation == "db_update_omitted"

        key = record_id.to_s
        current = @state.fetch(table).fetch(key)
        @state[table][key] = current.merge(attributes)
        @db_writes << {
          "order" => @db_writes.length + 1,
          "table" => table,
          "id" => record_id.to_i,
          "operation" => "update",
          "attributes" => deep_copy(attributes),
          "committed" => nil
        }
      end

      def authorized?(actor, owner)
        if @variant == "after"
          Gap200SideeffectEquiv.rendered_domain_module.leave_authorized(
            actor.fetch("role"), actor.fetch("department"), owner.fetch("department")
          )
        else
          actor.fetch("role") == "manager" && actor.fetch("department") == owner.fetch("department")
        end
      end

      def fee_within_limit?(amount)
        if @variant == "after"
          Gap200SideeffectEquiv.rendered_domain_module.fee_within_limit(amount)
        else
          amount <= 250
        end
      end

      def approval_open?(approved_by_id)
        if @variant == "after"
          Gap200SideeffectEquiv.rendered_domain_module.approval_open(approved_by_id)
        else
          approved_by_id == 0
        end
      end

      def run_balance(scenario)
        actor = scenario.fetch("actor")
        record_effect("db_read", "Employee.find")
        owner = @state.fetch("employees").fetch(scenario.fetch("employee_id").to_s)
        record_effect("guard", 'actor.role == "manager" && actor.department == owner.department')
        unless authorized?(actor, owner)
          return { "status" => 403, "body" => { "error" => "forbidden" } }
        end

        remaining = owner.fetch("annual_leave_total") - owner.fetch("leave_used")
        { "status" => 200, "body" => { "remaining" => remaining } }
      end

      def run_create(scenario)
        actor = scenario.fetch("actor")
        amount = scenario.fetch("amount")
        record_effect("db_read", "Employee.find")
        owner = @state.fetch("employees").fetch(scenario.fetch("employee_id").to_s)
        record_effect("guard", 'actor.role == "manager" && actor.department == owner.department')
        unless authorized?(actor, owner)
          return { "status" => 403, "body" => { "error" => "forbidden" } }
        end

        record_effect("guard", "amount <= 250")
        unless fee_within_limit?(amount)
          return { "status" => 400, "body" => { "error" => "bad_request" } }
        end

        fee = (amount / 10) + (amount < 375 ? 5 : 3)
        request_time = Time.utc(2026, 1, 1, 0, 0, 0)
        request_key = "a" * 16
        quote = 1000 + amount
        record_effect("time_read", "Time.now")
        record_effect("random_read", "SecureRandom.hex")
        record_effect("external_api", "ExternalGateway.quote")
        @external_calls << {
          "order" => @external_calls.length + 1,
          "target" => "ExternalGateway",
          "operation" => "quote",
          "arguments" => { "amount" => amount },
          "result" => quote,
          "status" => "stubbed"
        }
        record_event("quote_issued", { "amount" => amount, "fee" => fee })
        {
          "status" => 200,
          "body" => {
            "fee" => fee,
            "request_key" => request_key,
            "quote" => quote,
            "at" => request_time.to_i
          }
        }
      end

      def run_approve(scenario)
        actor = scenario.fetch("actor")
        request_id = scenario.fetch("request_id")
        idempotency_key = scenario["idempotency_key"]
        record_effect("db_read", "LeaveRequest.find")
        request = @state.fetch("leave_requests")[request_id.to_s]
        return { "status" => 404, "body" => { "error" => "not_found" } } if request.nil?

        owner = @state.fetch("employees").fetch(request.fetch("employee_id").to_s)
        record_effect("guard", 'actor.role == "manager" && actor.department == owner.department')
        unless authorized?(actor, owner)
          return { "status" => 403, "body" => { "error" => "forbidden" } }
        end

        if idempotency_key && @idempotency.key?(idempotency_key) && @mutation != "concurrent_double_execution"
          @idempotent_replays += 1
          return deep_copy(@idempotency.fetch(idempotency_key))
        end

        open = approval_open?(request.fetch("approved_by_id"))
        unless open || @mutation == "concurrent_double_execution"
          return { "status" => 409, "body" => { "error" => "conflict" } }
        end

        @executions += 1
        snapshot = snapshot_db
        response = { "status" => 200, "body" => { "status" => "approved" } }
        record_transaction("begin", nil)
        record_effect("transaction", "BEGIN")
        record_effect("audit_write", "record.audit_approval!")
        record_event("approval_audited", { "request_id" => request_id, "actor_id" => actor.fetch("id") })
        attributes = {
          "approved_by_id" => actor.fetch("id"),
          "request_key" => idempotency_key,
          "status" => "approved",
          "lock_version" => request.fetch("lock_version").to_i + 1
        }
        apply_db_write("leave_requests", request_id, attributes)
        record_effect("db_write", "LeaveRequest.update!")

        if scenario["inject_failure"]
          if @mutation == "exception_swallowed"
            @state = snapshot
            record_transaction("rollback", true)
            return response
          end

          begin
            raise ApprovalPersistenceError, "approval persistence failed"
          rescue ApprovalPersistenceError => error
            record_exception(error)
            if @mutation == "partial_update_on_exception"
              record_transaction("rollback", false)
            else
              @state = snapshot
              record_transaction("rollback", true)
            end
            return nil
          end
        end

        record_event("approval_notified", { "request_id" => request_id, "status" => "approved" })
        record_transaction("commit", true)
        @idempotency[idempotency_key] = deep_copy(response) if idempotency_key
        response
      end

      def run_concurrent_approve(scenario)
        attempt_rows = scenario.fetch("attempts")
        @attempts = attempt_rows.length
        outcomes = []
        attempt_rows.each do |attempt|
          attempt_scenario = scenario.merge(
            "operation" => "approve",
            "idempotency_key" => attempt.fetch("idempotency_key"),
            "inject_failure" => false
          )
          outcomes << run_approve(attempt_scenario)
        end

        final_lock_version = @state.dig("leave_requests", scenario.fetch("request_id").to_s, "lock_version").to_i
        unique_keys = attempt_rows.map { |row| row.fetch("idempotency_key") }.uniq
        @concurrency = {
          "attempts" => @attempts,
          "executions" => @executions,
          "double_execution" => @executions > 1,
          "optimistic_lock" => {
            "expected_version" => attempt_rows.first.fetch("expected_lock_version"),
            "actual_version" => final_lock_version,
            "conflict_detected" => outcomes.uniq.length > 1
          },
          "idempotency" => {
            "keys" => attempt_rows.map { |row| row.fetch("idempotency_key") },
            "unique_key_count" => unique_keys.length,
            "replay_count" => @idempotent_replays,
            "duplicate_prevented" => @executions == 1
          },
          "outcomes" => deep_copy(outcomes),
          "allowed_results" => %w[ok idempotent_replay conflict]
        }
        outcomes.last
      end

      def concurrency_summary
        return @concurrency unless @concurrency.empty?

        {
          "attempts" => @attempts,
          "executions" => @executions,
          "double_execution" => @executions > 1,
          "optimistic_lock" => {
            "expected_version" => 0,
            "actual_version" => @state.dig("leave_requests", "1", "lock_version").to_i,
            "conflict_detected" => false
          },
          "idempotency" => {
            "keys" => [],
            "unique_key_count" => 0,
            "replay_count" => @idempotent_replays,
            "duplicate_prevented" => @executions <= 1
          },
          "outcomes" => [],
          "allowed_results" => %w[ok idempotent_replay conflict]
        }
      end

      def build_trace(scenario, return_value)
        events = deep_copy(@events)
        if @mutation == "event_order_reversed"
          events = events.reverse.each_with_index.map { |entry, index| entry.merge("order" => index + 1) }
        end

        rolled_back_with_restore = @transactions.any? do |entry|
          entry["boundary"] == "rollback" && entry["state_restored"] == true
        end
        writes = deep_copy(@db_writes).map do |entry|
          entry.merge("committed" => !rolled_back_with_restore)
        end
        final_state = snapshot_db
        rollback = @transactions.any? { |entry| entry["boundary"] == "rollback" }
        partial_updates = rollback && !canonical_equal_snapshot(final_state, @initial_state) ? ["leave_requests:1"] : []

        {
          "schema_version" => 1,
          "kind" => "rails_formal_gap_200_extended_observation",
          "scenario_id" => scenario.fetch("id"),
          "operation" => scenario.fetch("operation"),
          "variant" => @variant,
          "mutation" => @mutation,
          "input" => deep_copy(scenario),
          "return_value" => deep_copy(return_value),
          "return" => { "value" => deep_copy(return_value), "present" => !return_value.nil? },
          "side_effects" => deep_copy(@effects),
          "db" => {
            "initial_state" => deep_copy(@initial_state),
            "final_state" => final_state,
            "writes" => writes,
            "transactions" => deep_copy(@transactions),
            "rollback" => rollback,
            "partial_updates" => partial_updates
          },
          "db_updates" => writes,
          "exceptions" => deep_copy(@exceptions),
          "events" => events,
          "external_calls" => deep_copy(@external_calls),
          "transaction_boundary" => deep_copy(@transactions),
          "concurrency" => deep_copy(concurrency_summary),
          "channels_observed" => REQUIRED_OBSERVATION_CHANNELS.dup,
          "unobserved_channels" => [],
          "out_of_scope_channels" => ["production_external_network_io"],
          "external_io" => {
            "status" => "stubbed_observed",
            "channels" => ["ExternalGateway.quote"],
            "stub" => "deterministic neutral ExternalGateway",
            "real_remote_io" => "out_of_scope"
          }
        }
      end

      def canonical_equal_snapshot(left, right)
        Gap200SideeffectEquiv.canonical_equal?(left, right)
      end
    end

    def observe_scenario(scenario_id, variant: "after", mutation: nil)
      id = scenario_id.to_s
      scenario = SCENARIO_BY_ID[id]
      raise InvalidInput, "unknown scenario #{id.inspect}" unless scenario

      variant_name = variant.to_s
      raise InvalidInput, "variant must be before or after" unless %w[before after].include?(variant_name)

      mutation_name = mutation ? mutation.to_s : nil
      if mutation_name && !MUTATIONS.key?(mutation_name)
        raise InvalidInput, "unknown mutation #{mutation_name.inspect}"
      end

      NeutralExecutor.new(variant: variant_name, mutation: mutation_name).run(deep_copy(scenario))
    end

    def observe(scenario_id, variant: "after", mutation: nil)
      observe_scenario(scenario_id, variant: variant, mutation: mutation)
    end

    def normalize_trace(raw)
      trace = raw.is_a?(Hash) ? deep_copy(raw) : {}
      return_value = if trace.key?("return_value")
                       trace["return_value"]
                     elsif trace["return"].is_a?(Hash) && trace["return"].key?("value")
                       trace["return"]["value"]
                     else
                       trace["return"]
                     end

      db_raw = trace["db"] || trace["db_updates"]
      db = if db_raw.is_a?(Hash)
             {
               "initial_state" => db_raw["initial_state"] || trace["initial_db"],
               "final_state" => db_raw["final_state"] || trace["final_db"],
               "writes" => Array(db_raw["writes"] || db_raw["updates"]).map { |entry| normalize_operation_entry(entry) },
               "transactions" => Array(db_raw["transactions"] || trace["transaction_boundary"]).map { |entry| normalize_operation_entry(entry) },
               "rollback" => db_raw.key?("rollback") ? db_raw["rollback"] : nil,
               "partial_updates" => Array(db_raw["partial_updates"]).map { |entry| normalize_entry(entry) }
             }
           else
             {
               "initial_state" => trace["initial_db"],
               "final_state" => trace["final_db"],
               "writes" => Array(db_raw).map { |entry| normalize_operation_entry(entry) },
               "transactions" => Array(trace["transaction_boundary"]).map { |entry| normalize_operation_entry(entry) },
               "rollback" => trace["rollback"],
               "partial_updates" => Array(trace["partial_updates"]).map { |entry| normalize_entry(entry) }
             }
           end

      exceptions_raw = if trace.key?("exceptions")
                         trace["exceptions"]
                       else
                         trace["exception"]
                       end
      exceptions = case exceptions_raw
                   when Array
                     exceptions_raw.map { |entry| normalize_exception(entry) }
                   when Hash
                     exceptions_raw.empty? ? [] : [normalize_exception(exceptions_raw)]
                   when nil
                     []
                   else
                     [{ "class" => exceptions_raw.class.name, "message" => exceptions_raw.to_s }]
                   end

      events = Array(trace["events"] || trace["emitted_events"]).each_with_index.map do |entry, index|
        row = normalize_entry(entry)
        {
          "order" => row["order"] || index + 1,
          "name" => row["name"] || row["event"] || row["type"] || row["kind"] || row["value"],
          "payload" => row.key?("payload") ? row["payload"] : {}
        }
      end

      external_calls = Array(trace["external_calls"]).each_with_index.map do |entry, index|
        row = normalize_operation_entry(entry)
        row["order"] ||= index + 1
        row
      end

      {
        "schema_version" => trace["schema_version"] || 1,
        "kind" => trace["kind"],
        "scenario_id" => trace["scenario_id"],
        "operation" => trace["operation"],
        "variant" => trace["variant"],
        "mutation" => trace["mutation"],
        "input" => trace["input"],
        "return_value" => return_value,
        "side_effects" => Array(trace["side_effects"] || trace["effects"]).map { |entry| normalize_operation_entry(entry) },
        "db" => db,
        "exceptions" => exceptions,
        "events" => events,
        "external_calls" => external_calls,
        "transaction_boundary" => Array(trace["transaction_boundary"]).map { |entry| normalize_operation_entry(entry) },
        "concurrency" => trace["concurrency"].is_a?(Hash) ? normalize_entry(trace["concurrency"]) : {},
        "channels_observed" => trace.key?("channels_observed") ? Array(trace["channels_observed"]).map(&:to_s) : nil,
        "unobserved_channels" => Array(trace["unobserved_channels"]).map(&:to_s),
        "out_of_scope_channels" => Array(trace["out_of_scope_channels"]).map(&:to_s),
        "external_io" => trace.key?("external_io") ? trace["external_io"] : nil,
        "external_io_present" => trace.key?("external_io")
      }
    end

    def normalize_entry(entry)
      entry.is_a?(Hash) ? deep_copy(entry) : { "value" => entry }
    end

    def normalize_operation_entry(entry)
      return deep_copy(entry) if entry.is_a?(Hash)

      { "kind" => "effect", "operation" => entry.to_s, "value" => entry }
    end

    def normalize_exception(entry)
      row = entry.is_a?(Hash) ? deep_copy(entry) : { "class" => entry.to_s }
      {
        "order" => row["order"] || 1,
        "class" => row["class"] || row["type"] || row["exception_class"],
        "message" => row["message"] || row["exception_message"] || ""
      }
    end

    def mismatch(channel, kind, before_value, after_value, detail = nil)
      row = {
        "channel" => channel,
        "kind" => kind,
        "before" => before_value,
        "after" => after_value
      }
      row["detail"] = detail if detail
      row
    end

    def compare_observations(before_raw, after_raw, contract = nil, scenario_id: nil)
      active_contract = contract || default_contract
      before_trace = normalize_trace(before_raw)
      after_trace = normalize_trace(after_raw)
      scenario_key = (scenario_id || before_trace["scenario_id"] || after_trace["scenario_id"]).to_s
      expectations = active_contract.dig("scenario_expectations", scenario_key) || {}
      mismatches = []

      # Return value equality is necessary but never sufficient.
      unless canonical_equal?(before_trace["return_value"], after_trace["return_value"])
        mismatches << mismatch("return_value", "return_value_mismatch",
                               before_trace["return_value"], after_trace["return_value"])
      end

      mismatches.concat(compare_side_effects(before_trace, after_trace))
      mismatches.concat(compare_db(before_trace, after_trace))
      mismatches.concat(compare_exceptions(before_trace, after_trace, expectations))
      mismatches.concat(compare_events(before_trace, after_trace))
      mismatches.concat(compare_external_calls(before_trace, after_trace))
      mismatches.concat(compare_transactions(before_trace, after_trace))
      mismatches.concat(compare_concurrency(before_trace, after_trace))
      mismatches.concat(expectation_violations(before_trace, after_trace, expectations))

      coverage = coverage_status(before_trace, after_trace, active_contract)
      ignored_channels = (coverage[:unverified] + coverage[:out_of_scope]).flat_map do |channel|
        channel == "db_updates" ? %w[db_updates db] : [channel]
      end
      effective_mismatches = mismatches.reject { |row| ignored_channels.include?(row["channel"].to_s) }
      mismatches = effective_mismatches

      status = if mismatches.any?
                 "non_equivalent"
               elsif coverage[:out_of_scope].any?
                 "out_of_scope"
               elsif coverage[:unverified].any?
                 "unverified"
               else
                 "equivalent"
               end

      reason = case status
               when "non_equivalent"
                 "extended observation mismatch: #{mismatches.map { |row| row['kind'] }.uniq.join(', ')}"
               when "out_of_scope"
                 "out-of-scope observation channel(s): #{coverage[:out_of_scope].uniq.join(', ')}; semantic preservation not promoted"
               when "unverified"
                 "unobserved or unverified channel(s): #{coverage[:unverified].uniq.join(', ')}; semantic preservation not promoted"
               else
                 "extended observation traces match across return value, side effects, DB writes/rollback, exceptions, event order/payload, external calls, transaction boundary, and concurrency"
               end

      {
        "schema_version" => 1,
        "kind" => "rails_formal_gap_200_trace_comparison",
        "scenario_id" => scenario_key,
        "status" => status,
        "classification" => status,
        "equivalent" => status == "equivalent",
        "semantic_preservation_claimed" => status == "equivalent",
        "promoted_to_semantic_preservation" => status == "equivalent",
        "reason" => reason,
        "mismatches" => mismatches,
        "unobserved_channels" => coverage[:unverified].uniq,
        "out_of_scope_channels" => coverage[:out_of_scope].uniq,
        "before_trace_sha256" => canonical_sha256(before_trace),
        "after_trace_sha256" => canonical_sha256(after_trace)
      }
    end

    def compare_traces(before_raw, after_raw, contract = nil, scenario_id: nil)
      compare_observations(before_raw, after_raw, contract, scenario_id: scenario_id)
    end

    def compare(before_raw, after_raw, contract = nil, scenario_id: nil)
      compare_observations(before_raw, after_raw, contract, scenario_id: scenario_id)
    end

    def equivalent?(before_raw, after_raw, contract = nil, scenario_id: nil)
      compare_observations(before_raw, after_raw, contract, scenario_id: scenario_id)["equivalent"] == true
    end

    def non_equivalent?(before_raw, after_raw, contract = nil, scenario_id: nil)
      compare_observations(before_raw, after_raw, contract, scenario_id: scenario_id)["status"] == "non_equivalent"
    end

    # Aggregate helper for callers that already have before/after traces or
    # explicit case pairs. Empty domains and mismatched case sets fail closed.
    def verify_equivalence(cases: nil, before: nil, after: nil, contract: nil, scenario_id: nil)
      active_contract = contract || default_contract
      pairs = []
      if cases
        Array(cases).each_with_index do |entry, index|
          next unless entry.is_a?(Hash)

          id = entry["id"] || entry[:id] || "case-#{index}"
          pairs << [id, entry["before"] || entry[:before], entry["after"] || entry[:after]]
        end
      elsif before.is_a?(Array) && after.is_a?(Array)
        if before.length == after.length
          before.each_with_index do |entry, index|
            id = entry.is_a?(Hash) && entry["scenario_id"] ? entry["scenario_id"] : "case-#{index}"
            pairs << [id, entry, after[index]]
          end
        end
      elsif !before.nil? && !after.nil?
        id = scenario_id || (before.is_a?(Hash) ? before["scenario_id"] : nil)
        pairs << [id.to_s, before, after]
      end

      if pairs.empty?
        return {
          "schema_version" => 1,
          "kind" => "rails_formal_gap_200_equivalence_verification",
          "status" => "unverified",
          "equivalent" => false,
          "promoted_to_semantic_preservation" => false,
          "reason" => "empty_domain_or_missing_trace_pairs; semantic preservation not promoted",
          "comparisons" => []
        }
      end

      comparisons = pairs.map do |id, before_trace, after_trace|
        compare_observations(before_trace, after_trace, active_contract, scenario_id: id).merge("id" => id)
      end
      status = if comparisons.any? { |row| row["status"] == "non_equivalent" }
                 "non_equivalent"
               elsif comparisons.any? { |row| row["status"] == "out_of_scope" }
                 "out_of_scope"
               elsif comparisons.any? { |row| row["status"] == "unverified" }
                 "unverified"
               else
                 "semantic_preservation_verified"
               end
      promoted = status == "semantic_preservation_verified"
      {
        "schema_version" => 1,
        "kind" => "rails_formal_gap_200_equivalence_verification",
        "status" => status,
        "equivalent" => promoted,
        "promoted_to_semantic_preservation" => promoted,
        "reason" => promoted ? "all supplied before/after extended observation traces match under contract" : "aggregate status #{status}; semantic preservation not promoted",
        "comparisons" => comparisons
      }
    end

    def compare_side_effects(before_trace, after_trace)
      return [] unless before_trace["side_effects"] || after_trace["side_effects"]

      before_rows = before_trace["side_effects"].map { |row| row.slice("kind", "operation") }
      after_rows = after_trace["side_effects"].map { |row| row.slice("kind", "operation") }
      return [] if canonical_equal?(before_rows, after_rows)

      before_names = before_rows.map { |row| "#{row['kind']}:#{row['operation']}" }
      after_names = after_rows.map { |row| "#{row['kind']}:#{row['operation']}" }
      kind = if before_names.length > after_names.length && (before_names - after_names).any?
               "side_effect_missing"
             elsif after_names.length > before_names.length
               "side_effect_extra"
             elsif before_names.sort == after_names.sort
               "side_effect_order_mismatch"
             else
               "side_effect_mismatch"
             end
      [mismatch("side_effects", kind, before_rows, after_rows)]
    end

    def compare_db(before_trace, after_trace)
      mismatches = []
      before_db = before_trace["db"]
      after_db = after_trace["db"]

      before_writes = before_db["writes"]
      after_writes = after_db["writes"]
      unless canonical_equal?(before_writes, after_writes)
        before_sig = before_writes.map { |row| canonical_value(row) }
        after_sig = after_writes.map { |row| canonical_value(row) }
        before_counts = before_sig.map { |row| JSON.generate(row) }.tally
        after_counts = after_sig.map { |row| JSON.generate(row) }.tally
        missing = before_counts.any? { |key, count| count > after_counts.fetch(key, 0) }
        extra = after_counts.any? { |key, count| count > before_counts.fetch(key, 0) }
        kind = if before_writes.length > after_writes.length && missing
                 "db_update_omitted"
               elsif after_writes.length > before_writes.length && extra
                 "db_extra_update"
               elsif before_writes.length == after_writes.length && missing && extra
                 "db_update_mismatch"
               elsif before_writes.map { |row| row.slice("table", "id", "operation") } ==
                     after_writes.map { |row| row.slice("table", "id", "operation") }
                 "db_write_order_mismatch"
               else
                 "db_update_mismatch"
               end
        mismatches << mismatch("db", kind, before_writes, after_writes)
      end

      unless canonical_equal?(before_db["final_state"], after_db["final_state"])
        mismatches << mismatch("db", "db_final_state_mismatch",
                               before_db["final_state"], after_db["final_state"])
      end
      unless canonical_equal?(before_db["initial_state"], after_db["initial_state"])
        mismatches << mismatch("db", "db_initial_state_mismatch",
                               before_db["initial_state"], after_db["initial_state"])
      end
      if before_db["rollback"] != after_db["rollback"]
        mismatches << mismatch("db", "db_rollback_mismatch",
                               before_db["rollback"], after_db["rollback"])
      end
      unless canonical_equal?(before_db["partial_updates"], after_db["partial_updates"])
        mismatches << mismatch("db", "db_partial_update_mismatch",
                               before_db["partial_updates"], after_db["partial_updates"])
      end
      mismatches
    end

    def compare_exceptions(before_trace, after_trace, expectations)
      before_rows = before_trace["exceptions"]
      after_rows = after_trace["exceptions"]
      return [] if canonical_equal?(before_rows, after_rows) &&
                   (before_rows.empty? || expectations["expected_exception"])
      return [] if before_rows.empty? && after_rows.empty?

      if before_rows.any? && after_rows.empty?
        return [mismatch("exceptions", "exception_swallowed", before_rows, after_rows)]
      end
      if before_rows.empty? && after_rows.any?
        return [mismatch("exceptions", "unexpected_exception", before_rows, after_rows)]
      end

      before_sig = before_rows.map { |row| [row["class"], row["message"]] }
      after_sig = after_rows.map { |row| [row["class"], row["message"]] }
      unless canonical_equal?(before_sig, after_sig)
        if before_rows.map { |row| row["class"] } != after_rows.map { |row| row["class"] }
          return [mismatch("exceptions", "exception_type_mismatch", before_rows, after_rows)]
        end

        return [mismatch("exceptions", "exception_message_mismatch", before_rows, after_rows)]
      end

      if expectations["expected_exception"].nil?
        return [mismatch("exceptions", "both_sides_failed_not_equivalent", before_rows, after_rows,
                         "both sides raised the same exception but no expected exception is declared in the contract")]
      end

      []
    end

    def compare_events(before_trace, after_trace)
      before_rows = before_trace["events"].map { |row| { "name" => row["name"], "payload" => row["payload"] } }
      after_rows = after_trace["events"].map { |row| { "name" => row["name"], "payload" => row["payload"] } }
      return [] if canonical_equal?(before_rows, after_rows)
      return [mismatch("events", "event_extra", before_rows, after_rows)] if before_rows.empty?

      before_names = before_rows.map { |row| row["name"] }
      after_names = after_rows.map { |row| row["name"] }
      if before_rows.length == after_rows.length && before_names == after_names
        return [mismatch("events", "event_payload_mismatch", before_rows, after_rows)]
      end

      before_counts = before_rows.map { |row| JSON.generate(canonical_value(row)) }.tally
      after_counts = after_rows.map { |row| JSON.generate(canonical_value(row)) }.tally
      missing = before_counts.any? { |key, count| count > after_counts.fetch(key, 0) }
      extra = after_counts.any? { |key, count| count > before_counts.fetch(key, 0) }

      if before_rows.length > after_rows.length && missing
        kind = "event_missing"
      elsif after_rows.length > before_rows.length && extra
        kind = "event_extra"
      elsif before_names.sort == after_names.sort && before_counts == after_counts
        kind = canonical_equal?(before_rows, after_rows.reverse) ? "event_order_reversed" : "event_order_changed"
      elsif before_names.sort == after_names.sort
        kind = "event_missing_or_payload_mismatch"
      else
        kind = "event_sequence_mismatch"
      end
      [mismatch("events", kind, before_rows, after_rows)]
    end

    def compare_external_calls(before_trace, after_trace)
      before_rows = before_trace["external_calls"]
      after_rows = after_trace["external_calls"]
      return [] if canonical_equal?(before_rows, after_rows)

      kind = if before_rows.length > after_rows.length
               "external_call_missing"
             elsif after_rows.length > before_rows.length
               "external_call_extra"
             elsif before_rows.map { |row| row.slice("target", "operation") } ==
                   after_rows.map { |row| row.slice("target", "operation") }
               "external_call_order_or_argument_mismatch"
             else
               "external_call_mismatch"
             end
      [mismatch("external_calls", kind, before_rows, after_rows)]
    end

    def compare_transactions(before_trace, after_trace)
      before_rows = before_trace["transaction_boundary"].map do |row|
        { "boundary" => row["boundary"], "state_restored" => row["state_restored"] }
      end
      after_rows = after_trace["transaction_boundary"].map do |row|
        { "boundary" => row["boundary"], "state_restored" => row["state_restored"] }
      end
      return [] if canonical_equal?(before_rows, after_rows)

      [mismatch("transaction_boundary", "transaction_boundary_mismatch", before_rows, after_rows)]
    end

    def compare_concurrency(before_trace, after_trace)
      before_conc = before_trace["concurrency"]
      after_conc = after_trace["concurrency"]
      return [] if before_conc.empty? && after_conc.empty?

      after_executions = after_conc["executions"].to_i
      before_executions = before_conc["executions"].to_i
      if after_conc["double_execution"] == true ||
         (before_executions.positive? && after_executions > before_executions)
        return [mismatch("concurrency", "concurrent_double_execution", before_conc, after_conc)]
      end
      return [] if canonical_equal?(before_conc, after_conc)

      [mismatch("concurrency", "concurrency_mismatch", before_conc, after_conc)]
    end

    def expectation_violations(before_trace, after_trace, expectations)
      return [] if expectations.nil? || expectations.empty?

      mismatches = []
      [["before", before_trace], ["after", after_trace]].each do |label, trace|
        if expectations.key?("expected_exception")
          expected = expectations["expected_exception"]
          actual = trace["exceptions"].first
          if actual.nil? ||
             actual["class"] != expected["class"] ||
             actual["message"] != expected["message"]
            mismatches << mismatch("contract", "expected_exception_mismatch",
                                   expected, actual, "side=#{label}")
          end
        end

        if expectations.key?("expected_rollback")
          if trace["db"]["rollback"] != expectations["expected_rollback"]
            mismatches << mismatch("contract", "expected_rollback_mismatch",
                                   expectations["expected_rollback"], trace["db"]["rollback"], "side=#{label}")
          end
        end

        if expectations.key?("expected_return_value")
          unless canonical_equal?(trace["return_value"], expectations["expected_return_value"])
            mismatches << mismatch("contract", "expected_return_value_mismatch",
                                   expectations["expected_return_value"], trace["return_value"], "side=#{label}")
          end
        elsif expectations.key?("allowed_return_values")
          allowed = Array(expectations["allowed_return_values"])
          unless allowed.any? { |value| canonical_equal?(trace["return_value"], value) }
            mismatches << mismatch("contract", "return_value_outside_allowed_set",
                                   allowed, trace["return_value"], "side=#{label}")
          end
        end

        if expectations.key?("expected_events")
          unless canonical_equal?(trace["events"].map { |row| row.slice("name", "payload") },
                                 expectations["expected_events"])
            mismatches << mismatch("contract", "expected_events_mismatch",
                                   expectations["expected_events"], trace["events"], "side=#{label}")
          end
        end

        if expectations.key?("allowed_results")
          allowed = Array(expectations["allowed_results"])
          outcomes = Array(trace.dig("concurrency", "outcomes"))
          statuses = outcomes.map { |row| row.is_a?(Hash) ? outcome_label(row) : row.to_s }
          if statuses.any? { |entry| !allowed.include?(entry) }
            mismatches << mismatch("contract", "concurrency_result_outside_allowed_set",
                                   allowed, statuses, "side=#{label}")
          end
        end

        if expectations["double_execution_allowed"] == false &&
           trace.dig("concurrency", "double_execution") == true
          mismatches << mismatch("contract", "double_execution_forbidden",
                                 false, true, "side=#{label}")
        end
      end
      mismatches
    end

    def outcome_label(row)
      return "ok" if row["status"] == 200
      return "conflict" if row["status"] == 409

      "other"
    end

    def coverage_status(before_trace, after_trace, contract)
      required = Array(contract["required_channels"] || REQUIRED_OBSERVATION_CHANNELS).map(&:to_s)
      unverified = []
      out_of_scope = []
      [before_trace, after_trace].each do |trace|
        observed = trace["channels_observed"]
        if observed
          (required - observed).each { |channel| unverified << channel }
          if observed.include?("external_io") && trace["external_io_present"] == false
            unverified << "external_io"
          end
        end
        trace["unobserved_channels"].each { |channel| unverified << channel }
        trace["out_of_scope_channels"].each do |channel|
          out_of_scope << channel if required.include?(channel)
        end

        io = trace["external_io"]
        next if io.nil?

        status = io.is_a?(Hash) ? io["status"].to_s : io.to_s
        out_statuses = Array(contract.dig("external_io", "out_of_scope_statuses"))
        unverified_statuses = Array(contract.dig("external_io", "unverified_statuses"))
        if out_statuses.include?(status) || status == "out_of_scope"
          out_of_scope << "external_io"
        elsif status.empty? || unverified_statuses.include?(status) ||
              status == "unverified" || status == "unknown"
          unverified << "external_io"
        end

        if io.is_a?(Hash) && io["real_remote_io"].to_s == "unverified"
          unverified << "external_io"
        end
      end
      { unverified: unverified.uniq, out_of_scope: out_of_scope.uniq }
    end

    def trace_summary(trace)
      {
        "scenario_id" => trace["scenario_id"],
        "variant" => trace["variant"],
        "initial_db_sha256" => canonical_sha256(trace.dig("db", "initial_state")),
        "final_db_sha256" => canonical_sha256(trace.dig("db", "final_state")),
        "return_value" => trace["return_value"],
        "side_effect_count" => trace.dig("side_effects").length,
        "db_write_count" => trace.dig("db", "writes").length,
        "db_rollback" => trace.dig("db", "rollback"),
        "db_partial_updates" => trace.dig("db", "partial_updates"),
        "exception_count" => trace.dig("exceptions").length,
        "exceptions" => trace.dig("exceptions"),
        "events" => trace.dig("events").map { |row| row["name"] },
        "event_count" => trace.dig("events").length,
        "external_call_count" => trace.dig("external_calls").length,
        "transactions" => trace.dig("transaction_boundary").map { |row| row["boundary"] },
        "concurrency" => trace.dig("concurrency"),
        "channels_observed" => trace.dig("channels_observed"),
        "external_io" => trace.dig("external_io")
      }
    end

    def verify_scenario_pair(scenario_id, contract: nil, before_variant: "before", after_variant: "after")
      active_contract = contract || default_contract
      before_trace = observe_scenario(scenario_id, variant: before_variant)
      after_trace = observe_scenario(scenario_id, variant: after_variant)
      comparison = compare_observations(before_trace, after_trace, active_contract, scenario_id: scenario_id)
      [before_trace, after_trace, comparison]
    end

    def honesty_cases(contract: nil)
      active_contract = contract || default_contract
      approve_before, approve_after, = verify_scenario_pair("approve_allowed", contract: active_contract)
      failure_before, failure_after, = verify_scenario_pair("approve_failure_rollback", contract: active_contract)
      create_before, create_after, = verify_scenario_pair("create_allowed_boundary", contract: active_contract)

      unobserved_after = deep_copy(approve_after)
      unobserved_after["channels_observed"] = REQUIRED_OBSERVATION_CHANNELS - ["events"]
      unobserved_after["unobserved_channels"] = ["events"]
      unobserved_result = compare_observations(approve_before, unobserved_after, active_contract, scenario_id: "approve_allowed")

      unverified_after = deep_copy(create_after)
      unverified_after["external_io"] = { "status" => "unverified", "channels" => ["ExternalGateway.quote"] }
      unverified_result = compare_observations(create_before, unverified_after, active_contract, scenario_id: "create_allowed_boundary")

      out_scope_after = deep_copy(create_after)
      out_scope_after["external_io"] = { "status" => "out_of_scope", "channels" => ["ExternalGateway.quote"] }
      out_scope_result = compare_observations(create_before, out_scope_after, active_contract, scenario_id: "create_allowed_boundary")

      both_failed_before = deep_copy(failure_before)
      both_failed_after = deep_copy(failure_after)
      both_failed_before["scenario_id"] = "undeclared_both_sides_failed"
      both_failed_after["scenario_id"] = "undeclared_both_sides_failed"
      both_failed_result = compare_observations(
        both_failed_before, both_failed_after, active_contract, scenario_id: "undeclared_both_sides_failed"
      )

      [
        {
          "id" => "unobserved_events_channel",
          "expected_status" => "unverified",
          "observed_status" => unobserved_result["status"],
          "promoted_to_semantic_preservation" => unobserved_result["promoted_to_semantic_preservation"],
          "fail_closed" => unobserved_result["status"] == "unverified" &&
                           unobserved_result["promoted_to_semantic_preservation"] == false,
          "expected_observation" => approve_before,
          "actual_observation" => unobserved_after,
          "comparison" => unobserved_result
        },
        {
          "id" => "unverified_external_io",
          "expected_status" => "unverified",
          "observed_status" => unverified_result["status"],
          "promoted_to_semantic_preservation" => unverified_result["promoted_to_semantic_preservation"],
          "fail_closed" => unverified_result["status"] == "unverified" &&
                           unverified_result["promoted_to_semantic_preservation"] == false,
          "expected_observation" => create_before,
          "actual_observation" => unverified_after,
          "comparison" => unverified_result
        },
        {
          "id" => "out_of_scope_external_io",
          "expected_status" => "out_of_scope",
          "observed_status" => out_scope_result["status"],
          "promoted_to_semantic_preservation" => out_scope_result["promoted_to_semantic_preservation"],
          "fail_closed" => out_scope_result["status"] == "out_of_scope" &&
                           out_scope_result["promoted_to_semantic_preservation"] == false,
          "expected_observation" => create_before,
          "actual_observation" => out_scope_after,
          "comparison" => out_scope_result
        },
        {
          "id" => "both_sides_failed_undeclared",
          "expected_status" => "non_equivalent",
          "observed_status" => both_failed_result["status"],
          "promoted_to_semantic_preservation" => both_failed_result["promoted_to_semantic_preservation"],
          "fail_closed" => both_failed_result["status"] == "non_equivalent" &&
                           both_failed_result["promoted_to_semantic_preservation"] == false &&
                           both_failed_result["mismatches"].any? { |row| row["kind"] == "both_sides_failed_not_equivalent" },
          "expected_observation" => both_failed_before,
          "actual_observation" => both_failed_after,
          "comparison" => both_failed_result
        }
      ]
    end

    def verify(root: DEFAULT_FIXTURE_ROOT, workspace: nil, timeout: 120, seed: 200)
      raise InvalidInput, "timeout must be a positive integer" unless timeout.is_a?(Integer) && timeout.positive?
      raise InvalidInput, "seed must be an integer" unless seed.is_a?(Integer)

      started = Time.now.utc
      clock = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      root = File.expand_path(root.to_s)
      raise InvalidInput, "root does not exist: #{File.basename(root)}" unless File.directory?(root)

      if workspace
        workspace = File.expand_path(workspace.to_s)
        raise InvalidInput, "workspace must be outside the scanned checkout" if ExtractionEquivalence.inside_directory?(workspace, root)
        FileUtils.mkdir_p(workspace)
        cleanup_workspace = false
      else
        workspace = Dir.mktmpdir("gap200-sideeffect-")
        cleanup_workspace = true
      end

      contract = default_contract
      findings = []
      input_hashes = {}
      output_hashes = {}

      # 1. Reuse W-RF03.2/W-RF03.3 to produce isolated before/after copies and
      # the refactoring manifest without touching the scanned checkout.
      before_app = File.join(workspace, "rails_before")
      after_app = File.join(workspace, "rails_after")
      refactoring = nil
      candidates_doc = nil
      safe_candidates = []
      domain_source = rendered_domain_module_source
      begin
        ExtractionEquivalence.build_rails_app_copy(root, before_app)
        candidates_doc = ExtractionCandidates.generate(root: root, timeout: timeout)
        safe_candidates = Array(candidates_doc["candidates"]).select do |candidate|
          candidate["status"] == "safe_candidate_requires_review"
        end
        if safe_candidates.any?
          domain_source = ExtractionEquivalence.render_domain_module(safe_candidates)
        end
        ExtractionEquivalence.build_rails_app_copy(
          root, after_app, candidates: safe_candidates, domain_module_source: domain_source
        )
        refactoring, refactoring_path = ExtractionEquivalence.refactoring_manifest(
          root, candidates: safe_candidates, before_app: before_app, after_app: after_app, workspace: workspace
        )
        output_hashes["refactoring.json"] = ExtractionEquivalence.sha256_file(refactoring_path)
        input_hashes["source_files"] = ExtractionEffectiveness.list_relative_files(root).to_h do |relative|
          [relative, ExtractionEffectiveness.sha256_file(File.join(root, relative))]
        end
      rescue StandardError => error
        refactoring = {
          "status" => "isolated_copy_unavailable",
          "reason" => "#{error.class}: #{error.message}",
          "source_root_modified" => false
        }
        findings << {
          "kind" => "isolated_refactoring_copy_unavailable",
          "reason" => "#{error.class}: #{error.message}"
        }
      end

      module_dir = File.join(workspace, "rendered_rules")
      FileUtils.mkdir_p(module_dir)
      rendered_path = File.join(module_dir, "gap_200_domain_rules.rb")
      File.write(rendered_path, domain_source)
      output_hashes["gap_200_domain_rules.rb"] = ExtractionEquivalence.sha256_file(rendered_path)

      # 2. Execute positive before/after scenarios on real in-process CRuby
      # with extended observation traces.
      scenario_results = []
      scenario_traces = {}
      SCENARIO_IDS.each do |scenario_id|
        before_trace, after_trace, comparison = verify_scenario_pair(scenario_id, contract: contract)
        scenario_traces[scenario_id] = { "before" => before_trace, "after" => after_trace }
        scenario_results << {
          "id" => scenario_id,
          "operation" => SCENARIO_BY_ID.fetch(scenario_id).fetch("operation"),
          "status" => comparison["status"],
          "equivalent" => comparison["equivalent"],
          "mismatch_count" => comparison["mismatches"].length,
          "mismatches" => comparison["mismatches"],
          "expected_observation" => before_trace,
          "actual_observation" => after_trace,
          "before" => trace_summary(before_trace),
          "after" => trace_summary(after_trace),
          "comparison" => comparison
        }
      end

      scenarios_path = File.join(workspace, "observation_scenarios.json")
      File.write(scenarios_path, JSON.pretty_generate(scenario_traces) + "\n")
      output_hashes["observation_scenarios.json"] = ExtractionEquivalence.sha256_file(scenarios_path)

      # 3. Negative mutations: equal return values are not enough.
      mutation_results = []
      counterexamples = []
      MUTATIONS.each do |mutation_id, spec|
        scenario_id = spec.fetch("scenario")
        before_trace = scenario_traces.fetch(scenario_id).fetch("before")
        mutated_trace = observe_scenario(scenario_id, variant: "after", mutation: mutation_id)
        comparison = compare_observations(before_trace, mutated_trace, contract, scenario_id: scenario_id)
        channel_matches = comparison["mismatches"].any? do |row|
          row["channel"].to_s == spec.fetch("expected_channel") ||
            row["kind"].to_s.include?(spec.fetch("expected_token"))
        end
        rejected = comparison["status"] == "non_equivalent" && channel_matches
        mutation_results << {
          "id" => mutation_id,
          "scenario_id" => scenario_id,
          "description" => spec.fetch("description"),
          "expected_channel" => spec.fetch("expected_channel"),
          "expected_token" => spec.fetch("expected_token"),
          "return_value_equal" => canonical_equal?(before_trace["return_value"], mutated_trace["return_value"]),
          "observed_status" => comparison["status"],
          "equivalent_claimed" => false,
          "rejected_as_non_equivalent" => rejected,
          "mismatch_kinds" => comparison["mismatches"].map { |row| row["kind"] }.uniq,
          "mismatches" => comparison["mismatches"],
          "before_trace_sha256" => comparison.fetch("before_trace_sha256"),
          "mutated_trace_sha256" => comparison.fetch("after_trace_sha256"),
          "expected_observation" => before_trace,
          "actual_observation" => mutated_trace,
          "before" => trace_summary(before_trace),
          "mutated" => trace_summary(mutated_trace)
        }
        counterexamples << {
          "kind" => "gap_200_negative_mutation",
          "id" => mutation_id,
          "scenario_id" => scenario_id,
          "classification" => comparison["status"],
          "equivalent_claimed" => false,
          "detected" => rejected,
          "mismatch_kinds" => comparison["mismatches"].map { |row| row["kind"] }.uniq
        }
      end

      # 4. Honesty/fail-closed cases for unobserved channels, unverified or
      # out-of-scope external I/O, and undeclared both-sides failure.
      honesty = honesty_cases(contract: contract)
      honesty.each do |entry|
        counterexamples << {
          "kind" => "gap_200_fail_closed_case",
          "id" => entry.fetch("id"),
          "classification" => entry.fetch("observed_status"),
          "equivalent_claimed" => false,
          "fail_closed" => entry.fetch("fail_closed"),
          "promoted_to_semantic_preservation" => entry.fetch("promoted_to_semantic_preservation")
        }
      end

      # 5. Aggregate status: only promote when positive scenarios agree, all
      # negative mutations are rejected, and honesty cases stay unpromoted.
      scenario_failures = scenario_results.reject { |row| row["status"] == "equivalent" }
      mutation_failures = mutation_results.reject { |row| row["rejected_as_non_equivalent"] }
      honesty_failures = honesty.reject { |row| row["fail_closed"] }

      status = if scenario_failures.any? || mutation_failures.any? || honesty_failures.any?
                 "non_equivalent"
               else
                 "semantic_preservation_verified"
               end
      promoted = status == "semantic_preservation_verified"
      reason = if promoted
                 "all #{scenario_results.length} before/after extended observation scenarios match across side effects, DB writes/rollback, exceptions, event order/payload, external calls, transaction boundaries, and concurrency; all #{mutation_results.length} negative mutations are rejected as non_equivalent; unobserved channels and unverified/out-of-scope external I/O remain unpromoted"
               else
                 parts = []
                 parts << "scenario_failures=#{scenario_failures.map { |row| row['id'] }.join(',')}" if scenario_failures.any?
                 parts << "mutation_failures=#{mutation_failures.map { |row| row['id'] }.join(',')}" if mutation_failures.any?
                 parts << "honesty_failures=#{honesty_failures.map { |row| row['id'] }.join(',')}" if honesty_failures.any?
                 "extended observation verification failed: #{parts.join('; ')}"
               end

      comparison_report = {
        "schema_version" => 1,
        "kind" => "rails_formal_gap_200_observation_report",
        "status" => status,
        "reason" => reason,
        "promoted_to_semantic_preservation" => promoted,
        "scenarios" => scenario_results,
        "negative_mutations" => mutation_results,
        "honesty_cases" => honesty,
        "extended_observation_contract" => contract
      }
      report_path = File.join(workspace, "comparison_report.json")
      File.write(report_path, JSON.pretty_generate(comparison_report) + "\n")
      output_hashes["comparison_report.json"] = ExtractionEquivalence.sha256_file(report_path)

      repo_files = [
        "lib/rails_formal/gap_200_sideeffect_equiv.rb",
        "tools/gap_200_sideeffect_equiv.rb",
        "test/gap_200_sideeffect_equiv_test.rb"
      ]
      repo_files.each do |relative|
        path = File.join(ENGINE_ROOT, relative)
        input_hashes[relative] = ExtractionEquivalence.sha256_text(path) if File.file?(path)
      end

      document = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "issue_id" => ISSUE_ID,
        "parent_issue_id" => 50,
        "criterion_id" => "GAP.200.1/GAP.200.2",
        "task_id" => "GAP.200",
        "feature_id" => "GAP.200",
        "work_ids" => WORK_IDS,
        "criteria" => {
          "GAP.200.1" => {
            "work_id" => "GAP.200.1",
            "implemented" => ["extended_observation_contract"],
            "status" => "implemented",
            "contract" => contract,
            "tolerances" => contract["tolerances"],
            "unobserved" => contract["unobserved"]
          },
          "GAP.200.2" => {
            "work_id" => "GAP.200.2",
            "implemented" => ["before_after_sideeffect_comparison", "negative_mutations", "honesty_cases"],
            "status" => promoted ? "implemented_and_verified_in_process" : "implemented_not_verified",
            "scenarios_verified" => scenario_results.length,
            "negative_mutations_rejected" => mutation_results.count { |row| row["rejected_as_non_equivalent"] },
            "fail_closed_cases" => honesty.length
          }
        },
        "language" => "ruby",
        "profile" => "rails_formal_gap_200_sideeffect_observation_equivalence_v1",
        "mode" => "isolated_before_after_extended_observation",
        "status" => status,
        "reason" => reason,
        "semantic_preservation_promoted" => promoted,
        "commit" => {
          "repository_commit" => ExtractionEquivalence.git_head(ENGINE_ROOT),
          "repository_dirty" => ExtractionEquivalence.git_dirty(ENGINE_ROOT),
          "source_root_git_commit" => ExtractionEquivalence.git_head(root),
          "source_root_relative" => ExtractionEquivalence.relative_or_basename(root, ENGINE_ROOT)
        },
        "tool" => {
          "name" => KIND,
          "version" => VERSION,
          "ruby_version" => RUBY_VERSION,
          "llm_used" => false,
          "input_root_basename" => File.basename(root),
          "seed" => seed,
          "duration_seconds" => (Process.clock_gettime(Process::CLOCK_MONOTONIC) - clock).round(4)
        },
        "tool_versions" => {
          "ruby" => RUBY_VERSION,
          "prism" => defined?(Prism::VERSION) ? Prism::VERSION : nil,
          "extraction_equivalence" => ExtractionEquivalence::VERSION,
          "extraction_effectiveness" => ExtractionEffectiveness::VERSION
        },
        "commands" => [],
        "input_artifact_hashes" => input_hashes.sort.to_h,
        "output_artifact_hashes" => output_hashes.sort.to_h,
        "proof_name_and_type" => [],
        "axioms" => {
          "allowed" => [],
          "by_theorem" => {},
          "disallowed" => [],
          "audit_status" => "not_run"
        },
        "assumptions" => [
          "The extended observation contract fixes input domains, aliases, preconditions, return values, exceptions, DB diff rules, event order/payload, external calls, transaction boundaries, and concurrency allowed results before comparison.",
          "Before and after variants are real CRuby executions over an isolated copy of the neutral Rails fixture; the after variant calls the centralized domain rules rendered by ExtractionEquivalence.",
          "ExternalGateway, Time.now, and SecureRandom are deterministic neutral stubs during isolated replay; real remote network I/O is out_of_scope.",
          "Concurrency observations cover only the declared two-attempt optimistic-lock/idempotency scenarios; arbitrary race schedules and isolation levels are out_of_scope.",
          "No SQL-count or performance tolerance is approved; both remain explicit unobserved/out-of-scope items.",
          "The numeric order in event and DB write traces is significant; payload/attribute maps are canonicalized before comparison."
        ],
        "TCB" => [
          "CRuby interpreter executing NeutralExecutor and the rendered ExtractionDomainRules module",
          "Existing RailsFormal::ExtractionCandidates static candidate generator and ExtractionEquivalence isolated copy/rendering helpers",
          "Existing RailsFormal::ExtractionEffectiveness canonical JSON and file hashing helpers",
          "Ruby JSON/digest libraries and the neutral in-repository fixture; no external LLM or network service"
        ],
        "test_counts" => {
          "scenarios" => scenario_results.length,
          "scenario_mismatches" => scenario_failures.length,
          "negative_mutations" => mutation_results.length,
          "negative_mutations_rejected" => mutation_results.count { |row| row["rejected_as_non_equivalent"] },
          "honesty_cases" => honesty.length,
          "honesty_cases_fail_closed" => honesty.count { |row| row["fail_closed"] },
          "db_observations" => scenario_results.count { |row| row.dig("after", "db_write_count").to_i.positive? },
          "rollback_observations" => scenario_results.count { |row| row.dig("after", "db_rollback") == true },
          "event_observations" => scenario_results.count { |row| row.dig("after", "event_count").to_i.positive? },
          "concurrency_observations" => scenario_results.count { |row| row.fetch("operation") == "concurrent_approve" },
          "counterexamples" => counterexamples.length
        },
        "native_observations" => {
          "ruby_version" => RUBY_VERSION,
          "ruby_platform" => RUBY_PLATFORM,
          "source_tree_sha256" => ExtractionEquivalence.tree_sha256(root),
          "source_modified" => false,
          "refactoring" => refactoring,
          "candidate_count" => safe_candidates.length,
          "safe_candidate_names" => safe_candidates.map { |candidate| candidate.dig("proposed_function", "name") }.compact,
          "scenario_statuses" => scenario_results.to_h { |row| [row["id"], row["status"]] },
          "negative_mutations" => mutation_results.to_h do |row|
            [row["id"], {
              "observed_status" => row["observed_status"],
              "rejected_as_non_equivalent" => row["rejected_as_non_equivalent"],
              "return_value_equal" => row["return_value_equal"],
              "mismatch_kinds" => row["mismatch_kinds"]
            }]
          end,
          "honesty_cases" => honesty.to_h do |row|
            [row["id"], {
              "expected_status" => row["expected_status"],
              "observed_status" => row["observed_status"],
              "promoted_to_semantic_preservation" => row["promoted_to_semantic_preservation"],
              "fail_closed" => row["fail_closed"]
            }]
          end,
          "contract_sha256" => canonical_sha256(contract)
        },
        "counterexamples" => counterexamples,
        "findings" => findings,
        "extended_observation_contract" => contract,
        "scenarios" => scenario_results,
        "negative_mutations" => mutation_results,
        "honesty_cases" => honesty,
        "unproved_boundaries" => [
          "Extended observations cover only the declared finite neutral scenarios and typed input domains; arbitrary Rails applications and out-of-domain inputs are not claimed equivalent.",
          "Real remote external I/O is out_of_scope; only the deterministic neutral ExternalGateway stub call is observed.",
          "Concurrency equivalence is limited to the declared optimistic-lock/idempotency scenarios; arbitrary multi-process race scheduling and alternate database isolation levels are out_of_scope.",
          "SQL count and performance are not observed and no tolerance is approved.",
          "No new Lean theorem is asserted by GAP.200; existing W-RF03.3 proof bindings remain separate, and no human-approved normative specification or independent review is claimed."
        ],
        "limitations" => [
          "This artifact verifies extended observation traces under the explicit contract, not whole-program semantic equivalence.",
          "Unobserved channels and unverified/out-of-scope external I/O fail closed as unverified/out_of_scope and are never promoted.",
          "Equal return values alone never constitute equivalence; negative mutations are rejected as non_equivalent.",
          "The scanned checkout is never modified; isolated copies live only in a temporary workspace."
        ],
        "governance" => {
          "refactoring_applied_to_source" => false,
          "auto_apply_forbidden" => true,
          "approved_for_refactor" => false,
          "source_modified" => false,
          "llm_used" => false,
          "issue_closed" => false,
          "semantic_preservation_promoted" => promoted,
          "unobserved_channels_promoted" => false,
          "external_io_unverified_promoted" => false,
          "requires_human_review_and_pr" => true,
          "normative_specification" => {
            "status" => "not_established",
            "llm_used" => false,
            "llm_summary_is_normative" => false,
            "descriptive_only" => true,
            "reason" => "Observation contracts and trace comparisons are not a human-approved normative specification."
          }
        },
        "connections" => {
          "issue_50" => { "status" => "connected", "note" => "Rails practical priority; only independently reviewed real changes count toward aggregate" },
          "issue_84" => { "status" => "not_evaluated", "close_eligibility" => "not_claimed_by_this_task" },
          "issue_95" => { "protocol" => "Issue #95 common work protocol", "required_fields_present" => true },
          "issue_198" => { "status" => "reused", "note" => "read-only inventory/spec map remain upstream" },
          "issue_199" => { "status" => "reused", "note" => "counterexamples/regressions remain upstream" }
        },
        "started_at" => started.utc.iso8601,
        "finished_at" => Time.now.utc.iso8601
      }
      document = deep_copy(document)
      validate_evidence!(document, require_command_evidence: false) if promoted
      if cleanup_workspace
        FileUtils.rm_rf(workspace)
      end
      document
    end

    def validate_evidence!(document, require_command_evidence: true)
      raise ArgumentError, "evidence must be an object" unless document.is_a?(Hash)
      raise ArgumentError, "unsupported schema_version" unless document["schema_version"] == 1
      raise ArgumentError, "invalid kind" unless document["kind"] == KIND
      raise ArgumentError, "issue_id must be 200" unless document["issue_id"] == ISSUE_ID
      raise ArgumentError, "work_ids must include GAP.200.1 and GAP.200.2" unless (WORK_IDS - Array(document["work_ids"])).empty?
      WORK_IDS.each do |work_id|
        criterion = document.dig("criteria", work_id)
        raise ArgumentError, "evidence missing criterion #{work_id}" unless
          criterion.is_a?(Hash) && criterion["work_id"] == work_id && Array(criterion["implemented"]).any?
      end
      status = document.fetch("status")
      raise ArgumentError, "unknown status #{status.inspect}" unless EVIDENCE_STATUSES.include?(status)

      required = %w[
        kind status reason commit tool_versions commands input_artifact_hashes
        output_artifact_hashes proof_name_and_type axioms assumptions TCB
        test_counts native_observations counterexamples governance
        extended_observation_contract unproved_boundaries limitations
      ]
      missing = required.reject { |key| document.key?(key) }
      raise ArgumentError, "evidence missing #{missing.join(', ')}" unless missing.empty?

      contract = document.fetch("extended_observation_contract")
      channels = Array(contract["required_channels"])
      missing_channels = REQUIRED_OBSERVATION_CHANNELS - channels
      raise ArgumentError, "observation contract missing channels #{missing_channels.join(', ')}" unless missing_channels.empty?
      raise ArgumentError, "tolerances must state unapproved SQL count and performance" unless
        contract.dig("tolerances", "sql_count", "approved") == false &&
        contract.dig("tolerances", "performance", "approved") == false &&
        !contract.dig("tolerances", "sql_count", "basis").to_s.empty? &&
        !contract.dig("tolerances", "performance", "basis").to_s.empty?
      raise ArgumentError, "observation contract must fix allowed concurrency results" unless
        Array(contract.dig("concurrency", "allowed_results")).any? &&
        contract.dig("concurrency", "double_execution_allowed") == false

      governance = document.fetch("governance")
      raise ArgumentError, "source modification must be false" unless governance["source_modified"] == false
      raise ArgumentError, "auto_apply must be forbidden" unless governance["auto_apply_forbidden"] == true
      raise ArgumentError, "LLM use must be false" unless governance["llm_used"] == false
      raise ArgumentError, "issue close must be false" unless governance["issue_closed"] == false

      Array(document["commands"]).each do |command|
        raise ArgumentError, "command must be an object" unless command.is_a?(Hash)
        cmd_status = command["status"]
        if cmd_status == "not_run"
          raise ArgumentError, "not_run command #{command['id']} must have nil exit_code" unless command["exit_code"].nil?
        elsif %w[passed executed].include?(cmd_status)
          raise ArgumentError, "executed command #{command['id']} must have exit_code 0" unless command["exit_code"] == 0
        elsif cmd_status == "failed"
          raise ArgumentError, "failed command #{command['id']} must not be recorded as success" if command["exit_code"] == 0
        else
          raise ArgumentError, "unknown command status #{cmd_status.inspect}"
        end
      end
      if require_command_evidence
        commands = Array(document["commands"])
        raise ArgumentError, "evidence needs one command record with status matching exit code" unless
          commands.length == 1 && commands.first["id"] == "gap200_verify" &&
          commands.first["status"] == (commands.first["exit_code"] == 0 ? "executed" : "failed")

        command = commands.first
        checks = Array(command["checks"])
        expected_check_ids =
          Array(document["scenarios"]).map { |row| "scenario:#{row.fetch('id')}" } +
          Array(document["negative_mutations"]).map { |row| "mutation:#{row.fetch('id')}" } +
          Array(document["honesty_cases"]).map { |row| "honesty:#{row.fetch('id')}" }
        observed_check_ids = checks.map { |row| row.fetch("id") }
        raise ArgumentError, "command check IDs are missing, duplicated, or unexpected" unless
          observed_check_ids.uniq.size == observed_check_ids.size && observed_check_ids.sort == expected_check_ids.sort &&
          command["covered_check_ids"] == observed_check_ids
        raise ArgumentError, "command digest does not match its invocation template" unless
          command["command_sha256"] == Digest::SHA256.hexdigest(JSON.generate(command.fetch("argv_template")))
        checks.each do |check|
          raise ArgumentError, "check #{check['id']} exit code disagrees with command" unless
            check["exit_code"] == command["exit_code"]
          raise ArgumentError, "check #{check['id']} has no observation digests" unless
            %w[expected_observation_sha256 actual_observation_sha256].all? do |key|
              check[key].is_a?(String) && check[key].match?(/\A[0-9a-f]{64}\z/)
            end
          raise ArgumentError, "check #{check['id']} has no initial DB digest" unless
            check["initial_db_sha256"].is_a?(String) && check["initial_db_sha256"].match?(/\A[0-9a-f]{64}\z/)
          raise ArgumentError, "check #{check['id']} has no embedded observation payload reference" unless
            check["observation_payloads"] == case check["kind"]
                                               when "scenario" then "embedded_in_scenario:#{check.fetch('id').delete_prefix('scenario:')}"
                                               when "negative_mutation" then "embedded_in_mutation:#{check.fetch('id').delete_prefix('mutation:')}"
                                               when "fail_closed_scope_check" then "embedded_in_honesty:#{check.fetch('id').delete_prefix('honesty:')}"
                                               else nil
                                               end
        end
        scenario_checks = checks.to_h { |row| [row.fetch("id"), row] }
        Array(document["scenarios"]).each do |scenario|
          check = scenario_checks.fetch("scenario:#{scenario.fetch('id')}")
          raise ArgumentError, "scenario #{scenario['id']} command status disagrees" unless
            check["observed_status"] == scenario["status"] &&
            (status != "semantic_preservation_verified" || check["observed_status"] == check["expected_status"])
          raise ArgumentError, "scenario #{scenario['id']} initial DB digest disagrees" unless
            check["initial_db_sha256"] == scenario.dig("before", "initial_db_sha256")
          raise ArgumentError, "scenario #{scenario['id']} observation digests disagree" unless
            check["expected_observation_sha256"] == scenario.dig("comparison", "before_trace_sha256") &&
            check["actual_observation_sha256"] == scenario.dig("comparison", "after_trace_sha256") &&
            check["expected_observation_sha256"] == canonical_sha256(normalize_trace(scenario.fetch("expected_observation"))) &&
            check["actual_observation_sha256"] == canonical_sha256(normalize_trace(scenario.fetch("actual_observation"))) &&
            check["initial_db_sha256"] == canonical_sha256(scenario.dig("expected_observation", "db", "initial_state")) &&
            check["initial_db_sha256"] == canonical_sha256(default_initial_state)
        end
        Array(document["negative_mutations"]).each do |mutation|
          check = scenario_checks.fetch("mutation:#{mutation.fetch('id')}")
          raise ArgumentError, "mutation #{mutation['id']} command status disagrees" unless
            check["observed_status"] == mutation["observed_status"] &&
            (status != "semantic_preservation_verified" || check["observed_status"] == check["expected_status"])
          raise ArgumentError, "mutation #{mutation['id']} initial DB digest disagrees" unless
            check["initial_db_sha256"] == mutation.dig("before", "initial_db_sha256")
          raise ArgumentError, "mutation #{mutation['id']} observation digests disagree" unless
            check["expected_observation_sha256"] == mutation["before_trace_sha256"] &&
            check["actual_observation_sha256"] == mutation["mutated_trace_sha256"] &&
            check["expected_observation_sha256"] == canonical_sha256(normalize_trace(mutation.fetch("expected_observation"))) &&
            check["actual_observation_sha256"] == canonical_sha256(normalize_trace(mutation.fetch("actual_observation"))) &&
            check["initial_db_sha256"] == canonical_sha256(mutation.dig("expected_observation", "db", "initial_state")) &&
            check["initial_db_sha256"] == canonical_sha256(default_initial_state)
        end
        Array(document["honesty_cases"]).each do |entry|
          check = scenario_checks.fetch("honesty:#{entry.fetch('id')}")
          raise ArgumentError, "scope check #{entry['id']} command status disagrees" unless
            check["observed_status"] == entry["observed_status"] && check["expected_status"] == entry["expected_status"]
          raise ArgumentError, "scope check #{entry['id']} observation digests disagree" unless
            check["expected_observation_sha256"] == entry.dig("comparison", "before_trace_sha256") &&
            check["actual_observation_sha256"] == entry.dig("comparison", "after_trace_sha256") &&
            check["expected_observation_sha256"] == canonical_sha256(normalize_trace(entry.fetch("expected_observation"))) &&
            check["actual_observation_sha256"] == canonical_sha256(normalize_trace(entry.fetch("actual_observation"))) &&
            check["initial_db_sha256"] == canonical_sha256(entry.dig("expected_observation", "db", "initial_state")) &&
            check["initial_db_sha256"] == canonical_sha256(default_initial_state)
        end
      end

      Array(document["counterexamples"]).each do |entry|
        raise ArgumentError, "counterexample must not claim equivalence" unless entry.is_a?(Hash) && entry["equivalent_claimed"] == false
      end

      if status == "semantic_preservation_verified"
        raise ArgumentError, "verified evidence must set semantic_preservation_promoted" unless document["semantic_preservation_promoted"] == true
        raise ArgumentError, "verified evidence must promote governance" unless governance["semantic_preservation_promoted"] == true
        scenarios = Array(document["scenarios"])
        raise ArgumentError, "verified evidence needs scenarios" if scenarios.empty?
        raise ArgumentError, "verified evidence has non-equivalent scenario" unless scenarios.all? { |row| row["status"] == "equivalent" }
        mutations = Array(document["negative_mutations"])
        raise ArgumentError, "verified evidence needs negative mutations" if mutations.empty?
        raise ArgumentError, "verified evidence has undetected negative mutation" unless mutations.all? { |row| row["rejected_as_non_equivalent"] == true && row["equivalent_claimed"] == false }
        honesty = Array(document["honesty_cases"])
        raise ArgumentError, "verified evidence needs fail-closed honesty cases" if honesty.empty?
        raise ArgumentError, "verified evidence promoted an unverified case" unless honesty.all? { |row| row["fail_closed"] == true && row["promoted_to_semantic_preservation"] == false }
      else
        raise ArgumentError, "non-verified evidence must not be promoted" if document["semantic_preservation_promoted"] == true
        raise ArgumentError, "non-verified governance must not be promoted" if governance["semantic_preservation_promoted"] == true
      end
      document
    end

    def validate_comparison!(document)
      raise ArgumentError, "comparison must be an object" unless document.is_a?(Hash)
      raise ArgumentError, "unsupported comparison schema_version" unless document["schema_version"] == 1
      raise ArgumentError, "invalid comparison kind" unless document["kind"] == "rails_formal_gap_200_trace_comparison"
      raise ArgumentError, "invalid comparison status" unless COMPARISON_STATUSES.include?(document["status"])
      expected_equivalent = document["status"] == "equivalent"
      raise ArgumentError, "equivalent flag disagrees with status" unless document["equivalent"] == expected_equivalent
      raise ArgumentError, "promoted flag disagrees with status" unless document["promoted_to_semantic_preservation"] == expected_equivalent
      if expected_equivalent
        raise ArgumentError, "equivalent comparison must have no mismatches" unless Array(document["mismatches"]).empty?
        raise ArgumentError, "equivalent comparison must have no unobserved channels" unless
          Array(document["unobserved_channels"]).empty? && Array(document["out_of_scope_channels"]).empty?
      end
      document
    end
  end
end
