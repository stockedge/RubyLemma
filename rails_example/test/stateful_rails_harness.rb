# frozen_string_literal: true

require "digest"
require "json"

# Real Rails/ActiveRecord adapter and an independently written model for issue
# #35.  Both implement the same `reset` / `apply` contract consumed by
# RailsFormal::StatefulHarness, so generated Quint ITF action sequences and
# stateful-PBT sequences are executed through the actual Rails controller and
# ActiveRecord models.

module RailsFormal
  module RailsExampleStateful
    TOTAL_DAYS = 4

    # Both paths execute the same Ruby reference model. Bind its source and
    # initial balance separately from the upstream ITF trace and action schema.
    def self.source_hashes(total)
      root = File.expand_path("..", __dir__)
      files = ["test/stateful_rails_harness.rb", "Gemfile.lock", *Dir.glob("app/**/*.rb", base: root).sort]
      hashes = files.to_h do |path|
        [path, Digest::SHA256.hexdigest(File.binread(File.join(root, path)).gsub("\r\n", "\n"))]
      end
      {
        "implementation_sha256" => Digest::SHA256.hexdigest(JSON.generate([total, hashes])),
        "controller_sha256" => hashes.fetch("app/controllers/rails_leave_requests_controller.rb"),
        "model_sha256" => Digest::SHA256.hexdigest(JSON.generate(["LeaveStateModel", total, hashes.fetch(files.first)]))
      }
    end

    class RailsAdapter
      attr_reader :request_labels, :reset_count

      def initialize(total: TOTAL_DAYS)
        @total = total
        @reset_count = 0
        @requests = {}
        @labels = {}
        @created = []
        @keys = {}
      end

      def reset
        ActiveRecord::Base.connection_handler.clear_all_connections!
        RailsFormal::RailsExampleStateful.define_schema!(@total)
        @requests = {}
        @labels = {}
        @created = []
        @approved = []
        @keys = {}
        @last_status = nil
        @reset_count += 1
        {
          "adapter" => "rails_active_record",
          "reset_count" => @reset_count,
          "database_rows_after_reset" => LeaveRequestRecord.count,
          "employee_rows_after_reset" => EmployeeRecord.count
        }
      end

      def apply(action)
        case action.fetch("type")
        when "fixture_request"
          create_via_rails(action, label: Integer(action.fetch("request_id")),
                           actor_id: 1, key: "fixture-#{action.fetch('request_id')}",
                           employee_id: 1, days: Integer(action.fetch("days", 1)))
        when "create_request"
          create_via_rails(action, label: Integer(action.fetch("request_id")),
                           actor_id: Integer(action.fetch("actor_id")), key: action.fetch("idempotency_key"),
                           employee_id: Integer(action.fetch("employee_id")), days: Integer(action.fetch("days")))
        when "approve"
          approve_via_rails(action)
        else
          raise ArgumentError, "unsupported Rails stateful action: #{action.fetch('type')}"
        end
      end

      def isolation_evidence
        {
          "reset_count" => @reset_count,
          "employee_rows" => EmployeeRecord.count,
          "request_rows" => LeaveRequestRecord.count,
          "audit_rows" => LeaveAuditRecord.count,
          "labels" => @labels.transform_values { |row| row.id }
        }
      end

      def state
        project_state
      end

      private

      def create_via_rails(action, label:, actor_id:, key:, employee_id:, days:)
        actor = EmployeeRecord.find(actor_id)
        status, body, effects = rack_call("POST", "/leave/requests",
                                          { employee_id: employee_id, requested_days: days, idempotency_key: key }, actor)
        row = LeaveRequestRecord.find_by(id: body["request_id"]) if body["request_id"]
        if row
          @labels[label] = row
          @requests[label] = row
          @created << label unless @created.include?(label)
          @keys[key] = label
        end
        @last_status = status
        verify_expectations(action, status)
        envelope(status, effects, body)
      end

      def approve_via_rails(action)
        label = Integer(action.fetch("request_id"))
        actor_id = Integer(action.fetch("actor_id"))
        row = @labels[label]
        raise "unknown request label #{label}" unless row

        actor = EmployeeRecord.find(actor_id)
        status, body, effects = rack_call("POST", "/leave/requests/#{row.id}/approve", {}, actor)
        row.reload
        @approved << label if row.approved_by_id && !@approved.include?(label)
        @last_status = status
        verify_expectations(action, status)
        envelope(status, effects, body)
      end

      def verify_expectations(action, status)
        if action.key?("expected_status") && status != Integer(action.fetch("expected_status"))
          raise "expected status #{action.fetch('expected_status')}, got #{status}"
        end
        return unless action.key?("expected_used")

        used = EmployeeRecord.find(1).leave_used
        raise "expected used #{action.fetch('expected_used')}, got #{used}" if used != Integer(action.fetch("expected_used"))
      end

      def envelope(status, effects, body)
        {
          "status" => status >= 400 ? "rejected" : "ok",
          "state" => project_state,
          "result" => { "http_status" => status, "effects" => effects, "body" => body }
        }
      end

      def project_state
        {
          "used" => EmployeeRecord.find(1).leave_used,
          "total" => @total,
          "created" => @created.sort,
          "approved" => @approved.sort,
          "last_status" => @last_status,
          "audit_events" => LeaveAuditRecord.order(:id).pluck(:event)
        }
      end

      def rack_call(method, path, params, actor)
        require "rack/mock"
        response, effects = LeaveEffects.subscribe do
          env = Rack::MockRequest.env_for(path, method: method, params: params)
          env["example.current_user"] = actor
          status, _headers, body = Rails.application.call(env)
          text = body.each.to_a.join
          body.close if body.respond_to?(:close)
          [status, text.empty? ? {} : JSON.parse(text)]
        end
        [response[0], response[1], effects.map(&:kind)]
      end
    end

    # Independent model: a direct transcription of the leave specification,
    # not the Rails implementation.
    class LeaveStateModel
      def initialize(total: TOTAL_DAYS)
        @total = total
      end

      def reset
        @used = 0
        @created = []
        @approved = []
        @keys = {}
        @audit_events = []
        @last_status = nil
        { "status" => "ok", "model" => "leave_state_model" }
      end

      def apply(action)
        status = case action.fetch("type")
                 when "fixture_request"
                   create(label: Integer(action.fetch("request_id")), key: "fixture-#{action.fetch('request_id')}",
                          days: Integer(action.fetch("days", 1)), fixture: true)
                 when "create_request"
                   create(label: Integer(action.fetch("request_id")), key: action.fetch("idempotency_key"),
                          days: Integer(action.fetch("days")), fixture: false)
                 when "approve"
                   approve(label: Integer(action.fetch("request_id")),
                           actor_id: Integer(action.fetch("actor_id")),
                           days: Integer(action.fetch("days")))
                 else
                   raise ArgumentError, "unsupported model action: #{action.fetch('type')}"
                 end
        @last_status = status
        {
          "status" => status >= 400 ? "rejected" : "ok",
          "state" => project_state,
          "result" => { "http_status" => status }
        }
      end

      def state
        project_state
      end

      private

      def create(label:, key:, days:, fixture:)
        if !fixture && @keys.key?(key)
          @created << label unless @created.include?(label)
          return 200
        end
        if fixture || @used + days <= @total
          @keys[key] = label
          @created << label unless @created.include?(label)
          @audit_events << "leave_requested"
          201
        else
          422
        end
      end

      def approve(label:, actor_id:, days:)
        return 422 unless @created.include?(label)
        return 403 unless actor_id == 10
        return 200 if @approved.include?(label)

        if @used + days <= @total
          @used += days
          @approved << label
          @audit_events << "leave_approved"
          200
        else
          @audit_events << "leave_approval_rejected"
          422
        end
      end

      def project_state
        {
          "used" => @used,
          "total" => @total,
          "created" => @created.sort,
          "approved" => @approved.sort,
          "last_status" => @last_status,
          "audit_events" => @audit_events.dup
        }
      end
    end

    module_function

    def define_schema!(total)
      ActiveRecord::Schema.verbose = false
      ActiveRecord::Schema.define do
        drop_table :leave_audit_logs, if_exists: true
        drop_table :leave_requests, if_exists: true
        drop_table :employees, if_exists: true
        create_table :employees, force: true do |t|
          t.string :name, null: false
          t.string :role_kind, null: false
          t.string :department, null: false
          t.integer :tenure_months, null: false
          t.integer :annual_leave_total, null: false
          t.integer :leave_used, null: false, default: 0
        end
        create_table :leave_requests, force: true do |t|
          t.references :employee, null: false
          t.integer :requested_days, null: false
          t.string :request_key
          t.integer :approved_by_id
          t.integer :remaining_after
          t.integer :leave_used_after
        end
        add_index :leave_requests, %i[employee_id request_key], unique: true,
                  where: "request_key IS NOT NULL", name: "idx_stateful_idempotency"
        create_table :leave_audit_logs, force: true do |t|
          t.string :event, null: false
          t.integer :actor_id, null: false
          t.integer :employee_id, null: false
          t.integer :request_id
        end
      end
      EmployeeRecord.create!(id: 1, name: "Member", role_kind: "member", department: "eng",
                             tenure_months: 12, annual_leave_total: total, leave_used: 0)
      EmployeeRecord.create!(id: 10, name: "Manager", role_kind: "manager", department: "eng",
                             tenure_months: 60, annual_leave_total: 20, leave_used: 0)
      EmployeeRecord.create!(id: 11, name: "Peer", role_kind: "member", department: "eng",
                             tenure_months: 24, annual_leave_total: 20, leave_used: 0)
    end

    # Stateful-PBT operation contract over the same Rails adapter.
    def operations
      {
        "create_request" => {
          "arguments" => {
            "request_id" => { "type" => "integer", "min" => 1, "max" => 3 },
            "days" => { "type" => "integer", "min" => 1, "max" => 1 },
            "key" => { "type" => "enum", "values" => %w[key-a key-b] }
          },
          "allowed_results" => %w[ok rejected],
          "result_fields" => %w[http_status],
          "enabled" => lambda { |state, action|
            !state.fetch("created", []).include?(action.fetch("request_id")) &&
              !state.fetch("keys", {}).key?(action.fetch("key")) &&
              state.fetch("created", []).length < 3
          },
          "transition" => lambda { |state, action|
            label = action.fetch("request_id")
            key = action.fetch("key")
            state["created"] = (state["created"] + [label]).uniq
            (state["keys"] ||= {})[key] = label
            state
          },
          "integer_expectations" => %w[expected_status expected_used],
          "from_action" => lambda { |action|
            { "type" => "create_request", "request_id" => action.fetch("request_id"),
              "days" => action.fetch("days"), "key" => action.fetch("idempotency_key") }
          },
          "to_action" => lambda { |action|
            { "type" => "create_request", "actor_id" => 1, "employee_id" => 1,
              "request_id" => action.fetch("request_id"), "days" => action.fetch("days"),
              "idempotency_key" => action.fetch("key") }
          }
        },
        "approve" => {
          "arguments" => {
            "request_id" => { "type" => "integer", "min" => 1, "max" => 3 },
            "days" => { "type" => "integer", "min" => 1, "max" => 1 },
            "actor_id" => { "type" => "enum", "values" => [10, 11] }
          },
          "allowed_results" => %w[ok rejected],
          "result_fields" => %w[http_status],
          "enabled" => lambda { |state, action|
            state.fetch("created", []).include?(action.fetch("request_id"))
          },
          "transition" => lambda { |state, action|
            label = action.fetch("request_id")
            return state unless state.fetch("created").include?(label)

            state["approved"] = (state["approved"] + [label]).uniq
            state
          },
          "integer_expectations" => %w[expected_status expected_used],
          "from_action" => ->(action) { action },
          "to_action" => lambda { |action|
            { "type" => "approve", "actor_id" => action.fetch("actor_id"),
              "request_id" => action.fetch("request_id"), "days" => action.fetch("days") }
          }
        }
      }
    end
  end
end
