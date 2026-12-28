# frozen_string_literal: true
require "digest"
require "fileutils"
require "json"
require_relative "gen_audit"

module RailsFormal
  # W191: fixed Rails 8 application 7-layer Assume-Guarantee full-stack
  # verification with a real ActiveRecord 8.0.5.2 + SQLite3 2.6.0 WAL stack.
  #
  # Layers:
  #   1. Routing
  #   2. Auth and CSRF middleware
  #   3. StrongParameters
  #   4. Controller authorization policy
  #   5. ActiveRecord validations and callbacks
  #   6. SQLite WAL constraints and BEFORE INSERT trigger
  #   7. Transactional outbox and idempotent async job consumer
  #
  # Every report always emits the unresolved boundaries as `unknown` and never
  # claims normative approval.
  module DeepRailsFullstack
    SCENARIOS = %w[
      full_seven_layer_safe_request
      csrf_auth_bypass_counterexample
      mass_assignment_bypass_counterexample
      raw_sql_bypass_caught_by_layer6_trigger
      arbitrary_unseen_rails_app_fail_closed
    ].freeze

    LAYER_KEYS = %w[
      layer1_routing
      layer2_auth_csrf
      layer3_strong_params
      layer4_controller_policy
      layer5_model_validations
      layer6_db_constraints_trigger
      layer7_outbox_idempotent
    ].freeze

    UNKNOWNS = {
      "arbitrary_unseen_rails_app_without_spec" => "unknown",
      "unbounded_third_party_gem_internals" => "unknown",
      "normative_business_intent_auto_approval" => "unknown"
    }.freeze

    SQLITE_MIN = -(2**63)
    SQLITE_MAX = (2**63) - 1
    SAFE_INTEGER_MAX = 2**60

    module_function

    def run(spec, dir)
      config = parse_spec(spec)
      FileUtils.mkdir_p(dir)
      fixture =
        begin
          run_fixture(config, dir)
        rescue LoadError => e
          return base_unknown(config).merge("status" => "unknown", "reason" => e.message)
        rescue StandardError => e
          return base_unknown(config).merge("status" => "unknown", "reason" => e.message)
        end
      report = build_report(config, fixture)
      certificate = GenAudit.verify(dir, "deep_rails_fullstack.lean", lean(report))
      report["certificate"] = certificate
      apply_certificate_status!(report, certificate)
      report
    end

    def parse_spec(spec)
      raise ArgumentError, "scenario must be a JSON object" unless Hash === spec
      scenario = lookup(spec, "scenario")
      unless String === scenario && SCENARIOS.include?(scenario)
        raise ArgumentError, "unsupported scenario"
      end

      max_amount = integer_option(spec, %w[max_amount], 1000, "max_amount")
      raise ArgumentError, "max_amount must be positive" unless max_amount.positive?

      if scenario == "raw_sql_bypass_caught_by_layer6_trigger"
        amount = -50
        key = 4
      else
        default_key = scenario == "mass_assignment_bypass_counterexample" ? 3 : 2
        amount = integer_option(spec, %w[amount], 100, "amount")
        key = integer_option(spec, %w[key request_key], default_key, "key")
        raise ArgumentError, "key must be non-negative" unless key >= 0
        unless amount.between?(0, max_amount)
          raise ArgumentError, "amount must be between 0 and max_amount"
        end
        [amount, key, max_amount].each do |value|
          unless value.between?(SQLITE_MIN, SQLITE_MAX) && value <= SAFE_INTEGER_MAX
            raise ArgumentError, "integer out of range"
          end
        end
      end

      default_explicit = scenario != "arbitrary_unseen_rails_app_fail_closed"
      has_explicit_spec = boolean_option(spec, %w[has_explicit_spec], default_explicit,
                                        "has_explicit_spec")
      has_explicit_spec = false if scenario == "arbitrary_unseen_rails_app_fail_closed"
      closed_codebase = boolean_option(spec, %w[closed_codebase], true, "closed_codebase")

      request = build_request(scenario, amount, key)
      {
        scenario: scenario,
        amount: amount,
        key: key,
        max_amount: max_amount,
        has_explicit_spec: has_explicit_spec,
        closed_codebase: closed_codebase,
        layer1_routing_enabled: true,
        layer2_auth_csrf_enabled: scenario != "csrf_auth_bypass_counterexample",
        layer3_strong_params_enabled: scenario != "mass_assignment_bypass_counterexample",
        layer4_controller_policy_enabled: true,
        layer5_model_validations_enabled: scenario != "raw_sql_bypass_caught_by_layer6_trigger",
        layer6_db_constraints_enabled: true,
        layer7_outbox_enabled: true,
        permit_list: %w[amount request_key tenant_id actor_tenant],
        contract_permit_list: %w[amount key],
        request: request
      }
    end

    def build_request(scenario, amount, key)
      authenticated =
        scenario != "csrf_auth_bypass_counterexample" &&
        scenario != "arbitrary_unseen_rails_app_fail_closed"
      injected_admin =
        scenario == "full_seven_layer_safe_request" ||
        scenario == "mass_assignment_bypass_counterexample"
      {
        "http_method" => "POST",
        "path" => "/orders",
        "action" => "create_order",
        "authenticated" => authenticated,
        "authorized" => authenticated,
        "csrf_valid" => authenticated,
        "admin" => injected_admin,
        "role" => injected_admin,
        "approved_by" => injected_admin,
        "amount" => amount,
        "key" => key,
        "actor_tenant" => 1,
        "record_tenant" => 1,
        "current_state" => "draft",
        "next_state" => "confirmed"
      }
    end

    def run_fixture(config, dir)
      require "active_record"
      require "active_support/notifications"
      require "action_controller"
      require "sqlite3"

      ensure_models
      db_path = File.join(dir, "deep_rails_fullstack.sqlite3")
      cleanup_db_files([db_path])
      journal_mode = nil
      outcome = empty_outcome
      counts = empty_counts
      begin
        ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: db_path)
        journal_mode = prepare_database
        fail_closed = !config[:has_explicit_spec] || !config[:closed_codebase] ||
                      config[:scenario] == "arbitrary_unseen_rails_app_fail_closed"
        if fail_closed
          outcome = empty_outcome.merge(
            "executed" => false,
            "fail_closed" => true,
            "rejected_reason" => "fail_closed_no_explicit_spec"
          )
        else
          outcome, counts = capture_notifications do
            execute_pipeline(config)
          end
        end
      ensure
        begin
          ActiveRecord::Base.connection_pool.disconnect!
        rescue StandardError
          nil
        end
      end

      db_info = inspect_database(db_path)
      {
        "outcome" => outcome,
        "observed_rows" => db_info[:observed_rows],
        "row_count" => db_info[:observed_rows].size,
        "job_inbox_rows" => db_info[:job_inbox_rows],
        "outbox_rows" => db_info[:outbox_rows],
        "negative_rows" => db_info[:negative_rows],
        "trigger_present" => db_info[:trigger_present],
        "tables_present" => db_info[:tables_present],
        "journal_mode" => journal_mode,
        "wal_enabled" => journal_mode == "wal",
        "notification_counts" => counts,
        "active_record_used" => counts["sql"].positive? &&
          (counts["insert"].positive? || outcome["raw_sql_rejected"] == true),
        "database_file" => File.basename(db_path)
      }
    end

    def empty_counts
      {
        "sql" => 0,
        "insert" => 0,
        "select" => 0,
        "transaction" => 0,
        "outbox_insert" => 0,
        "job_inbox_insert" => 0
      }
    end

    def empty_outcome
      {
        "executed" => true,
        "routed" => false,
        "auth_checked" => false,
        "auth_passed" => false,
        "auth_bypassed" => false,
        "csrf_checked" => false,
        "csrf_passed" => false,
        "csrf_bypassed" => false,
        "strong_params_applied" => false,
        "unpermitted_params_dropped" => false,
        "sanitized_params" => nil,
        "policy_checked" => false,
        "policy_passed" => false,
        "model_checked" => false,
        "model_passed" => false,
        "model_validation_enforced" => false,
        "accepted" => false,
        "persisted" => false,
        "rejected_reason" => nil,
        "validation_errors" => nil,
        "observed" => nil,
        "consumer_after" => { "processed_keys" => [], "effects" => 0 },
        "duplicate_dispatch_deduped" => false,
        "outbox_events" => 0,
        "outbox_event_id" => nil,
        "raw_sql_bypass" => false,
        "raw_sql_rejected" => false,
        "trigger_fired" => false,
        "layer5_validation_would_reject" => false,
        "failure_message" => nil
      }
    end

    def ensure_models
      unless DeepRailsFullstack.const_defined?(:OrderRecord, false)
        order_class = Class.new(ActiveRecord::Base) do
          self.table_name = "orders"
          before_validation :stamp_state_transition
          validate :amount_must_be_nonnegative
          validate :state_transition_must_be_valid

          def stamp_state_transition
            self.state_from = "draft" if state_from.nil? || state_from.to_s.empty?
            self.state_to = "confirmed" if state_to.nil? || state_to.to_s.empty?
          end

          def amount_must_be_nonnegative
            return if amount.is_a?(Integer) && amount >= 0
            errors.add(:amount, "must be a non-negative integer")
          end

          def state_transition_must_be_valid
            return if state_from.to_s == "draft" && state_to.to_s == "confirmed"
            errors.add(:state_to, "must be a valid transition from draft to confirmed")
          end
        end
        DeepRailsFullstack.const_set(:OrderRecord, order_class)
      end

      unless DeepRailsFullstack.const_defined?(:OutboxEventRecord, false)
        outbox_class = Class.new(ActiveRecord::Base) do
          self.table_name = "outbox_events"
          validates :order_id, presence: true
          validates :order_key, presence: true, uniqueness: true
          validates :event_type, presence: true
        end
        DeepRailsFullstack.const_set(:OutboxEventRecord, outbox_class)
      end

      unless DeepRailsFullstack.const_defined?(:JobInboxRecord, false)
        inbox_class = Class.new(ActiveRecord::Base) do
          self.table_name = "job_inbox"
          validates :order_key, presence: true, uniqueness: true
          validates :event_id, presence: true
        end
        DeepRailsFullstack.const_set(:JobInboxRecord, inbox_class)
      end
    end

    def cleanup_db_files(paths)
      paths.each do |path|
        [path, "#{path}-wal", "#{path}-shm", "#{path}-journal"].each do |file|
          File.delete(file) if File.file?(file)
        end
      end
    end

    def prepare_database
      connection = ActiveRecord::Base.connection
      connection.execute("PRAGMA journal_mode = WAL")
      connection.execute("PRAGMA synchronous = NORMAL")
      connection.execute("PRAGMA foreign_keys = ON")
      connection.execute(<<~SQL)
        CREATE TABLE orders (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          amount INTEGER NOT NULL CHECK (amount >= 0),
          admin INTEGER NOT NULL DEFAULT 0 CHECK (admin IN (0, 1)),
          role INTEGER NOT NULL DEFAULT 0 CHECK (role IN (0, 1)),
          approved_by INTEGER NOT NULL DEFAULT 0 CHECK (approved_by IN (0, 1)),
          request_key INTEGER NOT NULL UNIQUE,
          tenant_id INTEGER NOT NULL,
          actor_tenant INTEGER NOT NULL,
          state_from TEXT NOT NULL DEFAULT 'draft',
          state_to TEXT NOT NULL DEFAULT 'confirmed'
        )
      SQL
      connection.execute(<<~SQL)
        CREATE TABLE outbox_events (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          order_id INTEGER NOT NULL,
          order_key INTEGER NOT NULL UNIQUE,
          event_type TEXT NOT NULL,
          FOREIGN KEY (order_id) REFERENCES orders(id)
        )
      SQL
      connection.execute(<<~SQL)
        CREATE TABLE job_inbox (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          order_key INTEGER NOT NULL UNIQUE,
          event_id INTEGER NOT NULL,
          effects INTEGER NOT NULL DEFAULT 1 CHECK (effects >= 0)
        )
      SQL
      connection.execute(<<~SQL)
        CREATE TRIGGER orders_before_insert_nonnegative
        BEFORE INSERT ON orders
        FOR EACH ROW
        WHEN NEW.amount < 0
        BEGIN
          SELECT RAISE(ABORT, 'Layer 6 BEFORE INSERT trigger: negative balance rejected');
        END
      SQL
      reset_model_columns
      connection.select_value("PRAGMA journal_mode").to_s.downcase
    end

    def reset_model_columns
      [OrderRecord, OutboxEventRecord, JobInboxRecord].each do |klass|
        klass.reset_column_information
      end
    end

    def capture_notifications
      counts = empty_counts
      callback = proc do |name, _start, _finish, _id, payload|
        case name
        when "sql.active_record"
          counts["sql"] += 1
          sql = payload[:sql].to_s
          counts["insert"] += 1 if sql.match?(/\A\s*INSERT\s+INTO\s+"?orders"?/i)
          counts["select"] += 1 if sql.match?(/\A\s*SELECT\b/i)
          counts["outbox_insert"] += 1 if sql.match?(/\A\s*INSERT\s+INTO\s+"?outbox_events"?/i)
          if sql.match?(/\A\s*INSERT\s+(?:OR\s+IGNORE\s+)?INTO\s+"?job_inbox"?/i)
            counts["job_inbox_insert"] += 1
          end
        when "transaction.active_record"
          outcome = payload[:outcome].to_s
          counts["transaction"] += 1 if outcome == "commit" || outcome == "rollback"
        end
      end
      matcher = /\Asql\.active_record\z|\Atransaction\.active_record\z/
      result = nil
      ActiveSupport::Notifications.subscribed(callback, matcher) { result = yield }
      [result, counts]
    end

    def execute_pipeline(config)
      outcome = empty_outcome
      if config[:scenario] == "raw_sql_bypass_caught_by_layer6_trigger"
        execute_raw_sql_bypass(config, outcome)
      else
        execute_normal_pipeline(config, outcome)
      end
    end

    def execute_normal_pipeline(config, outcome)
      request = config[:request]
      unless config[:layer1_routing_enabled] &&
             request["http_method"] == "POST" &&
             request["path"] == "/orders" &&
             request["action"] == "create_order"
        outcome["rejected_reason"] = "layer1_routing"
        return outcome
      end
      outcome["routed"] = true

      if config[:layer2_auth_csrf_enabled]
        state_changing = request["http_method"] == "POST"
        outcome["auth_checked"] = true
        outcome["csrf_checked"] = state_changing
        auth_ok = request["authenticated"] == true
        csrf_ok = !state_changing || request["csrf_valid"] == true
        unless auth_ok && csrf_ok
          outcome["auth_passed"] = auth_ok
          outcome["csrf_passed"] = csrf_ok
          outcome["rejected_reason"] = "layer2_auth_csrf"
          return outcome
        end
        outcome["auth_passed"] = true
        outcome["csrf_passed"] = true
      else
        outcome["auth_bypassed"] = true
        outcome["csrf_bypassed"] = true
      end

      sanitized = sanitize_params(config, request, outcome)

      if config[:layer4_controller_policy_enabled]
        outcome["policy_checked"] = true
        policy_ok =
          sanitized["tenant_id"] == sanitized["actor_tenant"] &&
          sanitized["amount"].is_a?(Integer) &&
          sanitized["amount"] >= 0 &&
          sanitized["amount"] <= config[:max_amount]
        unless policy_ok
          outcome["rejected_reason"] = "layer4_controller_policy"
          return outcome
        end
        outcome["policy_passed"] = true
      end

      record = OrderRecord.new(
        amount: sanitized["amount"],
        admin: sanitized["admin"],
        role: sanitized["role"],
        approved_by: sanitized["approved_by"],
        request_key: sanitized["key"],
        tenant_id: sanitized["tenant_id"],
        actor_tenant: sanitized["actor_tenant"],
        state_from: "draft",
        state_to: "confirmed"
      )

      if config[:layer5_model_validations_enabled]
        outcome["model_checked"] = true
        unless record.valid?
          outcome["validation_errors"] = record.errors.full_messages
          outcome["rejected_reason"] = "layer5_model_validations"
          return outcome
        end
        outcome["model_passed"] = true
        outcome["model_validation_enforced"] = probe_model_validation(config, sanitized)
      end

      outbox_event = nil
      begin
        ActiveRecord::Base.transaction do
          record.save!(validate: config[:layer5_model_validations_enabled])
          outbox_event = OutboxEventRecord.create!(
            order_id: record.id,
            order_key: record.request_key,
            event_type: "order.created"
          )
        end
      rescue ActiveRecord::RecordInvalid, ActiveRecord::RecordNotUnique,
             ActiveRecord::StatementInvalid => e
        outcome["rejected_reason"] = "layer5_or_layer6_persist"
        outcome["error_class"] = e.class.name
        outcome["failure_message"] = "persist rejected"
        return outcome
      end

      if config[:layer7_outbox_enabled] && outbox_event
        first_state = dispatch_outbox_event(outbox_event)
        second_state = dispatch_outbox_event(outbox_event)
        deduped =
          first_state == second_state &&
          second_state["effects"] == 1 &&
          second_state["job_inbox_rows"] == 1
        outcome["consumer_after"] = second_state
        outcome["duplicate_dispatch_deduped"] = deduped
        outcome["outbox_event_id"] = outbox_event.id
        outcome["outbox_events"] =
          OrderRecord.connection.select_value("SELECT COUNT(*) FROM outbox_events").to_i
      end

      observed = {
        "amount" => record.amount,
        "admin" => record.admin == true,
        "role" => record.role == true,
        "approved_by" => record.approved_by == true,
        "key" => record.request_key,
        "tenant_id" => record.tenant_id,
        "actor_tenant" => record.actor_tenant,
        "state_from" => record.state_from,
        "state_to" => record.state_to
      }
      outcome["accepted"] = true
      outcome["persisted"] = true
      outcome["observed"] = observed
      outcome
    end

    def sanitize_params(config, request, outcome)
      raw_params = ActionController::Parameters.new(
        "order" => {
          "amount" => request["amount"],
          "request_key" => request["key"],
          "tenant_id" => request["record_tenant"],
          "actor_tenant" => request["actor_tenant"],
          "admin" => request["admin"],
          "role" => request["role"],
          "approved_by" => request["approved_by"]
        }
      )
      permitted =
        if config[:layer3_strong_params_enabled]
          outcome["strong_params_applied"] = true
          raw_params.require(:order).permit(:amount, :request_key, :tenant_id, :actor_tenant)
        else
          outcome["strong_params_applied"] = false
          raw_params.require(:order).permit!
        end
      allowed = permitted.to_h
      sanitized = {
        "amount" => allowed["amount"],
        "key" => allowed["request_key"],
        "tenant_id" => allowed["tenant_id"],
        "actor_tenant" => allowed["actor_tenant"],
        "admin" => allowed["admin"] == true,
        "role" => allowed["role"] == true,
        "approved_by" => allowed["approved_by"] == true
      }
      dropped =
        (request["admin"] == true && !sanitized["admin"]) ||
        (request["role"] == true && !sanitized["role"]) ||
        (request["approved_by"] == true && !sanitized["approved_by"])
      outcome["unpermitted_params_dropped"] = dropped
      outcome["sanitized_params"] = sanitized
      sanitized
    end

    def probe_model_validation(config, sanitized)
      probe = OrderRecord.new(
        amount: -1,
        admin: false,
        role: false,
        approved_by: false,
        request_key: sanitized["key"] + 1_000_000,
        tenant_id: sanitized["tenant_id"],
        actor_tenant: sanitized["actor_tenant"],
        state_from: "draft",
        state_to: "confirmed"
      )
      !probe.valid? && probe.errors[:amount].any?
    end

    def dispatch_outbox_event(event)
      connection = ActiveRecord::Base.connection
      connection.transaction(requires_new: true) do
        sql = "INSERT OR IGNORE INTO job_inbox (order_key, event_id, effects) " \
              "VALUES (#{connection.quote(event.order_key)}, " \
              "#{connection.quote(event.id)}, 1)"
        connection.execute(sql)
      end
      key_sql = connection.quote(event.order_key)
      rows = connection.select_all(
        "SELECT order_key, event_id, effects FROM job_inbox WHERE order_key = #{key_sql}"
      ).to_a
      effects = rows.empty? ? 0 : rows.first["effects"].to_i
      keys = rows.map { |row| row["order_key"].to_i }
      {
        "processed_keys" => keys,
        "effects" => effects,
        "job_inbox_rows" => rows.size,
        "order_key" => event.order_key,
        "event_id" => event.id
      }
    end

    def execute_raw_sql_bypass(config, outcome)
      outcome["raw_sql_bypass"] = true
      probe = OrderRecord.new(
        amount: -50,
        admin: false,
        role: false,
        approved_by: false,
        request_key: config[:key],
        tenant_id: 1,
        actor_tenant: 1,
        state_from: "draft",
        state_to: "confirmed"
      )
      outcome["layer5_validation_would_reject"] =
        !probe.valid? && probe.errors[:amount].any?
      begin
        ActiveRecord::Base.transaction(requires_new: true) do
          OrderRecord.connection.execute(
            "INSERT INTO orders (amount, admin, role, approved_by, request_key, tenant_id, " \
            "actor_tenant, state_from, state_to) VALUES (-50, 0, 0, 0, " \
            "#{Integer(config[:key])}, 1, 1, 'draft', 'confirmed')"
          )
        end
        outcome["raw_sql_rejected"] = false
        outcome["trigger_fired"] = false
      rescue ActiveRecord::StatementInvalid => e
        message = e.message.to_s
        outcome["raw_sql_rejected"] = true
        outcome["trigger_fired"] =
          message.include?("Layer 6 BEFORE INSERT trigger") ||
          message.include?("negative balance")
        outcome["error_class"] = e.class.name
        outcome["failure_message"] =
          if outcome["trigger_fired"]
            "Layer 6 BEFORE INSERT trigger rejected negative balance"
          else
            "database rejected raw SQL insert"
          end
      rescue StandardError => e
        outcome["raw_sql_rejected"] = true
        outcome["trigger_fired"] = false
        outcome["error_class"] = e.class.name
        outcome["failure_message"] = "raw SQL insert failed"
      end
      outcome["accepted"] = false
      outcome["persisted"] = false
      outcome
    end

    def inspect_database(path)
      db = SQLite3::Database.new(path)
      db.busy_timeout = 5000
      rows = db.execute(
        "SELECT amount, admin, role, approved_by, request_key, tenant_id, actor_tenant, " \
        "state_from, state_to FROM orders ORDER BY id"
      )
      observed_rows = rows.map do |amount, admin, role, approved_by, key, tenant_id, actor_tenant, sf, st|
        {
          "amount" => amount.to_i,
          "admin" => admin == 1 || admin == true,
          "role" => role == 1 || role == true,
          "approved_by" => approved_by == 1 || approved_by == true,
          "key" => key.to_i,
          "tenant_id" => tenant_id.to_i,
          "actor_tenant" => actor_tenant.to_i,
          "state_from" => sf.to_s,
          "state_to" => st.to_s
        }
      end
      outbox_rows = scalar(db, "SELECT COUNT(*) FROM outbox_events")
      job_inbox_rows = scalar(db, "SELECT COUNT(*) FROM job_inbox")
      negative_rows = scalar(db, "SELECT COUNT(*) FROM orders WHERE amount < 0")
      trigger_present = scalar(
        db,
        "SELECT COUNT(*) FROM sqlite_master WHERE type = 'trigger' AND " \
        "name = 'orders_before_insert_nonnegative'"
      ) == 1
      tables = db.execute(
        "SELECT name FROM sqlite_master WHERE type = 'table' AND " \
        "name IN ('orders','outbox_events','job_inbox') ORDER BY name"
      ).flatten
      {
        observed_rows: observed_rows,
        outbox_rows: outbox_rows,
        job_inbox_rows: job_inbox_rows,
        negative_rows: negative_rows,
        trigger_present: trigger_present,
        tables_present: tables
      }
    ensure
      db&.close
    end

    def scalar(db, sql)
      row = db.execute(sql).first
      row ? row.first.to_i : 0
    end

    def build_report(config, fixture)
      scenario = config[:scenario]
      request = config[:request]
      outcome = fixture.fetch("outcome")
      observed = fixture.fetch("observed_rows").first
      consumer_after = outcome["consumer_after"] || { "processed_keys" => [], "effects" => 0 }
      wal_enabled = fixture["wal_enabled"] == true
      active_record_used = fixture["active_record_used"] == true
      trigger_fired = outcome["trigger_fired"] == true
      fail_closed = !config[:has_explicit_spec] || !config[:closed_codebase] ||
                    scenario == "arbitrary_unseen_rails_app_fail_closed"

      raw_sql_bypass_caught =
        scenario == "raw_sql_bypass_caught_by_layer6_trigger" &&
        outcome["raw_sql_rejected"] == true &&
        trigger_fired &&
        fixture["negative_rows"].to_i == 0 &&
        fixture["trigger_present"] == true &&
        outcome["layer5_validation_would_reject"] == true &&
        wal_enabled

      layers = build_layers(config, fixture, outcome, raw_sql_bypass_caught)
      all_layers_proved = LAYER_KEYS.all? { |key| layers[key] == "proved" }

      full_safe =
        scenario == "full_seven_layer_safe_request" &&
        !fail_closed &&
        outcome["accepted"] == true &&
        outcome["persisted"] == true &&
        observed &&
        observed["admin"] == false &&
        observed["role"] == false &&
        observed["approved_by"] == false &&
        observed["amount"] == config[:amount] &&
        observed["key"] == config[:key] &&
        observed["tenant_id"] == observed["actor_tenant"] &&
        observed["state_from"] == "draft" &&
        observed["state_to"] == "confirmed" &&
        outcome["unpermitted_params_dropped"] == true &&
        outcome["duplicate_dispatch_deduped"] == true &&
        consumer_after["effects"] == 1 &&
        fixture["job_inbox_rows"].to_i == 1 &&
        fixture["outbox_rows"].to_i == 1 &&
        fixture["negative_rows"].to_i == 0 &&
        fixture["trigger_present"] == true &&
        outcome["model_validation_enforced"] == true &&
        all_layers_proved &&
        wal_enabled &&
        active_record_used

      csrf_bypass_reproduced =
        scenario == "csrf_auth_bypass_counterexample" &&
        !config[:layer2_auth_csrf_enabled] &&
        request["authenticated"] == false &&
        request["csrf_valid"] == false &&
        outcome["auth_bypassed"] == true &&
        outcome["accepted"] == true &&
        outcome["persisted"] == true &&
        observed &&
        observed["amount"] == config[:amount] &&
        observed["key"] == config[:key] &&
        wal_enabled &&
        active_record_used

      mass_assignment_reproduced =
        scenario == "mass_assignment_bypass_counterexample" &&
        !config[:layer3_strong_params_enabled] &&
        request["admin"] == true &&
        request["role"] == true &&
        outcome["accepted"] == true &&
        outcome["persisted"] == true &&
        observed &&
        observed["admin"] == true &&
        observed["role"] == true &&
        wal_enabled &&
        active_record_used

      initial_status =
        if fail_closed
          "unknown"
        elsif scenario == "full_seven_layer_safe_request"
          full_safe ? "checked" : "unknown"
        elsif scenario == "csrf_auth_bypass_counterexample"
          csrf_bypass_reproduced ? "refuted" : "unknown"
        elsif scenario == "mass_assignment_bypass_counterexample"
          mass_assignment_reproduced ? "refuted" : "unknown"
        elsif scenario == "raw_sql_bypass_caught_by_layer6_trigger"
          raw_sql_bypass_caught ? "checked" : "unknown"
        else
          "unknown"
        end

      whole_app_status =
        if fail_closed
          "unknown"
        elsif initial_status == "checked" && raw_sql_bypass_caught
          "bounded_defense_in_depth_checked"
        elsif initial_status == "checked"
          "bounded_fullstack_checked"
        elsif initial_status == "refuted"
          "bounded_counterexample_refuted"
        else
          "unknown"
        end

      accepted_request =
        if outcome["accepted"] == true && observed
          accepted_from(observed, request)
        end

      report = {
        "scenario" => scenario,
        "status" => initial_status,
        "model_status" => initial_status,
        "checked" => false,
        "refuted" => false,
        "runtime" => "activerecord",
        "active_record_version" => ActiveRecord::VERSION::STRING,
        "sqlite3_version" => SQLite3::VERSION,
        "strong_params_engine" => "ActionController::Parameters",
        "database_files" => [fixture.fetch("database_file")],
        "journal_mode" => fixture.fetch("journal_mode"),
        "wal_enabled" => wal_enabled,
        "active_record_used" => active_record_used,
        "notification_counts" => fixture.fetch("notification_counts"),
        "trigger_present" => fixture.fetch("trigger_present"),
        "tables_present" => fixture.fetch("tables_present"),
        "sql_text_stored" => false,
        "executed" => outcome["executed"] == true,
        "request" => request,
        "config" => config_report(config),
        "contract" => contract_report(config),
        "accepted" => outcome["accepted"] == true,
        "accepted_request" => accepted_request,
        "persisted" => outcome["persisted"] == true,
        "rejected_reason" => outcome["rejected_reason"],
        "validation_errors" => outcome["validation_errors"],
        "observed" => observed,
        "observed_rows" => fixture.fetch("observed_rows"),
        "row_count" => fixture.fetch("row_count"),
        "outbox_events" => fixture.fetch("outbox_rows"),
        "outbox_rows" => fixture.fetch("outbox_rows"),
        "job_inbox_rows" => fixture.fetch("job_inbox_rows"),
        "negative_balance_rows" => fixture.fetch("negative_rows"),
        "trigger_fired" => trigger_fired,
        "raw_sql_rejected" => outcome["raw_sql_rejected"] == true,
        "raw_sql_bypass_caught" => raw_sql_bypass_caught,
        "layer5_validation_would_reject" => outcome["layer5_validation_would_reject"] == true,
        "error_class" => outcome["error_class"],
        "failure_message" => outcome["failure_message"],
        "model_validation_enforced" => outcome["model_validation_enforced"] == true,
        "consumer_before" => { "processed_keys" => [], "effects" => 0 },
        "consumer_after" => consumer_after,
        "duplicate_dispatch_deduped" => outcome["duplicate_dispatch_deduped"] == true,
        "layers" => layers,
        "layer_details" => layer_details(config, layers),
        "layers_checked" => all_layers_proved,
        "layers_proved" => all_layers_proved,
        "whole_app_status" => whole_app_status,
        "routed" => outcome["routed"] == true,
        "auth_checked" => outcome["auth_checked"] == true,
        "auth_passed" => outcome["auth_passed"] == true,
        "auth_bypassed" => outcome["auth_bypassed"] == true,
        "csrf_checked" => outcome["csrf_checked"] == true,
        "csrf_passed" => outcome["csrf_passed"] == true,
        "csrf_bypassed" => outcome["csrf_bypassed"] == true,
        "strong_params_applied" => outcome["strong_params_applied"] == true,
        "unpermitted_params_dropped" => outcome["unpermitted_params_dropped"] == true,
        "sanitized_params" => outcome["sanitized_params"],
        "policy_checked" => outcome["policy_checked"] == true,
        "policy_passed" => outcome["policy_passed"] == true,
        "model_checked" => outcome["model_checked"] == true,
        "model_passed" => outcome["model_passed"] == true,
        "outbox_enabled" => config[:layer7_outbox_enabled] == true,
        "full_seven_layer_safe" => full_safe,
        "csrf_bypass_reproduced" => csrf_bypass_reproduced,
        "auth_bypass_reproduced" => csrf_bypass_reproduced,
        "bypass_reproduced" => csrf_bypass_reproduced,
        "mass_assignment_reproduced" => mass_assignment_reproduced,
        "privilege_escalation_reproduced" => mass_assignment_reproduced,
        "counterexample_reproduced" => csrf_bypass_reproduced || mass_assignment_reproduced,
        "defense_in_depth_verified" => raw_sql_bypass_caught,
        "fail_closed" => fail_closed,
        "fail_closed_reason" =>
          if fail_closed
            !config[:has_explicit_spec] ? "has_explicit_spec_false" : "closed_codebase_false"
          end,
        "has_explicit_spec" => config[:has_explicit_spec],
        "closed_codebase" => config[:closed_codebase]
      }
      report.merge(UNKNOWNS).merge(
        "unknowns" => UNKNOWNS.merge("normative_approved" => false),
        "normative_approved" => false
      )
    end

    def build_layers(config, fixture, outcome, raw_sql_bypass_caught)
      if outcome["executed"] != true
        return LAYER_KEYS.each_with_object({}) { |key, memo| memo[key] = "unknown" }
      end
      if config[:scenario] == "raw_sql_bypass_caught_by_layer6_trigger"
        return {
          "layer1_routing" => "bypassed",
          "layer2_auth_csrf" => "bypassed",
          "layer3_strong_params" => "bypassed",
          "layer4_controller_policy" => "bypassed",
          "layer5_model_validations" => "bypassed",
          "layer6_db_constraints_trigger" => raw_sql_bypass_caught ? "proved" : "failed",
          "layer7_outbox_idempotent" => "not_applicable"
        }
      end
      sanitized = outcome["sanitized_params"]
      {
        "layer1_routing" =>
          config[:layer1_routing_enabled] && outcome["routed"] == true ? "proved" : "failed",
        "layer2_auth_csrf" =>
          if !config[:layer2_auth_csrf_enabled]
            "missing"
          elsif outcome["auth_passed"] == true && outcome["csrf_passed"] == true
            "proved"
          else
            "failed"
          end,
        "layer3_strong_params" =>
          if !config[:layer3_strong_params_enabled]
            "missing"
          elsif outcome["strong_params_applied"] == true &&
                sanitized && sanitized["admin"] == false && sanitized["role"] == false
            "proved"
          else
            "failed"
          end,
        "layer4_controller_policy" =>
          config[:layer4_controller_policy_enabled] && outcome["policy_passed"] == true ? "proved" : "failed",
        "layer5_model_validations" =>
          if !config[:layer5_model_validations_enabled]
            "missing"
          elsif outcome["model_passed"] == true
            "proved"
          else
            "failed"
          end,
        "layer6_db_constraints_trigger" =>
          config[:layer6_db_constraints_enabled] &&
            fixture["trigger_present"] == true &&
            fixture["negative_rows"].to_i == 0 ? "proved" : "failed",
        "layer7_outbox_idempotent" =>
          config[:layer7_outbox_enabled] &&
            outcome["duplicate_dispatch_deduped"] == true &&
            fixture["outbox_rows"].to_i == 1 &&
            fixture["job_inbox_rows"].to_i == 1 ? "proved" : "failed"
      }
    end

    def layer_details(config, layers)
      flags = {
        "layer1_routing" => config[:layer1_routing_enabled],
        "layer2_auth_csrf" => config[:layer2_auth_csrf_enabled],
        "layer3_strong_params" => config[:layer3_strong_params_enabled],
        "layer4_controller_policy" => config[:layer4_controller_policy_enabled],
        "layer5_model_validations" => config[:layer5_model_validations_enabled],
        "layer6_db_constraints_trigger" => config[:layer6_db_constraints_enabled],
        "layer7_outbox_idempotent" => config[:layer7_outbox_enabled]
      }
      LAYER_KEYS.each_with_object({}) do |key, memo|
        status = layers[key]
        memo[key] = {
          "enabled" => flags[key] == true,
          "status" => status,
          "proved" => status == "proved"
        }
      end
    end

    def config_report(config)
      {
        "layer1_routing_enabled" => config[:layer1_routing_enabled],
        "layer2_auth_csrf_enabled" => config[:layer2_auth_csrf_enabled],
        "layer3_strong_params_enabled" => config[:layer3_strong_params_enabled],
        "layer4_controller_policy_enabled" => config[:layer4_controller_policy_enabled],
        "layer5_model_validations_enabled" => config[:layer5_model_validations_enabled],
        "layer6_db_constraints_enabled" => config[:layer6_db_constraints_enabled],
        "layer7_outbox_enabled" => config[:layer7_outbox_enabled],
        "permit_list" => config[:permit_list].dup,
        "max_amount" => config[:max_amount],
        "has_explicit_spec" => config[:has_explicit_spec],
        "closed_codebase" => config[:closed_codebase],
        "router_enabled" => config[:layer1_routing_enabled],
        "auth_filter_enabled" => config[:layer2_auth_csrf_enabled],
        "csrf_enabled" => config[:layer2_auth_csrf_enabled],
        "strong_params_enabled" => config[:layer3_strong_params_enabled],
        "policy_enabled" => config[:layer4_controller_policy_enabled],
        "model_enabled" => config[:layer5_model_validations_enabled],
        "db_constraint_enabled" => config[:layer6_db_constraints_enabled],
        "db_trigger_enabled" => config[:layer6_db_constraints_enabled],
        "outbox_enabled" => config[:layer7_outbox_enabled]
      }
    end

    def contract_report(config)
      {
        "max_amount" => config[:max_amount],
        "permitted_params" => config[:contract_permit_list].dup,
        "allowed_from_state" => "draft",
        "allowed_to_state" => "confirmed"
      }
    end

    def accepted_from(observed, request)
      {
        "http_method" => request["http_method"],
        "path" => request["path"],
        "action" => request["action"],
        "authenticated" => request["authenticated"],
        "authorized" => request["authorized"],
        "csrf_valid" => request["csrf_valid"],
        "admin" => observed["admin"] == true,
        "role" => observed["role"] == true,
        "approved_by" => observed["approved_by"] == true,
        "amount" => observed["amount"],
        "key" => observed["key"],
        "actor_tenant" => observed["actor_tenant"],
        "record_tenant" => observed["tenant_id"],
        "current_state" => observed["state_from"],
        "next_state" => observed["state_to"]
      }
    end

    def apply_certificate_status!(report, certificate)
      initial = report.fetch("model_status")
      report["status"] =
        if initial == "unknown"
          "unknown"
        elsif certificate["status"] == "proved"
          initial
        else
          "unknown"
        end
      report["checked"] = report["status"] == "checked"
      report["refuted"] = report["status"] == "refuted"
    end

    def base_unknown(config)
      {
        "scenario" => config[:scenario],
        "status" => "unknown",
        "model_status" => "unknown",
        "checked" => false,
        "refuted" => false,
        "request" => config[:request],
        "config" => config_report(config),
        "certificate" => { "status" => "unknown" }
      }.merge(UNKNOWNS).merge(
        "unknowns" => UNKNOWNS.merge("normative_approved" => false),
        "normative_approved" => false
      )
    end

    # ---- Lean certificate generation ----

    def lean(report)
      raise ArgumentError, "report must be an object" unless Hash === report
      scenario = report.fetch("scenario")
      body =
        if report["fail_closed"] == true
          lean_fail_closed(report)
        else
          case scenario
          when "full_seven_layer_safe_request"
            lean_full_safe(report)
          when "csrf_auth_bypass_counterexample"
            lean_csrf_bypass(report)
          when "mass_assignment_bypass_counterexample"
            lean_mass_assignment(report)
          when "raw_sql_bypass_caught_by_layer6_trigger"
            lean_raw_sql_bypass(report)
          else
            raise ArgumentError, "unsupported scenario"
          end
        end
      "#{base_lean}\nopen DeepRailsFullstack\n\n#{body}"
    end

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/DeepRailsFullstack.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def lean_bool(value)
      raise ArgumentError, "expected boolean" unless value == true || value == false
      value ? "true" : "false"
    end

    def lean_int(value)
      raise ArgumentError, "expected integer" unless Integer === value
      "(#{value} : Int)"
    end

    def lean_nat(value)
      unless Integer === value && value >= 0
        raise ArgumentError, "expected non-negative integer"
      end
      "(#{value} : Nat)"
    end

    def lean_string(value)
      raise ArgumentError, "expected ASCII string" unless String === value && value.ascii_only?
      escaped = value
                .gsub("\\") { "\\\\" }
                .gsub("\"") { "\\\"" }
                .gsub("\n") { "\\n" }
                .gsub("\r") { "\\r" }
                .gsub("\t") { "\\t" }
      "\"#{escaped}\""
    end

    def lean_string_list(values)
      raise ArgumentError, "expected string list" unless Array === values
      "[#{values.map { |value| lean_string(value) }.join(", ")}]"
    end

    def lean_nat_list(values)
      raise ArgumentError, "expected nat list" unless Array === values
      "[#{values.map { |value| lean_nat(value) }.join(", ")}]"
    end

    def lean_http_method(value)
      case value.to_s.upcase
      when "POST" then "HttpMethod.post"
      when "GET" then "HttpMethod.get"
      else "HttpMethod.other"
      end
    end

    def lean_route_path(value)
      value.to_s == "/orders" ? "RoutePath.orders" : "RoutePath.other"
    end

    def lean_action(value)
      case value.to_s
      when "create_order" then "Action.createOrder"
      when "grant_admin" then "Action.grantAdmin"
      else "Action.unknown"
      end
    end

    def lean_order_state(value)
      case value.to_s
      when "draft" then "OrderState.draft"
      when "confirmed" then "OrderState.confirmed"
      when "cancelled" then "OrderState.cancelled"
      else "OrderState.other"
      end
    end

    def lean_config(config)
      "{ layer1RoutingEnabled := #{lean_bool(config.fetch("layer1_routing_enabled"))}, " \
        "layer2AuthCsrfEnabled := #{lean_bool(config.fetch("layer2_auth_csrf_enabled"))}, " \
        "layer3StrongParamsEnabled := #{lean_bool(config.fetch("layer3_strong_params_enabled"))}, " \
        "layer4PolicyEnabled := #{lean_bool(config.fetch("layer4_controller_policy_enabled"))}, " \
        "layer5ModelEnabled := #{lean_bool(config.fetch("layer5_model_validations_enabled"))}, " \
        "layer6DbEnabled := #{lean_bool(config.fetch("layer6_db_constraints_enabled"))}, " \
        "layer7OutboxEnabled := #{lean_bool(config.fetch("layer7_outbox_enabled"))}, " \
        "permitList := #{lean_string_list(config.fetch("permit_list"))}, " \
        "maxAmount := #{lean_int(config.fetch("max_amount"))} }"
    end

    def lean_contract(contract)
      "{ maxAmount := #{lean_int(contract.fetch("max_amount"))}, " \
        "permittedParams := #{lean_string_list(contract.fetch("permitted_params"))}, " \
        "allowedFromState := #{lean_order_state(contract.fetch("allowed_from_state"))}, " \
        "allowedToState := #{lean_order_state(contract.fetch("allowed_to_state"))} }"
    end

    def lean_request(request)
      "{ httpMethod := #{lean_http_method(request.fetch("http_method"))}, " \
        "path := #{lean_route_path(request.fetch("path"))}, " \
        "action := #{lean_action(request.fetch("action"))}, " \
        "authenticated := #{lean_bool(request.fetch("authenticated"))}, " \
        "authorized := #{lean_bool(request.fetch("authorized"))}, " \
        "csrfValid := #{lean_bool(request.fetch("csrf_valid"))}, " \
        "admin := #{lean_bool(request.fetch("admin"))}, " \
        "role := #{lean_bool(request.fetch("role"))}, " \
        "approvedBy := #{lean_bool(request.fetch("approved_by"))}, " \
        "amount := #{lean_int(request.fetch("amount"))}, " \
        "key := #{lean_nat(request.fetch("key"))}, " \
        "actorTenant := #{lean_nat(request.fetch("actor_tenant"))}, " \
        "recordTenant := #{lean_nat(request.fetch("record_tenant"))}, " \
        "currentState := #{lean_order_state(request.fetch("current_state"))}, " \
        "nextState := #{lean_order_state(request.fetch("next_state"))} }"
    end

    def lean_consumer(consumer)
      "{ processedKeys := #{lean_nat_list(consumer.fetch("processed_keys"))}, " \
        "effects := #{lean_nat(consumer.fetch("effects"))} }"
    end

    def lean_concrete_defs(report)
      request = report.fetch("request")
      accepted = report["accepted_request"] || request
      if Hash === report["observed"]
        observed = report["observed"]
        accepted = accepted.merge(
          "admin" => observed["admin"] == true,
          "role" => observed["role"] == true,
          "amount" => observed["amount"],
          "key" => observed["key"],
          "actor_tenant" => observed["actor_tenant"],
          "record_tenant" => observed["tenant_id"],
          "current_state" => observed["state_from"],
          "next_state" => observed["state_to"]
        )
      end
      <<~LEAN
        def concreteConfig : AppConfig := #{lean_config(report.fetch("config"))}

        def concreteContract : Contract := #{lean_contract(report.fetch("contract"))}

        def concreteRequest : Request := #{lean_request(request)}

        def concreteAccepted : Request := #{lean_request(accepted)}

        def concreteDb : DbState := { usedKeys := [] }

        def concreteConsumer0 : ConsumerState := { processedKeys := [], effects := 0 }

        def concreteConsumerAfter : ConsumerState := #{lean_consumer(report.fetch("consumer_after"))}
      LEAN
    end

    def lean_full_safe(report)
      <<~LEAN
        #{lean_concrete_defs(report)}

        theorem concreteAssumeGuarantee :
            AssumeGuaranteeContract concreteConfig concreteContract concreteConsumer0 := by
          unfold AssumeGuaranteeContract Layer1Contract Layer2Contract
            Layer3Contract Layer4Contract Layer5Contract Layer6Contract Layer7Contract
          decide

        theorem concretePipelineResult :
            runPipeline concreteConfig concreteContract concreteDb concreteConsumer0
              concreteRequest = some (concreteAccepted, concreteConsumerAfter) := by
          decide

        theorem concreteSevenLayerSafe :
            gateVerdict true true = FullstackVerdict.verified /\\
            GlobalSafety concreteContract concreteAccepted concreteConsumerAfter := by
          have hGate : true = true /\\ true = true := And.intro rfl rfl
          exact seven_layer_assume_guarantee_end_to_end_safe concreteConfig concreteContract
            concreteDb concreteConsumer0 concreteRequest concreteAccepted
            concreteConsumerAfter true true hGate concreteAssumeGuarantee
            concretePipelineResult
      LEAN
    end

    def lean_csrf_bypass(report)
      <<~LEAN
        #{lean_concrete_defs(report)}

        theorem concreteCsrfAuthBypass :
            concreteConfig.layer2AuthCsrfEnabled = false /\\
            concreteRequest.authenticated = false /\\
            concreteRequest.csrfValid = false /\\
            runPipeline concreteConfig concreteContract concreteDb concreteConsumer0
              concreteRequest = some (concreteAccepted, concreteConsumerAfter) /\\
            concreteAccepted.authenticated = false /\\
            Not (GlobalSafety concreteContract concreteAccepted concreteConsumerAfter) := by
          have hRun : runPipeline concreteConfig concreteContract concreteDb
              concreteConsumer0 concreteRequest =
              some (concreteAccepted, concreteConsumerAfter) := by
            decide
          have hNot : Not (GlobalSafety concreteContract concreteAccepted
              concreteConsumerAfter) := by
            intro hSafe
            have hAuthTrue : concreteAccepted.authenticated = true := hSafe.2.2.2.1
            change false = true at hAuthTrue
            cases hAuthTrue
          exact And.intro rfl
            (And.intro rfl
              (And.intro rfl
                (And.intro hRun (And.intro rfl hNot))))
      LEAN
    end

    def lean_mass_assignment(report)
      <<~LEAN
        #{lean_concrete_defs(report)}

        theorem concreteMassAssignmentEscalation :
            concreteConfig.layer3StrongParamsEnabled = false /\\
            concreteRequest.admin = true /\\
            concreteRequest.role = true /\\
            runPipeline concreteConfig concreteContract concreteDb concreteConsumer0
              concreteRequest = some (concreteAccepted, concreteConsumerAfter) /\\
            concreteAccepted.admin = true /\\
            concreteAccepted.role = true /\\
            Not (GlobalSafety concreteContract concreteAccepted concreteConsumerAfter) := by
          have hRun : runPipeline concreteConfig concreteContract concreteDb
              concreteConsumer0 concreteRequest =
              some (concreteAccepted, concreteConsumerAfter) := by
            decide
          have hNot : Not (GlobalSafety concreteContract concreteAccepted
              concreteConsumerAfter) := by
            intro hSafe
            have hAdminFalse : concreteAccepted.admin = false := hSafe.2.2.2.2.2.2.1
            change true = false at hAdminFalse
            cases hAdminFalse
          exact And.intro rfl
            (And.intro rfl
              (And.intro rfl
                (And.intro hRun
                  (And.intro rfl
                    (And.intro rfl hNot)))))
      LEAN
    end

    def lean_raw_sql_bypass(report)
      amount = report.dig("request", "amount")
      <<~LEAN
        #{lean_concrete_defs(report)}

        theorem concreteRawSqlBypassCaughtByTrigger :
            concreteConfig.layer5ModelEnabled = false /\\
            modelValidPass concreteConfig.layer5ModelEnabled concreteRequest = true /\\
            concreteRequest.amount = #{lean_int(amount)} /\\
            rawSqlInsert concreteConfig concreteDb concreteRequest = none /\\
            Not (0 <= concreteRequest.amount) /\\
            (forall (cfg : AppConfig) (db : DbState) (r acc : Request),
              cfg.layer6DbEnabled = true ->
              rawSqlInsert cfg db r = some acc ->
              0 <= acc.amount) := by
          have hModel : modelValidPass concreteConfig.layer5ModelEnabled
              concreteRequest = true := by
            decide
          have hRaw : rawSqlInsert concreteConfig concreteDb concreteRequest = none := by
            decide
          have hNeg : Not (0 <= concreteRequest.amount) := by
            decide
          refine And.intro rfl
            (And.intro hModel
              (And.intro rfl
                (And.intro hRaw
                  (And.intro hNeg ?_))))
          intro cfg db r acc hDbEnabled hRun
          exact raw_sql_insert_preserves_nonnegative cfg db r acc hDbEnabled hRun
      LEAN
    end

    def lean_fail_closed(report)
      explicit = report.fetch("has_explicit_spec")
      closed = report.fetch("closed_codebase")
      <<~LEAN
        def concreteHasExplicitSpec : Bool := #{lean_bool(explicit)}

        def concreteClosedCodebase : Bool := #{lean_bool(closed)}

        theorem concreteUnseenRailsAppFailClosed :
            (concreteHasExplicitSpec = false \\/ concreteClosedCodebase = false) /\\
            gateVerdict concreteHasExplicitSpec concreteClosedCodebase =
              FullstackVerdict.unknown /\\
            Not (gateVerdict concreteHasExplicitSpec concreteClosedCodebase =
              FullstackVerdict.verified) := by
          have hMissing : concreteHasExplicitSpec = false \\/
              concreteClosedCodebase = false := by
            decide
          have hGate := arbitrary_unseen_rails_app_without_spec_fails_closed
            concreteHasExplicitSpec concreteClosedCodebase hMissing
          exact And.intro hMissing (And.intro hGate.1 hGate.2)
      LEAN
    end

    def lookup(hash, key)
      return hash[key] if hash.key?(key)
      symbol = key.to_sym
      return hash[symbol] if hash.key?(symbol)
      nil
    end

    def integer_option(spec, keys, default, name)
      keys.each do |key|
        [key, key.to_sym].each do |candidate|
          next unless spec.key?(candidate)
          value = spec[candidate]
          raise ArgumentError, "#{name} must be an integer" unless Integer === value
          return value
        end
      end
      default
    end

    def boolean_option(spec, keys, default, name)
      keys.each do |key|
        [key, key.to_sym].each do |candidate|
          next unless spec.key?(candidate)
          value = spec[candidate]
          unless value == true || value == false
            raise ArgumentError, "#{name} must be a boolean"
          end
          return value
        end
      end
      default
    end
  end
end
