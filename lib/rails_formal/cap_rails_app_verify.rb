# frozen_string_literal: true
require "digest"
require "fileutils"
require "json"
require_relative "gen_audit"

module RailsFormal
  # W179 (Capability 8): bounded multi-layer Rails application verifier.
  #
  # The verifier executes a real Rails 8 ActiveRecord model, a Strong-Parameters
  # style controller pipeline, and a SQLite WAL database for a declared scope.
  # It proves an assume-guarantee composition certificate for the modeled
  # layers and emits concrete counterexamples for omitted layers. Arbitrary
  # Rails application verification, unseen applications, and whole-program
  # soundness remain explicitly unknown.
  module CapRailsAppVerify
    SCENARIOS = %w[
      full_layered_safe
      missing_auth_filter
      mass_assignment_vuln
      unmodeled_rack_middleware
    ].freeze

    UNKNOWNS = {
      "arbitrary_rails_app_verification" => "unknown",
      "unseen_rails_applications" => "unknown",
      "whole_program_soundness" => "unknown"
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
          return base_unknown(config).merge("status" => "blocked", "reason" => e.message)
        rescue StandardError => e
          return base_unknown(config).merge("status" => "unknown", "reason" => e.message)
        end
      report = build_report(config, fixture)
      certificate = GenAudit.verify(dir, "cap_rails_app_verify.lean", lean(report))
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

      amount = integer_option(spec, %w[amount], 100, "amount")
      key = integer_option(spec, %w[key request_key], 2, "key")
      max_amount = integer_option(spec, %w[max_amount model_max_amount], 1000, "max_amount")
      raise ArgumentError, "max_amount must be positive" unless max_amount.positive?
      unless amount.between?(0, max_amount)
        raise ArgumentError, "amount must be between 0 and max_amount"
      end
      raise ArgumentError, "key must be non-negative" unless key >= 0
      [amount, key, max_amount].each do |value|
        unless value.between?(SQLITE_MIN, SQLITE_MAX) && value <= SAFE_INTEGER_MAX
          raise ArgumentError, "integer out of range"
        end
      end

      raw_middleware = lookup(spec, "middleware")
      requested_middleware = nil
      unless raw_middleware.nil?
        unless Array === raw_middleware && !raw_middleware.empty? &&
               raw_middleware.all? { |item| valid_middleware_name?(item) }
          raise ArgumentError, "middleware must be a non-empty array of printable ASCII strings"
        end
        requested_middleware = raw_middleware.dup
      end

      auth = true
      auth_admin = true
      auth_role = true
      auth_filter_enabled = true
      strong_params_enabled = true
      case scenario
      when "missing_auth_filter"
        auth = false
        auth_filter_enabled = false
        auth_admin = false
        auth_role = false
      when "mass_assignment_vuln"
        strong_params_enabled = false
      end

      modeled_middleware = ["ActionDispatch::ShowExceptions"]
      middleware = modeled_middleware.dup
      if scenario == "unmodeled_rack_middleware"
        extras = requested_middleware || ["Rack::Attack"]
        middleware = (modeled_middleware + extras).uniq
        if (middleware - modeled_middleware).empty?
          middleware << "Rack::Attack"
        end
      end

      request = {
        "action" => "create_order",
        "authenticated" => auth,
        "authorized" => auth,
        "admin" => auth_admin,
        "role" => auth_role,
        "amount" => amount,
        "key" => key
      }

      {
        scenario: scenario,
        request: request,
        router_enabled: true,
        auth_filter_enabled: auth_filter_enabled,
        strong_params_enabled: strong_params_enabled,
        model_enabled: true,
        db_constraint_enabled: true,
        permit_list: ["amount", "key"],
        model_max_amount: max_amount,
        layers: %w[router auth_filter strong_params model_validation db_constraint],
        modeled_layers: %w[router auth_filter strong_params model_validation db_constraint],
        actions: ["create_order"],
        modeled_actions: ["create_order"],
        middleware: middleware,
        modeled_middleware: modeled_middleware
      }
    end

    def run_fixture(config, dir)
      require "active_record"
      require "active_support/notifications"
      require "action_controller"
      require "sqlite3"

      record_class = ensure_record_class
      record_class.max_amount_limit = config[:model_max_amount]
      db_path = File.join(dir, "cap_rails_app.sqlite3")
      cleanup_db_files([db_path])
      begin
        record_class.establish_connection(adapter: "sqlite3", database: db_path)
        journal_mode = prepare_database(record_class)
        request = config[:request]
        outcome, counts = capture_notifications do
          execute_request(record_class, request, config)
        end
        model_validation_enforced =
          if config[:model_enabled]
            probe_model_validation(record_class, config[:model_max_amount], request["key"])
          else
            false
          end
        db_probe =
          if config[:db_constraint_enabled]
            probe_db_constraint(record_class, request["key"], outcome["accepted"])
          else
            { "index_present" => false, "duplicate_blocked" => false }
          end
        record_class.connection_pool.disconnect!
        observed_rows = read_observed_rows(db_path)
        observed = observed_rows.first
        {
          "outcome" => outcome,
          "observed" => observed,
          "observed_rows" => observed_rows,
          "row_count" => observed_rows.size,
          "journal_mode" => journal_mode,
          "wal_enabled" => journal_mode == "wal",
          "notification_counts" => counts,
          "active_record_used" => counts["sql"].positive? && counts["insert"].positive?,
          "model_validation_enforced" => model_validation_enforced,
          "db_constraint_enforced" => db_probe["duplicate_blocked"] == true,
          "db_index_present" => db_probe["index_present"] == true,
          "database_file" => File.basename(db_path)
        }
      ensure
        begin
          record_class.connection_pool.disconnect!
        rescue StandardError
          nil
        end
      end
    end

    def build_report(config, fixture)
      scenario = config[:scenario]
      request = config[:request]
      outcome = fixture.fetch("outcome")
      observed = fixture["observed"]
      unmodeled_middleware = config[:middleware] - config[:modeled_middleware]
      manifest = {
        "layers" => config[:layers],
        "modeled_layers" => config[:modeled_layers],
        "actions" => config[:actions],
        "modeled_actions" => config[:modeled_actions],
        "middleware" => config[:middleware],
        "modeled_middleware" => config[:modeled_middleware]
      }
      sanitized = outcome["sanitized_params"]
      layer_checks = {
        "router" => config[:router_enabled] && outcome["routed"] == true,
        "auth_filter" =>
          config[:auth_filter_enabled] &&
            outcome["auth_checked"] == true &&
            outcome["auth_passed"] == true &&
            request["authenticated"] == true &&
            request["authorized"] == true,
        "strong_params" =>
          config[:strong_params_enabled] &&
            outcome["strong_params_applied"] == true &&
            !sanitized.nil? &&
            (!config[:permit_list].include?("admin") ? sanitized["admin"] == false : true) &&
            (!config[:permit_list].include?("role") ? sanitized["role"] == false : true),
        "model_validation" =>
          config[:model_enabled] &&
            fixture["model_validation_enforced"] == true &&
            outcome["model_passed"] == true,
        "db_constraint" =>
          config[:db_constraint_enabled] &&
            fixture["db_index_present"] == true &&
            fixture["db_constraint_enforced"] == true
      }
      layers = layer_checks.transform_values { |ok| ok ? "proved" : "failed" }
      layers["auth_filter"] = "missing" if !config[:auth_filter_enabled] && !layer_checks["auth_filter"]
      layers["strong_params"] = "missing" if !config[:strong_params_enabled] && !layer_checks["strong_params"]
      layers_checked = layer_checks.values.all?
      layers_proved = layers_checked

      bypass_reproduced =
        scenario == "missing_auth_filter" && outcome["accepted"] == true &&
        observed && request["authenticated"] == false && request["authorized"] == false &&
        outcome["auth_bypassed"] == true && fixture["wal_enabled"] == true &&
        fixture["active_record_used"] == true
      privilege_escalation_reproduced =
        scenario == "mass_assignment_vuln" && outcome["accepted"] == true &&
        observed && request["admin"] == true && observed["admin"] == true &&
        request["role"] == true && observed["role"] == true &&
        fixture["wal_enabled"] == true && fixture["active_record_used"] == true
      full_layered_safe =
        scenario == "full_layered_safe" && outcome["accepted"] == true &&
        observed && observed["admin"] == false && observed["role"] == false &&
        observed["amount"] == request["amount"] && observed["key"] == request["key"] &&
        outcome["unpermitted_params_dropped"] == true &&
        layers_proved && fixture["wal_enabled"] == true &&
        fixture["active_record_used"] == true
      unmodeled_fail_closed =
        scenario == "unmodeled_rack_middleware" && !unmodeled_middleware.empty?

      initial_status =
        if full_layered_safe
          "checked_proved"
        elsif bypass_reproduced || privilege_escalation_reproduced
          "refuted"
        else
          "unknown"
        end
      whole_app_status =
        if full_layered_safe
          "bounded_layered_verified"
        elsif bypass_reproduced || privilege_escalation_reproduced
          "bounded_counterexample_refuted"
        elsif unmodeled_fail_closed
          "partial_or_unknown"
        else
          "unknown"
        end

      base = {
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
        "wal_enabled" => fixture.fetch("wal_enabled"),
        "active_record_used" => fixture.fetch("active_record_used"),
        "notification_counts" => fixture.fetch("notification_counts"),
        "sql_text_stored" => false,
        "request" => request,
        "config" => {
          "router_enabled" => config[:router_enabled],
          "auth_filter_enabled" => config[:auth_filter_enabled],
          "strong_params_enabled" => config[:strong_params_enabled],
          "model_enabled" => config[:model_enabled],
          "db_constraint_enabled" => config[:db_constraint_enabled],
          "permit_list" => config[:permit_list],
          "model_max_amount" => config[:model_max_amount]
        },
        "declared_scope" => {
          "max_amount" => config[:model_max_amount],
          "permit_list" => config[:permit_list],
          "layers" => config[:layers],
          "modeled_layers" => config[:modeled_layers],
          "actions" => config[:actions],
          "modeled_actions" => config[:modeled_actions],
          "middleware" => config[:middleware],
          "modeled_middleware" => config[:modeled_middleware]
        },
        "manifest" => manifest,
        "unmodeled_middleware" => unmodeled_middleware,
        "fail_closed" => unmodeled_fail_closed,
        "fail_closed_reason" => unmodeled_fail_closed ? "unmodeled_middleware" : nil,
        "layers" => layers,
        "layer_details" => config[:layers].each_with_object({}) do |layer, details|
          details[layer] = {
            "enabled" => layer_enabled?(config, layer),
            "checked" => layer_checks[layer] == true,
            "status" => layer_checks[layer] == true ? "proved" : layers[layer]
          }
        end,
        "layers_checked" => layers_checked,
        "layers_proved" => layers_proved,
        "whole_app_status" => whole_app_status,
        "routed" => outcome["routed"] == true,
        "auth_checked" => outcome["auth_checked"] == true,
        "auth_bypassed" => outcome["auth_bypassed"] == true,
        "auth_passed" => outcome["auth_passed"] == true,
        "strong_params_applied" => outcome["strong_params_applied"] == true,
        "unpermitted_params_dropped" => outcome["unpermitted_params_dropped"] == true,
        "sanitized_params" => sanitized,
        "accepted" => outcome["accepted"] == true,
        "rejected_reason" => outcome["rejected_reason"],
        "persisted" => !observed.nil?,
        "observed" => observed,
        "observed_rows" => fixture.fetch("observed_rows"),
        "row_count" => fixture.fetch("row_count"),
        "model_validation_enforced" => fixture.fetch("model_validation_enforced"),
        "db_constraint_enforced" => fixture.fetch("db_constraint_enforced"),
        "db_index_present" => fixture.fetch("db_index_present"),
        "bypass_reproduced" => bypass_reproduced,
        "privilege_escalation_reproduced" => privilege_escalation_reproduced,
        "counterexample_reproduced" => bypass_reproduced || privilege_escalation_reproduced
      }
      base.merge(UNKNOWNS).merge("unknowns" => UNKNOWNS.dup)
    end

    def apply_certificate_status!(report, certificate)
      initial = report.fetch("model_status")
      if initial == "checked_proved" || initial == "refuted"
        report["status"] =
          if certificate["status"] == "proved"
            initial
          elsif certificate["status"] == "blocked"
            "blocked"
          else
            "unknown"
          end
      elsif report["scenario"] == "unmodeled_rack_middleware"
        report["status"] = "unknown"
      else
        report["status"] =
          certificate["status"] == "blocked" ? "blocked" : "unknown"
      end
      report["checked"] = report["status"] == "checked_proved"
      report["refuted"] = report["status"] == "refuted"
    end

    def lean(report)
      raise ArgumentError, "report must be an object" unless Hash === report
      scenario = report.fetch("scenario")
      body =
        case scenario
        when "full_layered_safe"
          lean_full_layered_safe(report)
        when "missing_auth_filter"
          lean_missing_auth_filter(report)
        when "mass_assignment_vuln"
          lean_mass_assignment_vuln(report)
        when "unmodeled_rack_middleware"
          lean_unmodeled_rack_middleware(report)
        else
          raise ArgumentError, "unsupported scenario"
        end
      "#{base_lean}\nopen CapRailsAppVerify\n\n#{body}"
    end

    def valid_middleware_name?(value)
      String === value && !value.empty? && value.ascii_only? &&
        value.match?(/\A[\x20-\x7E]+\z/) && !value.include?("\"")
    end

    def base_unknown(config)
      {
        "scenario" => config[:scenario],
        "status" => "unknown",
        "model_status" => "unknown",
        "request" => config[:request],
        "config" => {
          "router_enabled" => config[:router_enabled],
          "auth_filter_enabled" => config[:auth_filter_enabled],
          "strong_params_enabled" => config[:strong_params_enabled],
          "model_enabled" => config[:model_enabled],
          "db_constraint_enabled" => config[:db_constraint_enabled],
          "permit_list" => config[:permit_list],
          "model_max_amount" => config[:model_max_amount]
        },
        "certificate" => { "status" => "unknown" }
      }.merge(UNKNOWNS).merge("unknowns" => UNKNOWNS.dup)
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

    def ensure_record_class
      unless CapRailsAppVerify.const_defined?(:OrderRecord, false)
        klass = Class.new(ActiveRecord::Base) do
          self.table_name = "cap_orders"
          class_attribute :max_amount_limit, default: 1000
          validates :amount, numericality: { only_integer: true, greater_than_or_equal_to: 0 }
          validates :request_key, numericality: { only_integer: true, greater_than_or_equal_to: 0 }
          validate :amount_within_contract

          def amount_within_contract
            limit = self.class.max_amount_limit
            return if amount.is_a?(Integer) && amount >= 0 && amount <= limit
            errors.add(:amount, "outside contract range")
          end
        end
        CapRailsAppVerify.const_set(:OrderRecord, klass)
      end
      CapRailsAppVerify.const_get(:OrderRecord, false)
    end

    def cleanup_db_files(paths)
      paths.each do |path|
        [path, "#{path}-wal", "#{path}-shm", "#{path}-journal"].each do |file|
          File.delete(file) if File.file?(file)
        end
      end
    end

    def prepare_database(record_class)
      connection = record_class.connection
      connection.execute("PRAGMA journal_mode = WAL")
      connection.execute("PRAGMA synchronous = NORMAL")
      connection.create_table(:cap_orders, force: true) do |table|
        table.integer :amount, null: false
        table.boolean :admin, null: false, default: false
        table.boolean :role, null: false, default: false
        table.integer :request_key, null: false
      end
      connection.add_index(:cap_orders, :request_key,
                           unique: true, name: "index_cap_orders_request_key")
      record_class.reset_column_information
      connection.select_value("PRAGMA journal_mode").to_s.downcase
    end

    def capture_notifications
      counts = { "sql" => 0, "insert" => 0, "select" => 0, "transaction" => 0 }
      callback = proc do |name, _start, _finish, _id, payload|
        case name
        when "sql.active_record"
          counts["sql"] += 1
          sql = payload[:sql].to_s
          counts["insert"] += 1 if sql.match?(/\A\s*INSERT\s+INTO\s+"cap_orders"/i)
          counts["select"] += 1 if sql.match?(/\A\s*SELECT\b/i)
        when "transaction.active_record"
          outcome = payload[:outcome].to_s
          counts["transaction"] += 1 if outcome == "commit" || outcome == "rollback"
        end
      end
      matcher = /\Asql\.active_record\z|\Atransaction\.active_record\z/
      outcome = nil
      ActiveSupport::Notifications.subscribed(callback, matcher) { outcome = yield }
      [outcome, counts]
    end

    def execute_request(record_class, request, config)
      result = {
        "routed" => false,
        "auth_checked" => config[:auth_filter_enabled],
        "auth_bypassed" => !config[:auth_filter_enabled],
        "auth_passed" => false,
        "strong_params_applied" => config[:strong_params_enabled],
        "unpermitted_params_dropped" => false,
        "model_passed" => false,
        "accepted" => false,
        "rejected_reason" => nil,
        "sanitized_params" => nil
      }
      unless config[:router_enabled] && request["action"] == "create_order"
        return result.merge("rejected_reason" => "router")
      end
      result["routed"] = true

      if config[:auth_filter_enabled]
        unless request["authenticated"] == true && request["authorized"] == true
          return result.merge("rejected_reason" => "auth_filter")
        end
      end
      result["auth_passed"] = true

      raw_params = ActionController::Parameters.new(
        "order" => {
          "amount" => request["amount"],
          "admin" => request["admin"],
          "role" => request["role"],
          "request_key" => request["key"]
        }
      )
      permitted =
        if config[:strong_params_enabled]
          permit_names = config[:permit_list].map do |name|
            name == "key" ? :request_key : name.to_sym
          end
          raw_params.require(:order).permit(*permit_names)
        else
          raw_params.require(:order).permit!
        end
      allowed = permitted.to_h
      sanitized = {
        "amount" => allowed["amount"],
        "admin" => allowed["admin"] == true,
        "role" => allowed["role"] == true,
        "key" => allowed["request_key"]
      }
      dropped =
        (request["admin"] == true && sanitized["admin"] == false) ||
        (request["role"] == true && sanitized["role"] == false)
      result["sanitized_params"] = sanitized
      result["unpermitted_params_dropped"] = dropped

      record = record_class.new(
        amount: sanitized["amount"],
        admin: sanitized["admin"],
        role: sanitized["role"],
        request_key: sanitized["key"]
      )
      if config[:model_enabled] && !record.valid?
        return result.merge(
          "rejected_reason" => "model_validation",
          "validation_errors" => record.errors.full_messages
        )
      end
      result["model_passed"] = true
      record_class.transaction do
        record.save!(validate: config[:model_enabled])
      end
      result.merge(
        "accepted" => true,
        "record_id" => record.id,
        "persisted_attributes" => {
          "amount" => record.amount,
          "admin" => record.admin == true,
          "role" => record.role == true,
          "key" => record.request_key
        }
      )
    end

    def probe_model_validation(record_class, max_amount, key)
      invalid = record_class.new(
        amount: max_amount + 1,
        admin: false,
        role: false,
        request_key: key + 1_000_000
      )
      !invalid.valid? && invalid.errors[:amount].any?
    end

    def probe_db_constraint(record_class, request_key, accepted)
      connection = record_class.connection
      index_present = connection.select_value(
        "SELECT COUNT(*) FROM pragma_index_list('cap_orders') WHERE name = 'index_cap_orders_request_key'"
      ).to_i == 1
      blocked = false
      if index_present && accepted
        begin
          record_class.transaction(requires_new: true) do
            record_class.create!(
              amount: 1,
              admin: false,
              role: false,
              request_key: request_key
            )
          end
        rescue ActiveRecord::RecordNotUnique
          blocked = true
        end
      end
      { "index_present" => index_present, "duplicate_blocked" => blocked }
    end

    def read_observed_rows(path)
      db = SQLite3::Database.new(path)
      db.busy_timeout = 5000
      rows = db.execute("SELECT amount, admin, role, request_key FROM cap_orders ORDER BY id")
      rows.map do |amount, admin, role, key|
        {
          "amount" => amount,
          "admin" => admin == 1 || admin == true,
          "role" => role == 1 || role == true,
          "key" => key
        }
      end
    ensure
      db&.close
    end

    def layer_enabled?(config, layer)
      case layer
      when "router" then config[:router_enabled]
      when "auth_filter" then config[:auth_filter_enabled]
      when "strong_params" then config[:strong_params_enabled]
      when "model", "model_validation" then config[:model_enabled]
      when "db_constraint" then config[:db_constraint_enabled]
      else false
      end
    end

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/CapRailsAppVerify.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def lean_string(value)
      raise ArgumentError, "expected string" unless String === value && value.ascii_only?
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

    def lean_bool(value)
      raise ArgumentError, "expected boolean" unless value == true || value == false
      value ? "true" : "false"
    end

    def lean_int(value)
      raise ArgumentError, "expected integer" unless Integer === value
      "(#{value} : Int)"
    end

    def lean_nat(value)
      raise ArgumentError, "expected non-negative integer" unless Integer === value && value >= 0
      "(#{value} : Nat)"
    end

    def lean_action(value)
      case value
      when "create_order", "createOrder" then "Action.createOrder"
      when "grant_admin", "grantAdmin" then "Action.grantAdmin"
      when "unknown" then "Action.unknown"
      else raise ArgumentError, "unsupported action"
      end
    end

    def lean_request(request)
      raise ArgumentError, "request must be an object" unless Hash === request
      "{ action := #{lean_action(request.fetch("action"))}, " \
        "authenticated := #{lean_bool(request.fetch("authenticated"))}, " \
        "authorized := #{lean_bool(request.fetch("authorized"))}, " \
        "admin := #{lean_bool(request.fetch("admin"))}, " \
        "role := #{lean_bool(request.fetch("role"))}, " \
        "amount := #{lean_int(request.fetch("amount"))}, " \
        "key := #{lean_nat(request.fetch("key"))} }"
    end

    def lean_config(report)
      config = report.fetch("config")
      "{ routerEnabled := #{lean_bool(config.fetch("router_enabled"))}, " \
        "authFilterEnabled := #{lean_bool(config.fetch("auth_filter_enabled"))}, " \
        "strongParamsEnabled := #{lean_bool(config.fetch("strong_params_enabled"))}, " \
        "modelEnabled := #{lean_bool(config.fetch("model_enabled"))}, " \
        "dbConstraintEnabled := #{lean_bool(config.fetch("db_constraint_enabled"))}, " \
        "permitList := #{lean_string_list(config.fetch("permit_list"))}, " \
        "modelMaxAmount := #{lean_int(config.fetch("model_max_amount"))} }"
    end

    def lean_contract(report)
      scope = report.fetch("declared_scope")
      "{ maxAmount := #{lean_int(scope.fetch("max_amount"))}, " \
        "permittedParams := #{lean_string_list(scope.fetch("permit_list"))} }"
    end

    def lean_observed_accepted(report)
      request = report.fetch("request")
      observed = report.fetch("observed")
      raise ArgumentError, "missing observed row" unless Hash === observed
      "{ action := #{lean_action(request.fetch("action"))}, " \
        "authenticated := #{lean_bool(request.fetch("authenticated"))}, " \
        "authorized := #{lean_bool(request.fetch("authorized"))}, " \
        "admin := #{lean_bool(observed.fetch("admin"))}, " \
        "role := #{lean_bool(observed.fetch("role"))}, " \
        "amount := #{lean_int(observed.fetch("amount"))}, " \
        "key := #{lean_nat(observed.fetch("key"))} }"
    end

    def lean_full_layered_safe(report)
      <<~LEAN
        def concreteConfig : PipelineConfig := #{lean_config(report)}
        def concreteContract : Contract := #{lean_contract(report)}
        def concreteRequest : Request := #{lean_request(report.fetch("request"))}
        def concreteAccepted : Request := #{lean_observed_accepted(report)}

        theorem concreteAssumeGuarantee :
            assumeGuaranteeContract concreteConfig concreteContract := by
          unfold assumeGuaranteeContract
          decide

        theorem concreteLayeredSafe :
            runPipeline concreteConfig emptyDb concreteRequest = some concreteAccepted /\\
            concreteAccepted.action = Action.createOrder /\\
            concreteAccepted.authenticated = true /\\
            concreteAccepted.authorized = true /\\
            concreteAccepted.admin = false /\\
            concreteAccepted.role = false /\\
            0 <= concreteAccepted.amount /\\
            concreteAccepted.amount <= concreteContract.maxAmount /\\
            uniqueKey emptyDb concreteAccepted.key = true := by
          have hAcc : runPipeline concreteConfig emptyDb concreteRequest = some concreteAccepted := by decide
          have hContract : assumeGuaranteeContract concreteConfig concreteContract := concreteAssumeGuarantee
          have hInv := assume_guarantee_layer_composition_sound concreteConfig concreteContract emptyDb concreteRequest concreteAccepted hContract hAcc
          exact And.intro hAcc hInv
      LEAN
    end

    def lean_missing_auth_filter(report)
      <<~LEAN
        def concreteConfig : PipelineConfig := #{lean_config(report)}
        def concreteRequest : Request := #{lean_request(report.fetch("request"))}
        def concreteAccepted : Request := #{lean_observed_accepted(report)}

        theorem concreteMissingAuthBypass :
            concreteConfig.authFilterEnabled = false /\\
            concreteRequest.authenticated = false /\\
            concreteRequest.authorized = false /\\
            runPipeline concreteConfig emptyDb concreteRequest = some concreteAccepted /\\
            concreteAccepted.authenticated = false /\\
            Not (concreteAccepted.authenticated = true) := by decide
      LEAN
    end

    def lean_mass_assignment_vuln(report)
      <<~LEAN
        def concreteConfig : PipelineConfig := #{lean_config(report)}
        def concreteRequest : Request := #{lean_request(report.fetch("request"))}
        def concreteAccepted : Request := #{lean_observed_accepted(report)}

        theorem concreteMassAssignmentEscalation :
            concreteConfig.strongParamsEnabled = false /\\
            concreteRequest.admin = true /\\
            runPipeline concreteConfig emptyDb concreteRequest = some concreteAccepted /\\
            concreteAccepted.admin = true /\\
            concreteAccepted.role = true := by decide
      LEAN
    end

    def lean_unmodeled_rack_middleware(report)
      manifest = report.fetch("manifest")
      <<~LEAN
        def concreteManifest : AppManifest :=
          { layers := #{lean_string_list(manifest.fetch("layers"))},
            modeledLayers := #{lean_string_list(manifest.fetch("modeled_layers"))},
            actions := #{lean_string_list(manifest.fetch("actions"))},
            modeledActions := #{lean_string_list(manifest.fetch("modeled_actions"))},
            middleware := #{lean_string_list(manifest.fetch("middleware"))},
            modeledMiddleware := #{lean_string_list(manifest.fetch("modeled_middleware"))} }

        theorem concreteUnmodeledMiddlewareFailClosed :
            hasUnmodeledLayer concreteManifest = true /\\
            appVerdict concreteManifest = Verdict.partialOrUnknown /\\
            Not (appVerdict concreteManifest = Verdict.fullyProved) := by
          have h : hasUnmodeledLayer concreteManifest = true := by decide
          have hV := partial_coverage_never_claims_full_app_proved concreteManifest h
          exact And.intro h (And.intro hV.1 hV.2)
      LEAN
    end
  end
end
