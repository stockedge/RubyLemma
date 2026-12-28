# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require_relative "gen_audit"

module RailsFormal
  # W186: restricted modeling of raw SQL and SQLite CREATE TRIGGER invariants.
  #
  # Five live scenarios run against SQLite3 2.6.0 (WAL mode) through Rails 8
  # ActiveRecord (ActiveRecord::Base.connection.execute):
  #
  #   a. BEFORE INSERT RAISE(ABORT) guard catches raw SQL bypassing Rails.
  #   b. AFTER INSERT append-only audit log preserves count and ID bijection.
  #   c. AFTER UPDATE bounded acyclic cascade synchronizes the mirrors table.
  #   d. Cyclic recursive trigger graph hits SQLite trigger recursion limits.
  #   e. Custom SQL UDF / extension model fails closed as "unknown".
  #
  # Each run cross-checks a generated Lean certificate with GenAudit.verify.
  # Turing-complete arbitrary triggers, SQLite C engine internals, and
  # arbitrary SQL equivalence are always reported as "unknown".
  module OpenSqlTriggers
    ALWAYS_UNKNOWN = {
      "turing_complete_sql_triggers" => "unknown",
      "sqlite_c_engine_internals" => "unknown",
      "arbitrary_sql_equivalence" => "unknown"
    }.freeze

    SCENARIOS = %w[
      before_insert_raw_sql_bypass_guard
      after_insert_audit_log_bijection
      bounded_cascade_update
      cyclic_recursive_trigger_refuted
      unmodeled_sql_udf
    ].freeze

    LEAN_THEOREMS = %w[
      before_insert_abort_trigger_enforces_invariant
      after_insert_audit_trigger_preserves_log_bijection
      bounded_cascade_trigger_terminates
      cyclic_trigger_graph_nontermination_witness
      raw_sql_bypass_caught_by_db_trigger
      unmodeled_sql_extension_or_udf_fails_closed
    ].freeze

    CONCRETE_THEOREMS = {
      "before_insert_raw_sql_bypass_guard" => "concreteRawSqlBypassCaught",
      "after_insert_audit_log_bijection" => "concreteAuditBijectionPreserved",
      "bounded_cascade_update" => "concreteBoundedCascadeSyncs",
      "cyclic_recursive_trigger_refuted" => "concreteCyclicTriggerNontermination",
      "unmodeled_sql_udf" => "concreteUnmodeledUdfFailsClosed"
    }.freeze

    FORBIDDEN_CERTIFICATE_TOKENS = /\b(sorry|admit|native_decide|unsafe|implemented_by|extern)\b/.freeze

    module_function

    def analyze(spec, output_dir = nil, repo_root: nil, **options)
      output_dir ||= options[:output_dir]
      dir = output_dir || Dir.mktmpdir("open_sql_triggers_")
      FileUtils.mkdir_p(dir)
      document = parse_spec(spec)
      unless document.is_a?(Hash)
        return unknown_document("spec_must_be_a_json_object", dir)
      end

      scenario = fetch_any(document, "scenario")
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        return unknown_document("unsupported_scenario", dir, scenario: scenario)
      end

      fixture =
        begin
          run_live_scenario(scenario, document, dir)
        rescue LoadError => error
          return blocked_document(scenario, dir, "dependency_missing: #{error.message}")
        rescue StandardError => error
          return unknown_document(
            "live_scenario_failed: #{error.class}: #{error.message}",
            dir,
            scenario: scenario
          )
        end

      initial_status = fixture.delete("initial_status")
      result = build_result(scenario, initial_status, fixture, dir, document)

      certificate =
        begin
          generate_certificate(scenario, result, dir)
        rescue StandardError => error
          {
            "status" => "unknown",
            "reason" => "certificate_generation_failed: #{error.class}: #{error.message}"
          }
        end

      result["certificate"] = certificate
      apply_certificate_status!(result, certificate)
      result
    rescue JSON::ParserError, SystemCallError, KeyError, TypeError, ArgumentError => error
      unknown_document("#{error.class}: #{error.message}", output_dir)
    rescue StandardError => error
      unknown_document("internal_failure: #{error.class}: #{error.message}", output_dir)
    end

    def run(spec, output_dir = nil, repo_root: nil, **options)
      analyze(spec, output_dir, repo_root: repo_root, **options)
    end

    def verify(spec, output_dir = nil, repo_root: nil, **options)
      analyze(spec, output_dir, repo_root: repo_root, **options)
    end

    def unknown_document(reason, output_dir = nil, scenario: nil)
      document = {
        "scenario" => scenario,
        "status" => "unknown",
        "model_status" => "unknown",
        "checked" => false,
        "refuted" => false,
        "fail_closed" => true,
        "reason" => reason,
        "runtime" => runtime_info_basic,
        "certificate" => { "status" => "unknown", "reason" => reason },
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "lean_theorems" => LEAN_THEOREMS.dup
      }
      document["output_dir"] = File.expand_path(output_dir) if output_dir
      document.merge(ALWAYS_UNKNOWN)
    end

    def blocked_document(scenario, output_dir, reason)
      unknown_document(reason, output_dir, scenario: scenario).merge("status" => "blocked")
    end

    def runtime_info_basic
      {
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "ruby_platform" => RUBY_PLATFORM,
        "cruby_3_4_13" => RUBY_ENGINE == "ruby" && RUBY_VERSION == "3.4.13"
      }
    end

    def parse_spec(spec)
      return spec unless spec.is_a?(String)

      text = File.file?(spec) ? File.read(spec, encoding: "UTF-8") : spec
      JSON.parse(text)
    end

    def fetch_any(hash, *keys)
      keys.each do |key|
        return hash[key] if hash.key?(key)

        symbol = key.to_sym
        return hash[symbol] if hash.key?(symbol)
      end
      nil
    end

    def integer_option(document, keys, default, name)
      keys.each do |key|
        [key, key.to_sym].each do |candidate|
          next unless document.key?(candidate)

          value = document[candidate]
          raise ArgumentError, "#{name} must be an integer" unless Integer === value
          return value
        end
      end
      default
    end

    def run_live_scenario(scenario, document, dir)
      case scenario
      when "before_insert_raw_sql_bypass_guard"
        scenario_before_insert_raw_sql_bypass_guard(document, dir)
      when "after_insert_audit_log_bijection"
        scenario_after_insert_audit_log_bijection(document, dir)
      when "bounded_cascade_update"
        scenario_bounded_cascade_update(document, dir)
      when "cyclic_recursive_trigger_refuted"
        scenario_cyclic_recursive_trigger_refuted(document, dir)
      when "unmodeled_sql_udf"
        scenario_unmodeled_sql_udf(document, dir)
      else
        raise ArgumentError, "unsupported_scenario"
      end
    end

    def with_database(scenario, dir)
      require "active_record"
      require "sqlite3"

      db_path = File.join(dir, "#{scenario}.sqlite3")
      cleanup_db_files(db_path)
      ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: db_path)
      connection = ActiveRecord::Base.connection
      connection.execute("PRAGMA journal_mode = WAL")
      connection.execute("PRAGMA synchronous = NORMAL")
      connection.execute("PRAGMA foreign_keys = ON")
      journal_mode = connection.select_value("PRAGMA journal_mode").to_s.downcase
      common = {
        "database_file" => File.basename(db_path),
        "journal_mode" => journal_mode,
        "wal_enabled" => journal_mode == "wal",
        "active_record_used" => true,
        "runtime" => "activerecord",
        "active_record_version" => ActiveRecord::VERSION::STRING,
        "sqlite3_version" => SQLite3::VERSION,
        "sqlite_library_version" => SQLite3::SQLITE_VERSION,
        "sql_executor" => "ActiveRecord::Base.connection.execute"
      }.merge(runtime_info_basic)
      yield connection, common
    ensure
      begin
        ActiveRecord::Base.connection_pool.disconnect!
      rescue StandardError
        nil
      end
    end

    def cleanup_db_files(path)
      [path, "#{path}-wal", "#{path}-shm", "#{path}-journal"].each do |file|
        File.delete(file) if File.file?(file)
      end
    end

    def create_base_tables(connection)
      connection.execute(<<~SQL.strip)
        CREATE TABLE accounts (
          id INTEGER PRIMARY KEY,
          name TEXT NOT NULL,
          balance INTEGER NOT NULL
        )
      SQL
      connection.execute(<<~SQL.strip)
        CREATE TABLE audit_log (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          account_id INTEGER NOT NULL,
          balance INTEGER NOT NULL
        )
      SQL
      connection.execute(<<~SQL.strip)
        CREATE TABLE mirrors (
          account_id INTEGER PRIMARY KEY,
          balance INTEGER NOT NULL
        )
      SQL
    end

    def create_before_insert_balance_trigger(connection)
      connection.execute(<<~SQL.strip)
        CREATE TRIGGER accounts_before_insert_balance
        BEFORE INSERT ON accounts
        FOR EACH ROW
        WHEN NEW.balance < 0
        BEGIN
          SELECT RAISE(ABORT, 'negative_balance');
        END
      SQL
    end

    def create_after_insert_audit_trigger(connection)
      connection.execute(<<~SQL.strip)
        CREATE TRIGGER accounts_after_insert_audit
        AFTER INSERT ON accounts
        FOR EACH ROW
        BEGIN
          INSERT INTO audit_log (account_id, balance) VALUES (NEW.id, NEW.balance);
        END
      SQL
    end

    def create_mirror_insert_trigger(connection)
      connection.execute(<<~SQL.strip)
        CREATE TRIGGER accounts_after_insert_mirror
        AFTER INSERT ON accounts
        FOR EACH ROW
        BEGIN
          INSERT INTO mirrors (account_id, balance)
          VALUES (NEW.id, NEW.balance)
          ON CONFLICT(account_id) DO UPDATE SET balance = excluded.balance;
        END
      SQL
    end

    def create_mirror_update_trigger(connection)
      connection.execute(<<~SQL.strip)
        CREATE TRIGGER accounts_after_update_mirror
        AFTER UPDATE OF balance ON accounts
        FOR EACH ROW
        BEGIN
          INSERT INTO mirrors (account_id, balance)
          VALUES (NEW.id, NEW.balance)
          ON CONFLICT(account_id) DO UPDATE SET balance = excluded.balance;
        END
      SQL
    end

    def trigger_names(connection, table)
      connection.select_values(
        "SELECT name FROM sqlite_master WHERE type = 'trigger' AND tbl_name = '#{table}' ORDER BY name"
      ).map(&:to_s)
    end

    def accounts_rows(connection)
      connection.select_rows(
        "SELECT id, name, balance FROM accounts ORDER BY id"
      ).map do |id, name, balance|
        { "id" => id.to_i, "name" => name.to_s, "balance" => balance.to_i }
      end
    end

    def account_balance_pairs(connection)
      connection.select_rows(
        "SELECT id, balance FROM accounts ORDER BY id"
      ).map { |id, balance| [id.to_i, balance.to_i] }
    end

    def audit_balance_pairs(connection)
      connection.select_rows(
        "SELECT account_id, balance FROM audit_log ORDER BY id"
      ).map { |id, balance| [id.to_i, balance.to_i] }
    end

    def mirror_pairs(connection)
      connection.select_rows(
        "SELECT account_id, balance FROM mirrors ORDER BY account_id"
      ).map { |id, balance| [id.to_i, balance.to_i] }
    end

    def scenario_before_insert_raw_sql_bypass_guard(document, dir)
      negative_balance = integer_option(
        document, %w[negative_balance raw_negative_balance], -25, "negative_balance"
      )
      valid_balance = integer_option(document, %w[valid_balance], 75, "valid_balance")
      raise ArgumentError, "negative_balance must be negative" unless negative_balance < 0
      raise ArgumentError, "valid_balance must be non-negative" unless valid_balance >= 0

      with_database("before_insert_raw_sql_bypass_guard", dir) do |connection, common|
        create_base_tables(connection)
        create_before_insert_balance_trigger(connection)
        triggers = trigger_names(connection, "accounts")
        trigger_present = triggers.include?("accounts_before_insert_balance")

        rejected = false
        error_class = nil
        cause_class = nil
        error_message = nil
        begin
          connection.execute(
            "INSERT INTO accounts (id, name, balance) VALUES (1, 'raw_negative', #{negative_balance})"
          )
        rescue ActiveRecord::StatementInvalid, SQLite3::Exception => error
          rejected = true
          error_class = error.class.name
          cause = error.respond_to?(:cause) ? error.cause : nil
          cause_class = cause ? cause.class.name : nil
          error_message = error.message.to_s
        end

        rows_after_rejected = accounts_rows(connection)
        rejected_left_empty = rows_after_rejected.empty?
        rejected_error_matched = rejected && error_message.to_s.match?(/negative_balance/i)
        raw_insert_rejected = rejected && rejected_error_matched && rejected_left_empty

        valid_accepted = false
        begin
          connection.execute(
            "INSERT INTO accounts (id, name, balance) VALUES (1, 'raw_valid', #{valid_balance})"
          )
          valid_accepted = true
        rescue ActiveRecord::StatementInvalid, SQLite3::Exception
          valid_accepted = false
        end

        observed_accounts = accounts_rows(connection)
        invariant_preserved =
          observed_accounts.length == 1 &&
          observed_accounts.first["id"] == 1 &&
          observed_accounts.first["balance"] == valid_balance &&
          observed_accounts.all? { |row| row["balance"] >= 0 }

        initial_status =
          if common["wal_enabled"] && trigger_present && raw_insert_rejected &&
             valid_accepted && invariant_preserved
            "checked_proved"
          else
            "unknown"
          end

        {
          "initial_status" => initial_status,
          "raw_sql_bypass" => true,
          "bypass_app_validation" => true,
          "trigger_present" => trigger_present,
          "trigger_names" => triggers,
          "negative_balance" => negative_balance,
          "valid_balance" => valid_balance,
          "rejected" => rejected,
          "rejected_error_class" => error_class,
          "rejected_cause_class" => cause_class,
          "rejected_message" => error_message,
          "rejected_left_accounts_empty" => rejected_left_empty,
          "raw_sql_insert_rejected" => raw_insert_rejected,
          "valid_insert_accepted" => valid_accepted,
          "accounts_after_rejected" => rows_after_rejected.length,
          "observed_accounts" => observed_accounts,
          "invariant_preserved" => invariant_preserved,
          "non_negative_invariant" => invariant_preserved,
          "reason" => (initial_status == "checked_proved" ? nil : "scenario_conditions_not_met")
        }.merge(common)
      end
    end

    def scenario_after_insert_audit_log_bijection(document, dir)
      with_database("after_insert_audit_log_bijection", dir) do |connection, common|
        create_base_tables(connection)
        create_before_insert_balance_trigger(connection)
        create_after_insert_audit_trigger(connection)
        triggers = trigger_names(connection, "accounts")
        triggers_present =
          triggers.include?("accounts_before_insert_balance") &&
          triggers.include?("accounts_after_insert_audit")

        initial_pairs = [[1, 10], [2, 20], [3, 30]]
        initial_pairs.each do |id, balance|
          connection.execute(
            "INSERT INTO accounts (id, name, balance) VALUES (#{id}, 'acct_#{id}', #{balance})"
          )
        end

        accounts_initial = account_balance_pairs(connection)
        audit_initial = audit_balance_pairs(connection)
        bijection_initial =
          accounts_initial.length == initial_pairs.length &&
          accounts_initial.length == audit_initial.length &&
          accounts_initial == audit_initial

        accounts_before_abort = connection.select_value("SELECT COUNT(*) FROM accounts").to_i
        audit_before_abort = connection.select_value("SELECT COUNT(*) FROM audit_log").to_i
        abort_rejected = false
        abort_error_class = nil
        begin
          connection.execute(
            "INSERT INTO accounts (id, name, balance) VALUES (4, 'aborted', -5)"
          )
        rescue ActiveRecord::StatementInvalid, SQLite3::Exception => error
          abort_rejected = true
          abort_error_class = error.class.name
        end
        accounts_after_abort = connection.select_value("SELECT COUNT(*) FROM accounts").to_i
        audit_after_abort = connection.select_value("SELECT COUNT(*) FROM audit_log").to_i
        aborted_no_audit =
          abort_rejected &&
          accounts_after_abort == accounts_before_abort &&
          audit_after_abort == audit_before_abort &&
          !account_balance_pairs(connection).any? { |id, _| id == 4 } &&
          !audit_balance_pairs(connection).any? { |id, _| id == 4 }

        connection.execute(
          "INSERT INTO accounts (id, name, balance) VALUES (4, 'acct_4', 0)"
        )
        accounts_final = account_balance_pairs(connection)
        audit_final = audit_balance_pairs(connection)
        bijection_final =
          accounts_final.length == 4 &&
          audit_final.length == 4 &&
          accounts_final.length == audit_final.length &&
          accounts_final == audit_final

        initial_status =
          if common["wal_enabled"] && triggers_present && bijection_initial &&
             aborted_no_audit && bijection_final
            "checked_proved"
          else
            "unknown"
          end

        {
          "initial_status" => initial_status,
          "triggers_present" => triggers_present,
          "trigger_names" => triggers,
          "bijection" => bijection_final,
          "bijection_initial" => bijection_initial,
          "bijection_final" => bijection_final,
          "account_count" => accounts_final.length,
          "audit_count" => audit_final.length,
          "account_ids" => accounts_final.map(&:first),
          "audit_account_ids" => audit_final.map(&:first),
          "ids_match" => accounts_final.map(&:first) == audit_final.map(&:first),
          "balances_match" => accounts_final.map(&:last) == audit_final.map(&:last),
          "accounts_after_abort" => accounts_after_abort,
          "audit_log_after_abort" => audit_after_abort,
          "aborted_insert_rejected" => abort_rejected,
          "aborted_error_class" => abort_error_class,
          "aborted_insert_left_no_audit_row" => aborted_no_audit,
          "observed_accounts" => accounts_final,
          "observed_audit_log" => audit_final,
          "reason" => (initial_status == "checked_proved" ? nil : "scenario_conditions_not_met")
        }.merge(common)
      end
    end

    def scenario_bounded_cascade_update(document, dir)
      initial_balance = integer_option(
        document, %w[initial_balance], 100, "initial_balance"
      )
      updated_balance = integer_option(
        document, %w[updated_balance], 250, "updated_balance"
      )
      if initial_balance < 0 || updated_balance < 0
        raise ArgumentError, "cascade balances must be non-negative"
      end

      with_database("bounded_cascade_update", dir) do |connection, common|
        create_base_tables(connection)
        create_before_insert_balance_trigger(connection)
        create_mirror_insert_trigger(connection)
        create_mirror_update_trigger(connection)
        account_triggers = trigger_names(connection, "accounts")
        mirror_triggers = trigger_names(connection, "mirrors")
        triggers_present =
          account_triggers.include?("accounts_after_insert_mirror") &&
          account_triggers.include?("accounts_after_update_mirror") &&
          mirror_triggers.empty?

        connection.execute(
          "INSERT INTO accounts (id, name, balance) VALUES (1, 'cascade', #{initial_balance})"
        )
        mirror_after_insert = mirror_pairs(connection)
        insert_synced = mirror_after_insert == [[1, initial_balance]]

        connection.execute(
          "UPDATE accounts SET balance = #{updated_balance} WHERE id = 1"
        )
        account_after_update = account_balance_pairs(connection)
        mirror_after_update = mirror_pairs(connection)
        update_synced =
          mirror_after_update == [[1, updated_balance]] &&
          account_after_update == [[1, updated_balance]]

        acyclic = mirror_triggers.empty?
        trigger_depth = 1
        initial_status =
          if common["wal_enabled"] && triggers_present && insert_synced &&
             update_synced && acyclic
            "checked_proved"
          else
            "unknown"
          end

        {
          "initial_status" => initial_status,
          "triggers_present" => triggers_present,
          "account_triggers" => account_triggers,
          "mirror_triggers" => mirror_triggers,
          "trigger_graph_edges" => [["accounts", "mirrors"]],
          "trigger_depth" => trigger_depth,
          "acyclic" => acyclic,
          "initial_balance" => initial_balance,
          "updated_balance" => updated_balance,
          "mirror_after_insert" => mirror_after_insert,
          "mirror_after_update" => mirror_after_update,
          "account_after_update" => account_after_update,
          "insert_synced" => insert_synced,
          "update_synced" => update_synced,
          "mirror_synced" => insert_synced && update_synced,
          "reason" => (initial_status == "checked_proved" ? nil : "scenario_conditions_not_met")
        }.merge(common)
      end
    end

    def scenario_cyclic_recursive_trigger_refuted(document, dir)
      with_database("cyclic_recursive_trigger_refuted", dir) do |connection, common|
        connection.execute("PRAGMA recursive_triggers = ON")
        recursive_triggers =
          connection.select_value("PRAGMA recursive_triggers").to_i == 1
        connection.execute(
          "CREATE TABLE table_a (id INTEGER PRIMARY KEY, value INTEGER NOT NULL)"
        )
        connection.execute(
          "CREATE TABLE table_b (id INTEGER PRIMARY KEY, value INTEGER NOT NULL)"
        )
        connection.execute(<<~SQL.strip)
          CREATE TRIGGER table_a_after_insert
          AFTER INSERT ON table_a
          FOR EACH ROW
          BEGIN
            INSERT INTO table_b (id, value) VALUES (NEW.id, NEW.value + 1);
          END
        SQL
        connection.execute(<<~SQL.strip)
          CREATE TRIGGER table_b_after_insert
          AFTER INSERT ON table_b
          FOR EACH ROW
          BEGIN
            INSERT INTO table_a (id, value) VALUES (NEW.id + 1, NEW.value + 1);
          END
        SQL
        trigger_count = connection.select_value(
          "SELECT COUNT(*) FROM sqlite_master WHERE type = 'trigger'"
        ).to_i

        cycle_rejected = false
        error_class = nil
        cause_class = nil
        error_message = nil
        begin
          connection.execute("INSERT INTO table_a (id, value) VALUES (1, 0)")
        rescue ActiveRecord::StatementInvalid, SQLite3::Exception => error
          cycle_rejected = true
          error_class = error.class.name
          cause = error.respond_to?(:cause) ? error.cause : nil
          cause_class = cause ? cause.class.name : nil
          error_message = error.message.to_s
        end

        recursion_error =
          cycle_rejected && error_message.match?(/too many levels of trigger recursion/i)
        rows_a = connection.select_value("SELECT COUNT(*) FROM table_a").to_i
        rows_b = connection.select_value("SELECT COUNT(*) FROM table_b").to_i
        rolled_back = rows_a.zero? && rows_b.zero?

        initial_status =
          if common["wal_enabled"] && recursive_triggers && trigger_count == 2 &&
             recursion_error && rolled_back
            "refuted"
          else
            "unknown"
          end

        {
          "initial_status" => initial_status,
          "recursive_triggers" => recursive_triggers,
          "trigger_count" => trigger_count,
          "cycle_detected" => recursion_error,
          "recursion_error" => recursion_error,
          "cycle_nodes" => %w[table_a table_b],
          "trigger_graph_edges" => [["table_a", "table_b"], ["table_b", "table_a"]],
          "error_class" => error_class,
          "cause_class" => cause_class,
          "error_message" => error_message,
          "rolled_back" => rolled_back,
          "table_a_rows_after_error" => rows_a,
          "table_b_rows_after_error" => rows_b,
          "lean_witness_k" => 1000,
          "reason" => (recursion_error ? "too_many_levels_of_trigger_recursion" : "cycle_not_detected")
        }.merge(common)
      end
    end

    def scenario_unmodeled_sql_udf(document, dir)
      udf_name = "w186_unmodeled_risk"
      with_database("unmodeled_sql_udf", dir) do |connection, common|
        raw = connection.raw_connection
        unless raw.respond_to?(:create_function)
          raise ArgumentError, "raw sqlite3 connection cannot register a custom function"
        end
        raw.create_function(udf_name, 1) do |func, value|
          func.result = value.nil? ? nil : value.to_i
        end

        create_base_tables(connection)
        connection.execute(<<~SQL.strip)
          CREATE TRIGGER accounts_before_insert_unmodeled_risk
          BEFORE INSERT ON accounts
          FOR EACH ROW
          WHEN #{udf_name}(NEW.balance) < 0
          BEGIN
            SELECT RAISE(ABORT, 'unmodeled_risk');
          END
        SQL
        trigger_sql = connection.select_value(
          "SELECT sql FROM sqlite_master WHERE type = 'trigger' AND name = 'accounts_before_insert_unmodeled_risk'"
        ).to_s
        udf_result = connection.select_value("SELECT #{udf_name}(41)").to_i
        trigger_uses_udf = trigger_sql.include?(udf_name)
        udf_present = udf_result == 41 && trigger_uses_udf

        initial_status = "unknown"
        fail_closed = udf_present ? true : false
        reason =
          if udf_present
            "unmodeled_sql_udf_or_extension"
          else
            "udf_probe_failed_closed"
          end

        {
          "initial_status" => initial_status,
          "fail_closed" => fail_closed,
          "has_unmodeled_udf_or_extension" => true,
          "hasUnmodeledUdfOrExtension" => true,
          "unmodeled_kinds" => ["udf"],
          "udf_name" => udf_name,
          "udf_trigger_present" => trigger_uses_udf,
          "udf_probe_result" => udf_result,
          "trigger_definition_uses_udf" => trigger_uses_udf,
          "reason" => reason
        }.merge(common)
      end
    end

    def build_result(scenario, initial_status, fixture, dir, document)
      result = {
        "scenario" => scenario,
        "status" => initial_status,
        "model_status" => initial_status,
        "checked" => initial_status == "checked_proved",
        "refuted" => initial_status == "refuted",
        "fail_closed" => fixture["fail_closed"] == true,
        "output_dir" => File.expand_path(dir),
        "spec_scenario" => fetch_any(document, "scenario"),
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "lean_theorems" => LEAN_THEOREMS.dup
      }.merge(fixture)
      result["checked"] = result["status"] == "checked_proved"
      result["refuted"] = result["status"] == "refuted"
      result["model_status"] = result["status"]
      result.merge(ALWAYS_UNKNOWN)
    end

    def apply_certificate_status!(result, certificate)
      initial = result["model_status"]
      certificate_status = certificate["status"]
      if initial == "unknown"
        result["status"] = "unknown"
      elsif certificate_status == "proved"
        result["status"] = initial
      elsif certificate_status == "blocked"
        result["status"] = "blocked"
      else
        result["status"] = "unknown"
      end
      result["checked"] = result["status"] == "checked_proved"
      result["refuted"] = result["status"] == "refuted"
      result["fail_closed"] = true if result["scenario"] == "unmodeled_sql_udf"
    end

    def generate_certificate(scenario, result, dir)
      source = certificate_source(scenario, result)
      filename = "open_sql_triggers.lean"
      concrete_theorem = CONCRETE_THEOREMS.fetch(scenario)
      expected = LEAN_THEOREMS + [concrete_theorem]
      certificate = verify_certificate(
        dir, filename, source, expected_theorems: expected
      )
      certificate.merge("concrete_theorem" => concrete_theorem)
    end

    def verify_certificate(dir, filename, source, expected_theorems: nil)
      FileUtils.mkdir_p(dir)
      unless source.is_a?(String) && !source.empty?
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "empty_certificate_source"
        }
      end
      if prohibited_certificate_source?(source)
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => Digest::SHA256.hexdigest(source),
          "reason" => "forbidden_proof_token"
        }
      end
      if expected_theorems
        missing = Array(expected_theorems).reject do |name|
          source.match?(/^\s*theorem\s+#{Regexp.escape(name)}\b/)
        end
        unless missing.empty?
          return {
            "file" => filename,
            "status" => "unknown",
            "sha256" => Digest::SHA256.hexdigest(source),
            "reason" => "missing_expected_theorem",
            "missing_theorems" => missing
          }
        end
      end

      result = GenAudit.verify(dir, filename, source)
      if expected_theorems
        result = result.merge("theorem_names" => Array(expected_theorems))
      end
      result
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" => "certificate_verification_failed: #{error.class}: #{error.message}"
      }
    end

    def prohibited_certificate_source?(source)
      source.match?(FORBIDDEN_CERTIFICATE_TOKENS) ||
        source.match?(/^\s*axiom\b/)
    end

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/OpenSqlTriggers.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def certificate_source(scenario, result)
      body =
        case scenario
        when "before_insert_raw_sql_bypass_guard"
          lean_cert_before_insert(result)
        when "after_insert_audit_log_bijection"
          lean_cert_audit_bijection(result)
        when "bounded_cascade_update"
          lean_cert_bounded_cascade(result)
        when "cyclic_recursive_trigger_refuted"
          lean_cert_cyclic_trigger(result)
        when "unmodeled_sql_udf"
          lean_cert_unmodeled_udf(result)
        else
          raise ArgumentError, "unsupported scenario"
        end
      "#{base_lean.rstrip}\n\nopen OpenSqlTriggers\n\n#{body.rstrip}\n"
    end

    def lean_cert_before_insert(result)
      negative = lean_int(result.fetch("negative_balance"))
      valid = lean_int(result.fetch("valid_balance"))
      <<~LEAN
        def concreteRejectedBalance : Int := #{negative}
        def concreteValidBalance : Int := #{valid}

        theorem concreteBeforeInsertGuardRejectsNegative :
            beforeInsertGuard concreteRejectedBalance = false /\\
            beforeInsertGuard concreteValidBalance = true := by
          decide

        theorem concreteRawSqlBypassCaught :
            appValidationBlocked true concreteRejectedBalance = false /\\
            insertWithLayers true emptyState 1 concreteRejectedBalance =
              TriggerOutcome.aborted emptyState /\\
            (forall a : Account,
              List.Mem a emptyState.accounts -> a.balance >= 0) := by
          have hinv : forall a : Account,
              List.Mem a emptyState.accounts -> a.balance >= 0 := by
            intro a ha
            cases ha
          exact raw_sql_bypass_caught_by_db_trigger
            emptyState 1 concreteRejectedBalance (by decide) hinv
      LEAN
    end

    def lean_cert_audit_bijection(result)
      count = lean_nat(result.fetch("account_count"))
      audit_count = lean_nat(result.fetch("audit_count"))
      <<~LEAN
        def concreteAuditBalance : Int := (10 : Int)
        def concreteLiveAccountCount : Nat := #{count}
        def concreteLiveAuditCount : Nat := #{audit_count}

        theorem concreteLiveCountsMatch :
            concreteLiveAccountCount = concreteLiveAuditCount := by
          decide

        theorem concreteAuditBijectionPreserved :
            exists s' : DbState,
              insertAccount emptyState 1 concreteAuditBalance =
                TriggerOutcome.committed s' /\\
              auditBijection s' /\\
              s'.auditLog.length = s'.accounts.length := by
          have hbij : auditBijection emptyState := by
            unfold auditBijection auditIds accountIds emptyState
            simp
          have h := after_insert_audit_trigger_preserves_log_bijection
            emptyState 1 concreteAuditBalance (by decide) hbij
          cases h with
          | intro s' hrest =>
            cases hrest with
            | intro hcommit hrest2 =>
              cases hrest2 with
              | intro hbij2 _ =>
                exact Exists.intro s'
                  (And.intro hcommit (And.intro hbij2 hbij2.1))
      LEAN
    end

    def lean_cert_bounded_cascade(result)
      balance = lean_int(result.fetch("updated_balance"))
      <<~LEAN
        def concreteCascadeBalance : Int := #{balance}

        theorem concreteBoundedCascadeSyncs :
            accountsToMirrorsGraph.acyclicCascade = true /\\
            (match runBoundedCascade 1 1 concreteCascadeBalance emptyState with
             | CascadeOutcome.halted s' steps =>
                 steps <= cascadeDepth /\\
                 List.Mem (Mirror.mk 1 concreteCascadeBalance) s'.mirrors
             | CascadeOutcome.exhausted _ _ => False) := by
          exact bounded_cascade_trigger_terminates
            1 (by decide) 1 concreteCascadeBalance emptyState
      LEAN
    end

    def lean_cert_cyclic_trigger(result)
      witness_k = lean_nat(result.fetch("lean_witness_k"))
      <<~LEAN
        theorem concreteCyclicTriggerNontermination :
            forall k : Nat,
              (cycleRun k cycleInitialState).pending = true /\\
              (cycleRun k cycleInitialState).stackDepth = k /\\
              Not (cycleStep (cycleRun k cycleInitialState) =
                cycleRun k cycleInitialState) := by
          exact cyclic_trigger_graph_nontermination_witness

        theorem concreteRecursionDepthWitness :
            (cycleRun #{witness_k} cycleInitialState).pending = true := by
          have h := cyclic_trigger_graph_nontermination_witness #{witness_k}
          exact h.1
      LEAN
    end

    def lean_cert_unmodeled_udf(_result)
      <<~LEAN
        def concreteUnmodeledTriggerModel : TriggerModel :=
          { hasUnmodeledUdfOrExtension := true }

        theorem concreteUnmodeledUdfFailsClosed :
            verifyTriggerModel concreteUnmodeledTriggerModel = none := by
          have h := unmodeled_sql_extension_or_udf_fails_closed
          exact h.1
      LEAN
    end

    def lean_int(value)
      raise ArgumentError, "expected integer" unless Integer === value

      "(#{value} : Int)"
    end

    def lean_nat(value)
      raise ArgumentError, "expected non-negative integer" unless Integer === value && value >= 0

      "(#{value} : Nat)"
    end
  end
end
