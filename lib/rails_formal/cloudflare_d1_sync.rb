# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W201: real Cloudflare D1 edge SQLite execution through `wrangler.cmd`
  # coupled with Lean certificates verified by `GenAudit.verify`.
  #
  # Local mode runs the real Wrangler D1 local SQLite engine with `--local`.
  # Remote mode creates an ephemeral D1 database, runs `--remote`, and always
  # deletes the temporary database in an ensure block. Account IDs, database
  # UUIDs, emails and tokens are never written into reports.
  module CloudflareD1Sync
    CERT_FILENAME = "cloudflare_d1_sync.lean"
    WRANGLER = Gem.win_platform? ? "wrangler.cmd" : "wrangler"

    SCENARIOS = %w[
      d1_atomic_batch_rollback
      d1_idempotent_inbox_dedup
      d1_recursive_cte_hierarchy
      d1_unbatched_partial_write_counterexample
      d1_edge_replica_lag_fail_closed
    ].freeze

    LEAN_THEOREMS = %w[
      d1_batch_atomic_all_or_nothing
      d1_before_insert_trigger_blocks_negative_amount
      d1_idempotent_inbox_at_most_once
      d1_recursive_cte_bounded_termination
      d1_non_atomic_unbatched_partial_write_counterexample
      d1_edge_network_or_replica_lag_remains_unknown
    ].freeze

    CONCRETE_THEOREMS = {
      "d1_atomic_batch_rollback" => "concreteAtomicBatchRollback",
      "d1_idempotent_inbox_dedup" => "concreteIdempotentInboxAtMostOnce",
      "d1_recursive_cte_hierarchy" => "concreteRecursiveCteHierarchy",
      "d1_unbatched_partial_write_counterexample" => "concreteUnbatchedPartialWriteCounterexample",
      "d1_edge_replica_lag_fail_closed" => "concreteEdgeReplicaLagFailsClosed"
    }.freeze

    ALWAYS_UNKNOWN = {
      "cloudflare_edge_network_partitions" => "unknown",
      "d1_read_replica_eventual_consistency" => "unknown",
      "live_postgresql_server_execution" => "blocked_not_installed"
    }.freeze

    FORBIDDEN_CERTIFICATE_TOKENS = /\b(sorry|admit|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    module_function

    def wrangler_executable
      WRANGLER
    end

    def wrangler_version
      @wrangler_version ||= begin
        out, _err, status = Open3.capture3(WRANGLER, "--version")
        raise "wrangler --version failed" unless status.success?

        version = out.to_s.strip.lines.first.to_s.strip
        raise "wrangler --version returned empty output" if version.empty?

        version
      end
    end

    def redact(text)
      value = text.to_s.dup
      value.gsub!(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, "<redacted-email>")
      value.gsub!(/[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}/, "<redacted-uuid>")
      value.gsub!(/\b[0-9a-fA-F]{32}\b/, "<redacted-account>")
      value.gsub!(/[A-Za-z]:\\Users\\[^\\\s]+/, "<redacted-user>")
      value.gsub!(/\/Users\/[^\/\s]+/, "<redacted-user>")
      value
    end

    def cte_next(edges, frontier)
      edges.filter_map do |pair|
        source, target = pair
        frontier.any? { |node| node == source } ? target : nil
      end
    end

    def cte_run(edges, fuel, frontier)
      return frontier if fuel <= 0

      cte_run(edges, fuel - 1, frontier + cte_next(edges, frontier))
    end

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/CloudflareD1Sync.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    class Runner
      attr_reader :scenario, :mode

      def initialize(spec)
        raise ArgumentError, "scenario spec must be a JSON object" unless spec.is_a?(Hash)

        key = %w[scenario protocol kind].find { |name| spec.key?(name) }
        raise ArgumentError, "missing scenario" unless key

        @spec = spec
        @scenario = spec.fetch(key).to_s
        raise ArgumentError, "unsupported scenario: #{@scenario}" unless SCENARIOS.include?(@scenario)

        raw_mode = spec["mode"]
        @mode = raw_mode.nil? || raw_mode.to_s.empty? ? "local" : raw_mode.to_s
        raise ArgumentError, "mode must be local or remote" unless %w[local remote].include?(@mode)
      end

      def run(dir)
        FileUtils.mkdir_p(dir)
        session_info = {}
        body = nil
        version =
          begin
            CloudflareD1Sync.wrangler_version
          rescue StandardError
            "unavailable"
          end
        begin
          work_dir = Dir.mktmpdir("w201_d1_work_")
          begin
            db_name = prepare_database(work_dir, session_info)
            config_path = write_config(
              work_dir,
              db_name,
              session_info[:database_id] || "local-placeholder"
            )
            session = {
              work_dir: work_dir,
              db_name: db_name,
              config_path: config_path,
              seq: 0
            }
            body = run_scenario(session)
          ensure
            cleanup_remote(work_dir, session_info)
            FileUtils.remove_entry(work_dir) if work_dir && Dir.exist?(work_dir)
          end
        rescue StandardError => error
          body = {
            "status" => "unknown",
            "checked" => false,
            "refuted" => false,
            "counterexample" => false,
            "reason" => CloudflareD1Sync.redact("#{error.class}: #{error.message}")
          }
        end

        report = base_report(version)
          .merge(session_report(session_info))
          .merge(body || {})
          .merge(ALWAYS_UNKNOWN)
          .merge(
            "unknowns" => ALWAYS_UNKNOWN.dup,
            "account_id_redacted" => true
          )
        report["model_status"] = report["status"]
        proof = generate_certificate(report, dir)
        report["certificate"] = proof
        apply_certificate_status!(report, proof)
        report
          .merge(ALWAYS_UNKNOWN)
          .merge(
            "unknowns" => ALWAYS_UNKNOWN.dup,
            "account_id_redacted" => true
          )
      end

      def lean(report)
        raise ArgumentError, "report must be an object" unless report.is_a?(Hash)

        body =
          case @scenario
          when "d1_atomic_batch_rollback"
            lean_cert_atomic_batch_rollback(report)
          when "d1_idempotent_inbox_dedup"
            lean_cert_idempotent_inbox_dedup(report)
          when "d1_recursive_cte_hierarchy"
            lean_cert_recursive_cte_hierarchy(report)
          when "d1_unbatched_partial_write_counterexample"
            lean_cert_unbatched_partial_write_counterexample(report)
          when "d1_edge_replica_lag_fail_closed"
            lean_cert_edge_replica_lag_fail_closed(report)
          else
            raise ArgumentError, "unsupported scenario: #{@scenario}"
          end
        "#{CloudflareD1Sync.base_lean.rstrip}\n\nopen CloudflareD1Sync\n\n#{body.rstrip}\n"
      end

      private

      def base_report(version)
        {
          "scenario" => @scenario,
          "protocol" => @scenario,
          "kind" => @scenario,
          "mode" => @mode,
          "wrangler_version" => version,
          "wrangler_executable" => CloudflareD1Sync.wrangler_executable,
          "certificate_file" => CERT_FILENAME,
          "lean_theorems" => LEAN_THEOREMS.dup,
          "sql_executed_via_wrangler" => true
        }.merge(ALWAYS_UNKNOWN).merge(
          "unknowns" => ALWAYS_UNKNOWN.dup,
          "account_id_redacted" => true
        )
      end

      def session_report(info)
        remote = @mode == "remote"
        {
          "database_engine" => remote ? "cloudflare_d1_remote" : "wrangler_d1_local_sqlite",
          "local_d1_sqlite_engine" => !remote,
          "remote_d1_edge_database" => remote,
          "remote_ephemeral_db_created" => info[:remote_created] == true,
          "remote_ephemeral_db_deleted" => info[:remote_deleted] == true,
          "remote_cleanup_ok" => remote ? info[:remote_cleanup_ok] == true : nil,
          "remote_delete_exit_code" => remote ? info[:remote_delete_exit_code] : nil
        }
      end

      def integer_option(keys, default, min: nil, max: nil)
        list = Array(keys)
        key = list.find { |name| @spec.key?(name) }
        value = key ? @spec.fetch(key) : default
        raise ArgumentError, "#{list.first} must be an integer" unless value.is_a?(Integer)
        raise ArgumentError, "#{list.first} out of range" if min && value < min
        raise ArgumentError, "#{list.first} out of range" if max && value > max

        value
      end

      def boolean_option(keys, default)
        list = Array(keys)
        key = list.find { |name| @spec.key?(name) }
        value = key ? @spec.fetch(key) : default
        raise ArgumentError, "#{list.first} must be a boolean" unless value == true || value == false

        value
      end

      def prepare_database(work_dir, info)
        return "w201_d1_local" unless @mode == "remote"

        name = "w201-d1-#{Process.pid}-#{Time.now.to_i}-#{rand(1_000_000)}"
        info[:db_name] = name
        result = run_wrangler(["d1", "create", name], work_dir)
        unless result[:success]
          raise "wrangler d1 create failed (exit #{result[:exit_code]})"
        end
        info[:remote_created] = true
        combined = "#{result[:stdout]}\n#{result[:stderr]}"
        match = combined.match(/"database_id"\s*:\s*"([^"]+)"/)
        raise "wrangler d1 create did not return database_id" unless match

        info[:database_id] = match[1]
        name
      end

      def cleanup_remote(work_dir, info)
        return unless @mode == "remote" && info[:remote_created]

        name = info[:db_name]
        result = run_wrangler(["d1", "delete", name.to_s, "-y"], work_dir)
        info[:remote_deleted] = result[:success]
        info[:remote_cleanup_ok] = result[:success]
        info[:remote_delete_exit_code] = result[:exit_code]
      rescue StandardError
        info[:remote_deleted] = false
        info[:remote_cleanup_ok] = false
        info[:remote_delete_exit_code] = nil
      end

      def write_config(work_dir, db_name, database_id)
        path = File.join(work_dir, "wrangler.jsonc")
        config = {
          "name" => "w201-d1-sync",
          "compatibility_date" => "2026-01-01",
          "d1_databases" => [
            {
              "binding" => "DB",
              "database_name" => db_name,
              "database_id" => database_id
            }
          ]
        }
        File.binwrite(path, JSON.pretty_generate(config))
        path
      end

      def run_wrangler(args, work_dir)
        out, err, status = Open3.capture3(
          CloudflareD1Sync.wrangler_executable,
          *args,
          chdir: work_dir
        )
        {
          exit_code: status.exitstatus || -1,
          success: status.success?,
          stdout: out.to_s.dup.force_encoding("UTF-8").scrub,
          stderr: err.to_s.dup.force_encoding("UTF-8").scrub
        }
      end

      def parse_json_text(text)
        return nil if text.nil? || text.strip.empty?

        JSON.parse(text)
      rescue JSON::ParserError
        start = text.index(/[\{\[]/)
        return nil unless start

        finish = [text.rindex("}"), text.rindex("]")].compact.max
        return nil unless finish && finish > start

        begin
          JSON.parse(text[start..finish])
        rescue JSON::ParserError
          nil
        end
      end

      def extract_error(stdout, stderr, parsed_any)
        if parsed_any.is_a?(Hash)
          text = parsed_any.dig("error", "text") ||
                 parsed_any.dig("error", "message") ||
                 parsed_any["error"] ||
                 parsed_any["message"]
          return CloudflareD1Sync.redact(text.to_s) if text.is_a?(String) && !text.empty?
        end
        combined = [stdout.to_s, stderr.to_s].reject(&:empty?).join("\n").strip
        CloudflareD1Sync.redact(combined[0, 400])
      end

      def run_sql(session, sql, expect_success: false)
        session[:seq] += 1
        script_path = File.join(session[:work_dir], "script_#{session[:seq]}.sql")
        File.binwrite(script_path, sql)
        mode_flag = @mode == "remote" ? "--remote" : "--local"
        args = [
          "d1", "execute", session[:db_name],
          "--config", session[:config_path],
          mode_flag
        ]
        if @mode == "remote"
          # On Windows, wrangler.cmd truncates --command arguments at newlines.
          flat_sql = sql.gsub(/[\r\n]+/, " ")
          args.concat(["--command", flat_sql, "--json"])
        else
          args.concat(["--file", script_path, "--json"])
        end
        result = run_wrangler(args, session[:work_dir])
        parsed = parse_json_text(result[:stdout])
        statements = parsed.is_a?(Array) ? parsed : []
        parsed_any = parsed.nil? ? (parse_json_text(result[:stdout]) || parse_json_text(result[:stderr])) : parsed
        output = {
          "exit_code" => result[:exit_code],
          "success" => result[:success],
          "statements" => statements,
          "json_parsed" => !parsed.nil?,
          "execute_mode" => @mode
        }
        output["error"] = extract_error(result[:stdout], result[:stderr], parsed_any) unless result[:success]
        if expect_success && !result[:success]
          raise "wrangler d1 execute failed (exit #{result[:exit_code]}): #{output['error']}"
        end

        output
      end

      def rows_of(statements, index)
        statement = statements[index]
        return [] unless statement.is_a?(Hash)

        rows = statement["results"]
        rows.is_a?(Array) ? rows : []
      end

      def pairs(rows)
        rows.map { |row| [row["id"], row["amount"]] }
      end

      def run_scenario(session)
        case @scenario
        when "d1_atomic_batch_rollback"
          scenario_atomic_batch_rollback(session)
        when "d1_idempotent_inbox_dedup"
          scenario_idempotent_inbox_dedup(session)
        when "d1_recursive_cte_hierarchy"
          scenario_recursive_cte_hierarchy(session)
        when "d1_unbatched_partial_write_counterexample"
          scenario_unbatched_partial_write(session)
        when "d1_edge_replica_lag_fail_closed"
          scenario_edge_replica_lag_fail_closed(session)
        else
          raise ArgumentError, "unsupported scenario: #{@scenario}"
        end
      end

      def base_orders_sql
        <<~SQL
          CREATE TABLE d1_orders (id INTEGER PRIMARY KEY, amount INTEGER NOT NULL);
          CREATE TRIGGER d1_orders_before_insert_nonneg
          BEFORE INSERT ON d1_orders
          FOR EACH ROW
          WHEN NEW.amount < 0
          BEGIN
            SELECT RAISE(ABORT, 'negative_amount_blocked');
          END;
        SQL
      end

      def scenario_atomic_batch_rollback(session)
        order_id = integer_option(%w[order_id], 1, min: 1)
        second_order_id = integer_option(%w[second_order_id], 2, min: 1)
        third_order_id = integer_option(%w[third_order_id], 3, min: 1)
        valid_amount = integer_option(%w[valid_amount], 100, min: 0)
        invalid_amount = integer_option(%w[invalid_amount], -5, max: -1)

        setup = run_sql(session, base_orders_sql)
        setup_ok = setup["success"]
        valid_sql = <<~SQL
          INSERT INTO d1_orders (id, amount) VALUES (#{order_id}, #{valid_amount});
        SQL
        valid = run_sql(session, valid_sql)
        query_after_valid = run_sql(
          session,
          <<~SQL
            SELECT id, amount FROM d1_orders ORDER BY id;
            SELECT COUNT(*) AS trigger_count
            FROM sqlite_master
            WHERE type = 'trigger' AND name = 'd1_orders_before_insert_nonneg';
          SQL
        )
        rows_after_valid = pairs(rows_of(query_after_valid["statements"], 0))
        trigger_count = rows_of(query_after_valid["statements"], 1).first.to_h["trigger_count"].to_i

        batch_sql = <<~SQL
          INSERT INTO d1_orders (id, amount) VALUES (#{second_order_id}, #{valid_amount});
          INSERT INTO d1_orders (id, amount) VALUES (#{third_order_id}, #{invalid_amount});
        SQL
        batch = run_sql(session, batch_sql)
        query_after_batch = run_sql(
          session,
          "SELECT id, amount FROM d1_orders ORDER BY id;\n"
        )
        rows_after_batch = pairs(rows_of(query_after_batch["statements"], 0))
        batch_error = batch["error"].to_s

        trigger_present = trigger_count == 1
        valid_committed = valid["success"] && rows_after_valid == [[order_id, valid_amount]]
        negative_rejected =
          !batch["success"] && batch["exit_code"] != 0 &&
          batch_error.match?(/negative_amount_blocked|SQLITE_CONSTRAINT|constraint/i)
        batch_rolled_back =
          query_after_batch["success"] && rows_after_batch == rows_after_valid &&
          !rows_after_valid.empty?
        checked =
          setup_ok && query_after_valid["success"] && trigger_present &&
          valid_committed && negative_rejected && batch_rolled_back

        {
          "status" => checked ? "checked" : "unknown",
          "checked" => checked,
          "refuted" => false,
          "counterexample" => false,
          "reason" => checked ? "atomic_batch_rollback" : "scenario_conditions_not_met",
          "order_id" => order_id,
          "second_order_id" => second_order_id,
          "third_order_id" => third_order_id,
          "valid_amount" => valid_amount,
          "invalid_amount" => invalid_amount,
          "trigger_present" => trigger_present,
          "trigger_count" => trigger_count,
          "valid_insert_committed" => valid_committed,
          "negative_rejected" => negative_rejected,
          "batch_rolled_back" => batch_rolled_back,
          "batch_exit_code" => batch["exit_code"],
          "batch_error" => batch_error,
          "rows_after_valid" => rows_after_valid,
          "rows_after_failed_batch" => rows_after_batch
        }
      end

      def scenario_idempotent_inbox_dedup(session)
        event_id = integer_option(%w[event_id], 7, min: 0)
        delta = integer_option(%w[delta], 25)
        initial_balance = integer_option(%w[initial_balance], 0)
        sql = <<~SQL
          CREATE TABLE d1_inbox (event_id INTEGER PRIMARY KEY, delta INTEGER NOT NULL);
          CREATE TABLE d1_accounts (id INTEGER PRIMARY KEY, balance INTEGER NOT NULL);
          CREATE TRIGGER d1_inbox_apply_event
          AFTER INSERT ON d1_inbox
          BEGIN
            UPDATE d1_accounts SET balance = balance + NEW.delta WHERE id = 1;
          END;
          INSERT INTO d1_accounts (id, balance) VALUES (1, #{initial_balance});
          INSERT OR IGNORE INTO d1_inbox (event_id, delta) VALUES (#{event_id}, #{delta});
          INSERT OR IGNORE INTO d1_inbox (event_id, delta) VALUES (#{event_id}, #{delta});
          SELECT balance FROM d1_accounts WHERE id = 1;
          SELECT COUNT(*) AS effects FROM d1_inbox WHERE event_id = #{event_id};
          SELECT COUNT(*) AS total_inbox FROM d1_inbox;
        SQL
        result = run_sql(session, sql)
        statements = result["statements"]
        balance = rows_of(statements, statements.length - 3).first.to_h["balance"].to_i
        effects = rows_of(statements, statements.length - 2).first.to_h["effects"].to_i
        total_inbox = rows_of(statements, statements.length - 1).first.to_h["total_inbox"].to_i
        expected_balance = initial_balance + delta
        checked =
          result["success"] && effects == 1 && total_inbox == 1 &&
          balance == expected_balance

        {
          "status" => checked ? "checked" : "unknown",
          "checked" => checked,
          "refuted" => false,
          "counterexample" => false,
          "reason" => checked ? "idempotent_inbox_at_most_once" : "scenario_conditions_not_met",
          "event_id" => event_id,
          "delta" => delta,
          "initial_balance" => initial_balance,
          "expected_balance" => expected_balance,
          "balance" => balance,
          "effects" => effects,
          "total_inbox" => total_inbox,
          "duplicate_ignored" => effects == 1 && total_inbox == 1,
          "unique_event_key_enforced" => total_inbox == 1
        }
      end

      def scenario_recursive_cte_hierarchy(session)
        vertices = [1, 2, 3, 4, 5]
        edges = [[1, 2], [1, 3], [2, 4], [4, 5]]
        root = 1
        fuel = 4
        expected_pairs = [[1, 0], [2, 1], [3, 1], [4, 2], [5, 3]]
        sql = <<~SQL
          CREATE TABLE d1_org (id INTEGER PRIMARY KEY, parent_id INTEGER);
          INSERT INTO d1_org (id, parent_id) VALUES (1, NULL);
          INSERT INTO d1_org (id, parent_id) VALUES (2, 1);
          INSERT INTO d1_org (id, parent_id) VALUES (3, 1);
          INSERT INTO d1_org (id, parent_id) VALUES (4, 2);
          INSERT INTO d1_org (id, parent_id) VALUES (5, 4);
          WITH RECURSIVE hierarchy(id, depth) AS (
            SELECT id, 0 FROM d1_org WHERE parent_id IS NULL
            UNION ALL
            SELECT o.id, h.depth + 1
            FROM d1_org o JOIN hierarchy h ON o.parent_id = h.id
          )
          SELECT id, depth FROM hierarchy ORDER BY id;
        SQL
        result = run_sql(session, sql)
        statements = result["statements"]
        rows = rows_of(statements, statements.length - 1)
        observed_pairs = rows.map { |row| [row["id"], row["depth"]] }
        reached_ids = observed_pairs.map(&:first)
        max_depth = observed_pairs.map(&:last).max || 0
        lean_ids = CloudflareD1Sync.cte_run(edges, fuel, [root]).uniq.sort
        matches_lean = reached_ids.sort == lean_ids && observed_pairs == expected_pairs
        checked = result["success"] && matches_lean

        {
          "status" => checked ? "checked" : "unknown",
          "checked" => checked,
          "refuted" => false,
          "counterexample" => false,
          "reason" => checked ? "recursive_cte_matches_lean_model" : "scenario_conditions_not_met",
          "hierarchy_rows" => rows.map { |row| { "id" => row["id"], "depth" => row["depth"] } },
          "d1_reached_ids" => reached_ids,
          "d1_max_depth" => max_depth,
          "lean_model_vertices" => vertices,
          "lean_model_edges" => edges,
          "lean_model_root" => root,
          "lean_model_fuel" => fuel,
          "lean_model_reached_ids" => lean_ids,
          "matches_lean_model" => matches_lean
        }
      end

      def scenario_unbatched_partial_write(session)
        first_order_id = integer_option(%w[first_order_id order_id], 1, min: 1)
        second_order_id = integer_option(%w[second_order_id], 2, min: 1)
        first_amount = integer_option(%w[first_amount valid_amount], 100, min: 0)
        second_amount = integer_option(%w[second_amount invalid_amount], -5, max: -1)

        setup = run_sql(session, base_orders_sql)
        call1 = run_sql(
          session,
          "INSERT INTO d1_orders (id, amount) VALUES (#{first_order_id}, #{first_amount});\n"
        )
        query1 = run_sql(session, "SELECT id, amount FROM d1_orders ORDER BY id;\n")
        rows_after_call1 = pairs(rows_of(query1["statements"], 0))
        call2 = run_sql(
          session,
          "INSERT INTO d1_orders (id, amount) VALUES (#{second_order_id}, #{second_amount});\n"
        )
        query2 = run_sql(session, "SELECT id, amount FROM d1_orders ORDER BY id;\n")
        rows_after_call2 = pairs(rows_of(query2["statements"], 0))
        call2_error = call2["error"].to_s
        call1_committed = call1["success"] && rows_after_call1 == [[first_order_id, first_amount]]
        call2_failed =
          !call2["success"] && call2["exit_code"] != 0 &&
          call2_error.match?(/negative_amount_blocked|SQLITE_CONSTRAINT|constraint/i)
        partial_persisted =
          query2["success"] && rows_after_call2 == rows_after_call1 &&
          !rows_after_call2.empty?
        counterexample =
          setup["success"] && call1_committed && call2_failed && partial_persisted

        {
          "status" => counterexample ? "refuted" : "unknown",
          "checked" => false,
          "refuted" => counterexample,
          "counterexample" => counterexample,
          "reason" => counterexample ? "unbatched_partial_write_counterexample" : "scenario_conditions_not_met",
          "first_order_id" => first_order_id,
          "second_order_id" => second_order_id,
          "first_amount" => first_amount,
          "second_amount" => second_amount,
          "call1_exit_code" => call1["exit_code"],
          "call1_committed" => call1_committed,
          "call2_exit_code" => call2["exit_code"],
          "call2_failed" => call2_failed,
          "call2_error" => call2_error,
          "rows_after_call1" => rows_after_call1,
          "rows_after_call2" => rows_after_call2,
          "partial_write_persisted" => partial_persisted
        }
      end

      def scenario_edge_replica_lag_fail_closed(session)
        requires = boolean_option(
          %w[requires_global_linearizability_without_bookmark
             requiresGlobalLinearizabilityWithoutBookmark],
          true
        )
        has_bookmark = boolean_option(%w[has_session_bookmark hasSessionBookmark], false)
        sql = <<~SQL
          CREATE TABLE d1_replica_probe (id INTEGER PRIMARY KEY, observed_at TEXT NOT NULL);
          INSERT INTO d1_replica_probe (id, observed_at) VALUES (1, 'edge-a');
          SELECT id, observed_at FROM d1_replica_probe WHERE id = 1;
        SQL
        result = run_sql(session, sql)
        statements = result["statements"]
        probe_rows = rows_of(statements, statements.length - 1)
        verdict =
          if requires
            "unknown"
          elsif has_bookmark
            "proved"
          else
            "unknown"
          end
        status =
          case verdict
          when "proved" then "checked"
          when "refuted" then "refuted"
          else "unknown"
          end
        {
          "status" => status,
          "checked" => status == "checked",
          "refuted" => false,
          "counterexample" => false,
          "fail_closed" => status == "unknown",
          "reason" => status == "unknown" ? "requires_global_linearizability_without_bookmark" : "session_bookmark_present",
          "requires_global_linearizability_without_bookmark" => requires,
          "has_session_bookmark" => has_bookmark,
          "lean_verdict" => verdict,
          "edge_probe_ok" => result["success"],
          "edge_probe_rows" => probe_rows
        }
      end

      def verify_certificate(dir, filename, source, expected_theorems: nil)
        FileUtils.mkdir_p(dir)
        unless source.is_a?(String) && !source.empty?
          return { "file" => filename, "status" => "unknown", "reason" => "empty_certificate_source" }
        end
        if source.match?(FORBIDDEN_CERTIFICATE_TOKENS) || source.match?(/^\s*axiom\b/)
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
          "reason" => CloudflareD1Sync.redact("certificate_verification_failed: #{error.class}: #{error.message}")
        }
      end

      def generate_certificate(report, dir)
        concrete = CONCRETE_THEOREMS.fetch(@scenario)
        expected = LEAN_THEOREMS + [concrete]
        source = lean(report)
        verify_certificate(dir, CERT_FILENAME, source, expected_theorems: expected)
          .merge("concrete_theorem" => concrete)
      rescue StandardError => error
        {
          "file" => CERT_FILENAME,
          "status" => "unknown",
          "reason" => CloudflareD1Sync.redact("certificate_generation_failed: #{error.class}: #{error.message}"),
          "concrete_theorem" => CONCRETE_THEOREMS[@scenario]
        }
      end

      def apply_certificate_status!(report, proof)
        model_status = report["model_status"]
        certificate_status = proof["status"]
        report["status"] =
          if model_status == "unknown"
            "unknown"
          elsif certificate_status == "proved"
            model_status
          elsif certificate_status == "blocked"
            "blocked"
          else
            "unknown"
          end
        report["checked"] = report["status"] == "checked"
        report["refuted"] = report["status"] == "refuted"
        report["counterexample"] = report["status"] == "refuted"
        report
      end

      def lean_nat(value)
        raise ArgumentError, "expected non-negative integer" unless value.is_a?(Integer) && value >= 0

        "(#{value} : Nat)"
      end

      def lean_int(value)
        raise ArgumentError, "expected integer" unless value.is_a?(Integer)

        if value < 0
          "((-#{value.abs}) : Int)"
        else
          "(#{value} : Int)"
        end
      end

      def lean_cert_atomic_batch_rollback(report)
        order_id = lean_nat(report.fetch("order_id"))
        second_id = lean_nat(report.fetch("second_order_id"))
        third_id = lean_nat(report.fetch("third_order_id"))
        valid = lean_int(report.fetch("valid_amount"))
        invalid = lean_int(report.fetch("invalid_amount"))
        <<~LEAN
          theorem concreteAtomicBatchRollback :
              execStmt (D1Stmt.insertOrder #{order_id} #{valid}) D1Db.empty =
                StmtOutcome.committed
                  { orders := [{ id := #{order_id}, amount := #{valid} }],
                    inbox := [], balance := #{valid} } /\\
              execBatch
                [D1Stmt.insertOrder #{second_id} #{valid},
                 D1Stmt.insertOrder #{third_id} #{invalid}]
                { orders := [{ id := #{order_id}, amount := #{valid} }],
                  inbox := [], balance := #{valid} } =
                BatchOutcome.rolledBack
                  { orders := [{ id := #{order_id}, amount := #{valid} }],
                    inbox := [], balance := #{valid} } := by
            decide
        LEAN
      end

      def lean_cert_idempotent_inbox_dedup(report)
        event_id = lean_nat(report.fetch("event_id"))
        delta = lean_int(report.fetch("delta"))
        effects = lean_nat(report.fetch("effects"))
        balance = lean_int(report.fetch("balance"))
        <<~LEAN
          theorem concreteIdempotentInboxAtMostOnce :
              applyEventTwice #{event_id} #{delta} D1Db.empty =
                applyEventOnce #{event_id} #{delta} D1Db.empty /\\
              eventEffectCount #{event_id}
                (applyEventTwice #{event_id} #{delta} D1Db.empty) = 1 /\\
              (applyEventTwice #{event_id} #{delta} D1Db.empty).balance =
                #{delta} /\\
              #{effects} = eventEffectCount #{event_id}
                (applyEventTwice #{event_id} #{delta} D1Db.empty) /\\
              #{balance} = (applyEventTwice #{event_id} #{delta} D1Db.empty).balance := by
            have h := d1_idempotent_inbox_at_most_once #{event_id} #{delta} D1Db.empty
            exact And.intro h.1
              (And.intro h.2.1
                (And.intro h.2.2
                  (And.intro (by decide) (by decide))))
        LEAN
      end

      def lean_cert_recursive_cte_hierarchy(report)
        vertices = report.fetch("lean_model_vertices")
        edges = report.fetch("lean_model_edges")
        root = report.fetch("lean_model_root")
        fuel = report.fetch("lean_model_fuel")
        reached = report.fetch("d1_reached_ids")
        max_depth = report.fetch("d1_max_depth")
        vertices_lean = "[" + vertices.map { |v| lean_nat(v) }.join(", ") + "]"
        edges_lean = "[" + edges.map { |a, b| "(#{lean_nat(a)}, #{lean_nat(b)})" }.join(", ") + "]"
        reached_lean = "[" + reached.map { |v| lean_nat(v) }.join(", ") + "]"

        lines = []
        lines << "def concreteOrgVertices : List Nat := #{vertices_lean}"
        lines << "def concreteOrgEdges : List (Prod Nat Nat) := #{edges_lean}"
        lines << "def concreteOrgRoot : Nat := #{lean_nat(root)}"
        lines << "def concreteOrgFuel : Nat := #{lean_nat(fuel)}"
        lines << "def concreteOrgRank : Nat -> Nat := fun n => n"
        lines << "def concreteD1ReachedIds : List Nat := #{reached_lean}"
        lines << "def concreteD1MaxDepth : Nat := #{lean_nat(max_depth)}"
        lines << ""
        lines << "theorem concreteOrgClosed :"
        lines << "    forall a b : Nat,"
        lines << "      List.Mem (a, b) concreteOrgEdges ->"
        lines << "      List.Mem a concreteOrgVertices ->"
        lines << "      List.Mem b concreteOrgVertices := by"
        lines << "  intro a b hedge _ha"
        lines << "  unfold concreteOrgEdges at hedge"
        lines.concat(closed_list_mem_cases(edges.length))
        lines << ""
        lines << "theorem concreteOrgAcyclic :"
        lines << "    RankedAcyclic concreteOrgRank concreteOrgEdges := by"
        lines << "  unfold RankedAcyclic concreteOrgEdges concreteOrgRank"
        lines << "  intro a b hedge"
        lines.concat(acyclic_list_mem_cases(edges.length))
        lines << ""
        lines << "theorem concreteRecursiveCteHierarchy :"
        lines << "    (forall n : Nat,"
        lines << "      List.Mem n (cteRun concreteOrgEdges concreteOrgFuel [concreteOrgRoot]) ->"
        lines << "      List.Mem n concreteOrgVertices) /\\"
        lines << "    List.Mem concreteOrgRoot"
        lines << "      (cteRun concreteOrgEdges concreteOrgFuel [concreteOrgRoot]) /\\"
        lines << "    concreteD1ReachedIds = #{vertices_lean} /\\"
        lines << "    concreteD1MaxDepth = #{lean_nat(max_depth)} := by"
        lines << "  have hroot : List.Mem concreteOrgRoot concreteOrgVertices := by"
        lines << "    unfold concreteOrgRoot concreteOrgVertices"
        lines << "    apply List.Mem.head"
        lines << "  have hmain := d1_recursive_cte_bounded_termination"
        lines << "    concreteOrgVertices concreteOrgEdges concreteOrgRoot concreteOrgFuel"
        lines << "    concreteOrgRank hroot concreteOrgClosed concreteOrgAcyclic"
        lines << "  exact And.intro hmain.1"
        lines << "    (And.intro hmain.2 (And.intro (by decide) (by decide)))"
        lines.join("\n") + "\n"
      end

      def closed_list_mem_cases(length)
        lines = []
        indent = "  "
        variable = "hedge"
        length.times do |index|
          lines << "#{indent}cases #{variable} with"
          lines << "#{indent}| head =>"
          lines << "#{indent}  unfold concreteOrgVertices"
          lines << "#{indent}  repeat first | apply List.Mem.head | apply List.Mem.tail"
          next_variable = "h#{index + 1}"
          lines << "#{indent}| tail _ #{next_variable} =>"
          indent += "  "
          variable = next_variable
        end
        lines << "#{indent}cases #{variable}"
        lines
      end

      def acyclic_list_mem_cases(length)
        lines = []
        indent = "  "
        variable = "hedge"
        length.times do |index|
          lines << "#{indent}cases #{variable} with"
          lines << "#{indent}| head => decide"
          next_variable = "h#{index + 1}"
          lines << "#{indent}| tail _ #{next_variable} =>"
          indent += "  "
          variable = next_variable
        end
        lines << "#{indent}cases #{variable}"
        lines
      end

      def lean_cert_unbatched_partial_write_counterexample(report)
        first_id = lean_nat(report.fetch("first_order_id"))
        second_id = lean_nat(report.fetch("second_order_id"))
        first_amount = lean_int(report.fetch("first_amount"))
        second_amount = lean_int(report.fetch("second_amount"))
        <<~LEAN
          theorem concreteUnbatchedPartialWriteCounterexample :
              execUnbatched
                [D1Stmt.insertOrder #{first_id} #{first_amount},
                 D1Stmt.insertOrder #{second_id} #{second_amount}]
                D1Db.empty =
                ({ orders := [{ id := #{first_id}, amount := #{first_amount} }],
                   inbox := [], balance := #{first_amount} }, false) /\\
              ({ orders := [{ id := #{first_id}, amount := #{first_amount} }],
                 inbox := [], balance := #{first_amount} } : D1Db) != D1Db.empty /\\
              execBatch
                [D1Stmt.insertOrder #{first_id} #{first_amount},
                 D1Stmt.insertOrder #{second_id} #{second_amount}]
                D1Db.empty =
                BatchOutcome.rolledBack D1Db.empty := by
            decide
        LEAN
      end

      def lean_cert_edge_replica_lag_fail_closed(report)
        requires = report.fetch("requires_global_linearizability_without_bookmark")
        bookmark = report.fetch("has_session_bookmark")
        requires_lit = requires ? "true" : "false"
        bookmark_lit = bookmark ? "true" : "false"
        verdict = report.fetch("lean_verdict")
        if requires
          <<~LEAN
            def concreteRequiresGlobalLinearizabilityWithoutBookmark : Bool := #{requires_lit}
            def concreteHasSessionBookmark : Bool := #{bookmark_lit}

            theorem concreteEdgeReplicaLagFailsClosed :
                classifyD1Query concreteRequiresGlobalLinearizabilityWithoutBookmark
                  concreteHasSessionBookmark = D1Verdict.unknown /\\
                classifyD1Query concreteRequiresGlobalLinearizabilityWithoutBookmark
                  concreteHasSessionBookmark != D1Verdict.proved := by
              exact d1_edge_network_or_replica_lag_remains_unknown
                concreteRequiresGlobalLinearizabilityWithoutBookmark
                concreteHasSessionBookmark rfl
          LEAN
        else
          <<~LEAN
            def concreteRequiresGlobalLinearizabilityWithoutBookmark : Bool := #{requires_lit}
            def concreteHasSessionBookmark : Bool := #{bookmark_lit}

            theorem concreteEdgeReplicaLagFailsClosed :
                classifyD1Query concreteRequiresGlobalLinearizabilityWithoutBookmark
                  concreteHasSessionBookmark = D1Verdict.#{verdict} := by
              decide
          LEAN
        end
      end
    end
  end
end
