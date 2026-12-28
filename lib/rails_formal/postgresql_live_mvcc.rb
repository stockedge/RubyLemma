# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "socket"
require "timeout"
require_relative "gen_audit"

module RailsFormal
  # W207: live PostgreSQL 18.7 MVCC, SSI (SQLSTATE 40001), SELECT ... FOR UPDATE,
  # Rails 8 ActiveRecord SAVEPOINT / ROLLBACK TO SAVEPOINT, CHECK + PL/pgSQL trigger,
  # and honest boundary reporting for uninstalled MySQL / Redis / Kafka backends.
  module PostgresqlLiveMvcc
    SCENARIOS = %w[
      pg_repeatable_read_write_skew_witness
      pg_serializable_ssi_prevents_write_skew
      pg_for_update_and_ar_savepoint
      pg_check_constraint_and_trigger_guard
      external_mysql_redis_not_installed
    ].freeze

    PG_BIN_DIR = "/usr/lib/postgresql/18/bin"
    WSL_DISTRO = "Ubuntu"
    PGDATA_PATTERN = /\A\/tmp\/w207_pg18_[A-Za-z0-9_]+\z/.freeze

    UNINSTALLED_EXTERNAL_BOUNDARIES = {
      "live_mysql_server_execution" => "blocked_not_installed",
      "live_redis_kafka_server_execution" => "blocked_not_installed"
    }.freeze

    class PgNotInstalledError < StandardError; end

    Cluster = Struct.new(
      :host,
      :port,
      :pgdata,
      :user,
      :dbname,
      :pg_version,
      :server_version,
      :pg_bin_dir,
      :stopped,
      keyword_init: true
    )

    module_function

    def pick_free_port
      server = TCPServer.new("127.0.0.1", 0)
      port = server.addr[1]
      server.close
      port
    end

    def run_wsl_bash(script)
      pure_lf = script.gsub("\r\n", "\n")
      pure_lf += "\n" unless pure_lf.end_with?("\n")
      Open3.capture3("wsl", "-d", WSL_DISTRO, "--", "bash", "-s", stdin_data: pure_lf)
    rescue Errno::ENOENT => e
      ["", e.message, nil]
    end

    def pg18_installed?(pg_bin_dir: PG_BIN_DIR)
      probe = "test -x #{pg_bin_dir}/initdb && test -x #{pg_bin_dir}/pg_ctl && test -x #{pg_bin_dir}/postgres"
      _out, _err, status = run_wsl_bash(probe)
      !status.nil? && status.success?
    end

    def load_pg_gem!
      require "pg"
    rescue LoadError => e
      raise PgNotInstalledError, "pg gem not installed: #{e.message}"
    end

    def load_active_record!
      require "active_record"
    rescue LoadError => e
      raise PgNotInstalledError, "active_record gem not installed: #{e.message}"
    end

    def start_ephemeral_pg(pg_bin_dir: PG_BIN_DIR)
      load_pg_gem!
      unless pg18_installed?(pg_bin_dir: pg_bin_dir)
        raise PgNotInstalledError, "PostgreSQL 18 binaries not installed in WSL2 #{WSL_DISTRO}"
      end

      port = pick_free_port
      start_script = [
        "PGDATA=$(mktemp -d /tmp/w207_pg18_XXXXXX)",
        "if #{pg_bin_dir}/initdb -D \"$PGDATA\" -A trust -U postgres --no-locale --encoding=UTF8 >/dev/null 2>&1 && " \
          "#{pg_bin_dir}/pg_ctl -D \"$PGDATA\" -o \"-p #{port} -k $PGDATA -h 127.0.0.1\" -l \"$PGDATA/log\" start >/dev/null 2>&1; then",
        "  printf '%s\\n' \"$PGDATA\"",
        "else",
        "  rm -rf \"$PGDATA\"",
        "  exit 1",
        "fi"
      ].join("\n")

      out, err, status = run_wsl_bash(start_script)
      pgdata = out.strip
      if status.nil? || !status.success? || !PGDATA_PATTERN.match?(pgdata)
        raise PgNotInstalledError, "failed to start ephemeral PostgreSQL 18 cluster: #{err.strip}"
      end

      cluster = Cluster.new(
        host: "127.0.0.1",
        port: port,
        pgdata: pgdata,
        user: "postgres",
        dbname: "postgres",
        pg_bin_dir: pg_bin_dir,
        stopped: false
      )

      begin
        conn = connect_with_retry(cluster)
        begin
          cluster.pg_version = conn.exec("SELECT version()").getvalue(0, 0).to_s
          cluster.server_version = conn.exec("SHOW server_version").getvalue(0, 0).to_s
        ensure
          conn.close rescue nil
        end
        unless cluster.pg_version.include?("PostgreSQL 18")
          raise PgNotInstalledError, "unexpected PostgreSQL version: #{cluster.pg_version}"
        end
        cluster
      rescue StandardError
        stop_ephemeral_pg(cluster)
        raise
      end
    end

    def stop_ephemeral_pg(cluster)
      return if cluster.nil? || cluster.stopped
      pgdata = cluster.pgdata.to_s
      return unless PGDATA_PATTERN.match?(pgdata)

      pg_bin_dir = cluster.pg_bin_dir || PG_BIN_DIR
      stop_script = [
        "#{pg_bin_dir}/pg_ctl -D \"#{pgdata}\" -m immediate stop >/dev/null 2>&1 || true",
        "rm -rf \"#{pgdata}\""
      ].join("\n")
      run_wsl_bash(stop_script)
      cluster.stopped = true
    end

    def with_ephemeral_pg(pg_bin_dir: PG_BIN_DIR)
      cluster = start_ephemeral_pg(pg_bin_dir: pg_bin_dir)
      yield cluster
    ensure
      stop_ephemeral_pg(cluster) if cluster
    end

    def connect_with_retry(cluster, attempts: 20, sleep_sec: 0.1)
      last_error = nil
      attempts.times do
        begin
          return PG.connect(
            host: cluster.host,
            port: cluster.port,
            user: cluster.user,
            dbname: cluster.dbname,
            connect_timeout: 5
          )
        rescue PG::Error => e
          last_error = e
          sleep(sleep_sec)
        end
      end
      raise last_error || PG::ConnectionBad.new("unable to connect to ephemeral PostgreSQL 18")
    end

    def running_w207_pg_processes
      out, _err, status = run_wsl_bash("pgrep -af 'w207_pg18_' || true")
      return [] if status.nil? || !status.success?
      out.lines.map(&:strip).reject { |line| line.empty? || line.include?("pgrep") }
    end

    class Model
      attr_reader :scenario

      def initialize(spec, cluster: nil, pg_bin_dir: PG_BIN_DIR)
        raise ArgumentError, "model must be a JSON object" unless Hash === spec
        @spec = spec
        @shared_cluster = cluster
        @pg_bin_dir = pg_bin_dir
        _found, raw = fetch_first(spec, %w[scenario protocol kind])
        unless String === raw && SCENARIOS.include?(raw)
          raise ArgumentError, "unsupported scenario"
        end
        @scenario = raw
      end

      def run(dir)
        FileUtils.mkdir_p(dir)
        owned_cluster = nil
        active_cluster = @shared_cluster
        begin
          if active_cluster.nil?
            owned_cluster = PostgresqlLiveMvcc.start_ephemeral_pg(pg_bin_dir: @pg_bin_dir)
            active_cluster = owned_cluster
          end
          body = run_scenario(active_cluster)
          boundaries = live_boundaries("executed_live_postgresql_18")
          report = base_report(active_cluster, boundaries).merge(body)
          report["status"] ||= "unknown"
          report["checked"] = false unless report.key?("checked")
          cert = GenAudit.verify(dir, "postgresql_live_mvcc.lean", lean(report))
          report["certificate"] = cert
          if cert["status"] != "proved"
            report["model_status"] = report["status"]
            report["status"] = cert["status"] == "blocked" ? "blocked" : "unknown"
            report["checked"] = false
          end
          report.merge(boundaries).merge("unknowns" => boundaries.dup)
        rescue PgNotInstalledError => e
          boundaries = live_boundaries("blocked_not_installed")
          base_report(nil, boundaries).merge(
            "status" => "unknown",
            "checked" => false,
            "reason" => "blocked_not_installed",
            "blocked" => "blocked_not_installed",
            "detail" => e.message
          ).merge("unknowns" => boundaries.dup)
        rescue StandardError => e
          pg_exec = active_cluster ? "executed_live_postgresql_18" : "blocked_not_installed"
          boundaries = live_boundaries(pg_exec)
          base_report(active_cluster, boundaries).merge(
            "status" => "unknown",
            "checked" => false,
            "reason" => "#{e.class}: #{e.message}"
          ).merge("unknowns" => boundaries.dup)
        ensure
          PostgresqlLiveMvcc.stop_ephemeral_pg(owned_cluster) if owned_cluster
        end
      end

      def lean(report)
        raise ArgumentError, "report must be an object" unless Hash === report
        scenario_name = report.fetch("scenario") { report.fetch("protocol") }
        body =
          case scenario_name
          when "pg_repeatable_read_write_skew_witness"
            lean_repeatable_read_write_skew(report)
          when "pg_serializable_ssi_prevents_write_skew"
            lean_serializable_ssi(report)
          when "pg_for_update_and_ar_savepoint"
            lean_for_update_and_savepoint(report)
          when "pg_check_constraint_and_trigger_guard"
            lean_check_and_trigger(report)
          when "external_mysql_redis_not_installed"
            lean_external_mysql_redis(report)
          else
            raise ArgumentError, "unsupported scenario"
          end
        "#{base_lean}\nopen PostgresqlLiveMvcc\n\n#{body}"
      rescue KeyError, ArgumentError, TypeError, NoMethodError
        "#{base_lean}\nopen PostgresqlLiveMvcc\n\n" \
          "theorem tamperedCertificateRejected : False := by decide +kernel\n"
      end

      private

      def fetch_first(hash, keys)
        keys.each do |key|
          return [true, hash[key]] if hash.key?(key)
          sym = key.to_sym
          return [true, hash[sym]] if hash.key?(sym)
        end
        [false, nil]
      end

      def live_boundaries(pg_status)
        {
          "live_postgresql_server_execution" => pg_status
        }.merge(UNINSTALLED_EXTERNAL_BOUNDARIES)
      end

      def base_report(cluster, boundaries)
        {
          "scenario" => @scenario,
          "protocol" => @scenario,
          "runtime" => "cruby",
          "ruby_engine" => RUBY_ENGINE,
          "ruby_version" => RUBY_VERSION,
          "ruby_platform" => RUBY_PLATFORM,
          "pg_gem_version" => defined?(PG::VERSION) ? PG::VERSION : nil,
          "pg_version" => cluster&.pg_version,
          "server_version" => cluster&.server_version,
          "pg_host" => cluster&.host,
          "pg_port" => cluster&.port
        }.merge(boundaries)
      end

      def base_lean
        @base_lean ||= File.read(
          File.expand_path("../../Rails/PostgresqlLiveMvcc.lean", __dir__),
          encoding: "UTF-8"
        )
      end

      def open_pg(cluster)
        conn = PG.connect(
          host: cluster.host,
          port: cluster.port,
          user: cluster.user,
          dbname: cluster.dbname,
          connect_timeout: 5
        )
        conn.set_notice_receiver { |_| nil }
        conn
      end

      def safe_rollback_and_close(conn)
        return unless conn
        begin
          if !conn.finished? && conn.transaction_status != PG::PQTRANS_IDLE
            conn.exec("ROLLBACK")
          end
        rescue StandardError
          nil
        end
        begin
          conn.close unless conn.finished?
        rescue StandardError
          nil
        end
      end

      def run_scenario(cluster)
        case @scenario
        when "pg_repeatable_read_write_skew_witness"
          scenario_repeatable_read_write_skew(cluster)
        when "pg_serializable_ssi_prevents_write_skew"
          scenario_serializable_ssi(cluster)
        when "pg_for_update_and_ar_savepoint"
          scenario_for_update_and_ar_savepoint(cluster)
        when "pg_check_constraint_and_trigger_guard"
          scenario_check_constraint_and_trigger(cluster)
        when "external_mysql_redis_not_installed"
          scenario_external_mysql_redis(cluster)
        else
          raise ArgumentError, "unsupported scenario"
        end
      end

      # ------------------------------------------------------------------
      # Scenario 1: PostgreSQL REPEATABLE READ write skew witness
      # ------------------------------------------------------------------
      def scenario_repeatable_read_write_skew(cluster)
        setup = open_pg(cluster)
        c1 = nil
        c2 = nil
        begin
          setup.exec("DROP TABLE IF EXISTS doctors CASCADE")
          setup.exec("CREATE TABLE doctors (name TEXT PRIMARY KEY, on_call BOOLEAN NOT NULL)")
          setup.exec("INSERT INTO doctors (name, on_call) VALUES ('alice', true), ('bob', true)")
          initial_count = setup.exec("SELECT COUNT(*)::int FROM doctors WHERE on_call = true").getvalue(0, 0).to_i

          c1 = open_pg(cluster)
          c2 = open_pg(cluster)

          c1.exec("BEGIN ISOLATION LEVEL REPEATABLE READ")
          iso1 = c1.exec("SHOW transaction_isolation").getvalue(0, 0).to_s
          t1_read = c1.exec("SELECT COUNT(*)::int FROM doctors WHERE on_call = true").getvalue(0, 0).to_i

          c2.exec("BEGIN ISOLATION LEVEL REPEATABLE READ")
          iso2 = c2.exec("SHOW transaction_isolation").getvalue(0, 0).to_s
          t2_read = c2.exec("SELECT COUNT(*)::int FROM doctors WHERE on_call = true").getvalue(0, 0).to_i

          c1.exec("UPDATE doctors SET on_call = false WHERE name = 'alice'") if t1_read >= 2
          c2.exec("UPDATE doctors SET on_call = false WHERE name = 'bob'") if t2_read >= 2

          c1.exec("COMMIT")
          t1_committed = true
          c2.exec("COMMIT")
          t2_committed = true

          final_count = setup.exec("SELECT COUNT(*)::int FROM doctors WHERE on_call = true").getvalue(0, 0).to_i
          rows = setup.exec("SELECT name, on_call FROM doctors ORDER BY name").map do |row|
            [row["name"], row["on_call"] == "t" || row["on_call"] == true]
          end

          refuted = initial_count == 2 && t1_read == 2 && t2_read == 2 &&
            t1_committed && t2_committed && final_count == 0
          {
            "status" => refuted ? "refuted" : "unknown",
            "checked" => false,
            "refuted" => refuted,
            "counterexample" => refuted,
            "isolation_level_t1" => iso1,
            "isolation_level_t2" => iso2,
            "invariant" => "on_call_count >= 1",
            "initial_on_call_count" => initial_count,
            "t1_read_on_call_count" => t1_read,
            "t2_read_on_call_count" => t2_read,
            "t1_committed" => t1_committed,
            "t2_committed" => t2_committed,
            "final_on_call_count" => final_count,
            "final_doctors" => rows,
            "invariant_holds_initial" => initial_count >= 1,
            "invariant_holds_final" => final_count >= 1,
            "invariant_violated" => final_count < 1,
            "write_skew_witness" => refuted
          }
        ensure
          safe_rollback_and_close(c1)
          safe_rollback_and_close(c2)
          safe_rollback_and_close(setup)
        end
      end

      # ------------------------------------------------------------------
      # Scenario 2: PostgreSQL SERIALIZABLE (SSI) blocks write skew
      # ------------------------------------------------------------------
      def scenario_serializable_ssi(cluster)
        setup = open_pg(cluster)
        c1 = nil
        c2 = nil
        begin
          setup.exec("DROP TABLE IF EXISTS doctors CASCADE")
          setup.exec("CREATE TABLE doctors (name TEXT PRIMARY KEY, on_call BOOLEAN NOT NULL)")
          setup.exec("INSERT INTO doctors (name, on_call) VALUES ('alice', true), ('bob', true)")
          initial_count = setup.exec("SELECT COUNT(*)::int FROM doctors WHERE on_call = true").getvalue(0, 0).to_i

          c1 = open_pg(cluster)
          c2 = open_pg(cluster)

          c1.exec("BEGIN ISOLATION LEVEL SERIALIZABLE")
          iso1 = c1.exec("SHOW transaction_isolation").getvalue(0, 0).to_s
          t1_read = c1.exec("SELECT COUNT(*)::int FROM doctors WHERE on_call = true").getvalue(0, 0).to_i

          c2.exec("BEGIN ISOLATION LEVEL SERIALIZABLE")
          iso2 = c2.exec("SHOW transaction_isolation").getvalue(0, 0).to_s
          t2_read = c2.exec("SELECT COUNT(*)::int FROM doctors WHERE on_call = true").getvalue(0, 0).to_i

          c1.exec("UPDATE doctors SET on_call = false WHERE name = 'alice'") if t1_read >= 2
          c2.exec("UPDATE doctors SET on_call = false WHERE name = 'bob'") if t2_read >= 2

          c1.exec("COMMIT")
          t1_committed = true

          t2_committed = false
          ssi_error_class = nil
          ssi_sqlstate = nil
          ssi_error_message = nil
          begin
            c2.exec("COMMIT")
            t2_committed = true
          rescue PG::TRSerializationFailure => e
            ssi_error_class = e.class.name
            ssi_sqlstate = e.result&.error_field(PG::PG_DIAG_SQLSTATE)
            ssi_error_message = e.message.lines.first.to_s.strip
            c2.exec("ROLLBACK") rescue nil
          end

          final_count = setup.exec("SELECT COUNT(*)::int FROM doctors WHERE on_call = true").getvalue(0, 0).to_i
          rows = setup.exec("SELECT name, on_call FROM doctors ORDER BY name").map do |row|
            [row["name"], row["on_call"] == "t" || row["on_call"] == true]
          end

          t2_aborted_ssi = !t2_committed &&
            ssi_error_class == "PG::TRSerializationFailure" &&
            ssi_sqlstate == "40001"
          checked = initial_count == 2 && t1_read == 2 && t2_read == 2 &&
            t1_committed && t2_aborted_ssi && final_count == 1
          {
            "status" => checked ? "checked" : "unknown",
            "checked" => checked,
            "isolation_level_t1" => iso1,
            "isolation_level_t2" => iso2,
            "invariant" => "on_call_count >= 1",
            "initial_on_call_count" => initial_count,
            "t1_read_on_call_count" => t1_read,
            "t2_read_on_call_count" => t2_read,
            "t1_committed" => t1_committed,
            "t2_committed" => t2_committed,
            "t2_aborted_ssi" => t2_aborted_ssi,
            "ssi_error_class" => ssi_error_class,
            "ssi_sqlstate" => ssi_sqlstate,
            "ssi_error_message" => ssi_error_message,
            "final_on_call_count" => final_count,
            "final_doctors" => rows,
            "invariant_preserved" => final_count >= 1
          }
        ensure
          safe_rollback_and_close(c1)
          safe_rollback_and_close(c2)
          safe_rollback_and_close(setup)
        end
      end

      # ------------------------------------------------------------------
      # Scenario 3: Rails 8 ActiveRecord FOR UPDATE + SAVEPOINT
      # ------------------------------------------------------------------
      def ensure_active_record_models!
        PostgresqlLiveMvcc.load_active_record!
        unless PostgresqlLiveMvcc.const_defined?(:LiveArRecord, false)
          base = Class.new(ActiveRecord::Base) do
            self.abstract_class = true
          end
          PostgresqlLiveMvcc.const_set(:LiveArRecord, base)
        end
        ar_base = PostgresqlLiveMvcc.const_get(:LiveArRecord, false)
        unless PostgresqlLiveMvcc.const_defined?(:LiveArAccount, false)
          acct = Class.new(ar_base) do
            self.table_name = "w207_ar_accounts"
          end
          PostgresqlLiveMvcc.const_set(:LiveArAccount, acct)
        end
        unless PostgresqlLiveMvcc.const_defined?(:LiveArAudit, false)
          aud = Class.new(ar_base) do
            self.table_name = "w207_ar_audits"
          end
          PostgresqlLiveMvcc.const_set(:LiveArAudit, aud)
        end
        [
          ar_base,
          PostgresqlLiveMvcc.const_get(:LiveArAccount, false),
          PostgresqlLiveMvcc.const_get(:LiveArAudit, false)
        ]
      end

      def scenario_for_update_and_ar_savepoint(cluster)
        ar_base, account_model, audit_model = ensure_active_record_models!

        sql_log = []
        sql_mutex = Mutex.new
        subscriber = ActiveSupport::Notifications.subscribe("sql.active_record") do |_name, _start, _finish, _id, payload|
          sql = payload[:sql].to_s
          sql_mutex.synchronize { sql_log << sql }
        end

        begin
          ar_base.establish_connection(
            adapter: "postgresql",
            host: cluster.host,
            port: cluster.port,
            username: cluster.user,
            database: cluster.dbname,
            pool: 5,
            checkout_timeout: 5,
            min_messages: "warning"
          )

          adapter_name = ar_base.connection.adapter_name
          ar_pg_version = ar_base.connection.select_value("SELECT version()").to_s

          ar_base.connection.execute("DROP TABLE IF EXISTS w207_ar_accounts CASCADE")
          ar_base.connection.execute(<<~SQL)
            CREATE TABLE w207_ar_accounts (
              id SERIAL PRIMARY KEY,
              name TEXT UNIQUE NOT NULL,
              balance INTEGER NOT NULL
            )
          SQL
          ar_base.connection.execute("DROP TABLE IF EXISTS w207_ar_audits CASCADE")
          ar_base.connection.execute(<<~SQL)
            CREATE TABLE w207_ar_audits (
              id SERIAL PRIMARY KEY,
              label TEXT NOT NULL,
              amount INTEGER NOT NULL
            )
          SQL
          account_model.reset_column_information
          audit_model.reset_column_information

          account_model.create!(name: "checking", balance: 100)
          account_model.create!(name: "savings", balance: 20)

          # Part A: Two concurrent ActiveRecord transactions using SELECT ... FOR UPDATE
          lock_held = Queue.new
          t2_observed_src = nil
          t2_waited_ms = 0.0

          t1 = Thread.new do
            ar_base.connection_pool.with_connection do
              ar_base.transaction do
                rows = account_model.where(name: %w[checking savings]).order(:name).lock("FOR UPDATE").to_a
                checking = rows.find { |r| r.name == "checking" }
                savings = rows.find { |r| r.name == "savings" }
                lock_held << true
                sleep(0.08)
                checking.update!(balance: checking.balance - 30)
                savings.update!(balance: savings.balance + 30)
              end
            end
          end

          t2 = Thread.new do
            lock_held.pop
            started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
            ar_base.connection_pool.with_connection do
              ar_base.transaction do
                rows = account_model.where(name: %w[checking savings]).order(:name).lock("FOR UPDATE").to_a
                t2_waited_ms = ((Process.clock_gettime(Process::CLOCK_MONOTONIC) - started) * 1000.0).round(2)
                checking = rows.find { |r| r.name == "checking" }
                savings = rows.find { |r| r.name == "savings" }
                t2_observed_src = checking.balance
                checking.update!(balance: checking.balance - 25)
                savings.update!(balance: savings.balance + 25)
              end
            end
          end

          t1.join
          t2.join

          final_checking = account_model.find_by!(name: "checking").balance
          final_savings = account_model.find_by!(name: "savings").balance
          total_balance = final_checking + final_savings

          # Part B: ActiveRecord SAVEPOINT / ROLLBACK TO SAVEPOINT
          ar_base.transaction do
            audit_model.create!(label: "outer_before", amount: 100)
            ar_base.transaction(requires_new: true) do
              audit_model.create!(label: "inner_rolled_back", amount: 999)
              raise ActiveRecord::Rollback
            end
            audit_model.create!(label: "outer_after", amount: 200)
          end

          committed_audits = audit_model.order(:id).pluck(:label, :amount)
          committed_amounts = committed_audits.map(&:last)

          for_update_seen = sql_mutex.synchronize { sql_log.any? { |q| q.include?("FOR UPDATE") } }
          savepoint_seen = sql_mutex.synchronize { sql_log.any? { |q| /\bSAVEPOINT\b/i.match?(q) } }
          rollback_sp_seen = sql_mutex.synchronize { sql_log.any? { |q| /\bROLLBACK TO SAVEPOINT\b/i.match?(q) } }

          for_update_ok = final_checking == 45 && final_savings == 75 &&
            total_balance == 120 && t2_observed_src == 70 && for_update_seen
          savepoint_ok = committed_audits == [["outer_before", 100], ["outer_after", 200]] &&
            savepoint_seen && rollback_sp_seen
          checked = for_update_ok && savepoint_ok && adapter_name.downcase.include?("postgre")

          {
            "status" => checked ? "checked" : "unknown",
            "checked" => checked,
            "active_record_version" => ActiveRecord::VERSION::STRING,
            "active_record_adapter" => adapter_name,
            "ar_pg_version" => ar_pg_version,
            "initial_src" => 100,
            "initial_dst" => 20,
            "transfer_1" => 30,
            "transfer_2" => 25,
            "t2_observed_src_after_t1_lock" => t2_observed_src,
            "t2_lock_wait_ms" => t2_waited_ms,
            "final_src" => final_checking,
            "final_dst" => final_savings,
            "final_total_balance" => total_balance,
            "for_update_sql_observed" => for_update_seen,
            "for_update_serialized" => for_update_ok,
            "savepoint_sql_observed" => savepoint_seen,
            "rollback_to_savepoint_sql_observed" => rollback_sp_seen,
            "outer_audit_rows" => committed_audits,
            "outer_audit_amounts" => committed_amounts,
            "inner_rollback_discarded" => !committed_audits.any? { |label, _| label == "inner_rolled_back" },
            "savepoint_preserved_outer" => savepoint_ok
          }
        ensure
          ActiveSupport::Notifications.unsubscribe(subscriber) if subscriber
          begin
            ar_base.connection_pool.disconnect!
          rescue StandardError
            nil
          end
        end
      end

      # ------------------------------------------------------------------
      # Scenario 4: CHECK (amount >= 0) + BEFORE INSERT PL/pgSQL trigger
      # ------------------------------------------------------------------
      def scenario_check_constraint_and_trigger(cluster)
        conn = open_pg(cluster)
        begin
          conn.exec("DROP TABLE IF EXISTS ledger_check_only CASCADE")
          conn.exec("DROP TABLE IF EXISTS ledger_with_trigger CASCADE")
          conn.exec("DROP FUNCTION IF EXISTS reject_negative_ledger_amount() CASCADE")

          conn.exec(<<~SQL)
            CREATE TABLE ledger_check_only (
              id SERIAL PRIMARY KEY,
              label TEXT NOT NULL,
              amount INTEGER NOT NULL CHECK (amount >= 0)
            )
          SQL

          conn.exec(<<~SQL)
            CREATE TABLE ledger_with_trigger (
              id SERIAL PRIMARY KEY,
              label TEXT NOT NULL,
              amount INTEGER NOT NULL CHECK (amount >= 0)
            )
          SQL

          conn.exec(<<~SQL)
            CREATE OR REPLACE FUNCTION reject_negative_ledger_amount()
            RETURNS trigger AS $$
            BEGIN
              IF NEW.amount < 0 THEN
                RAISE EXCEPTION 'negative ledger amount rejected: %', NEW.amount
                  USING ERRCODE = 'P0001';
              END IF;
              RETURN NEW;
            END;
            $$ LANGUAGE plpgsql
          SQL

          conn.exec(<<~SQL)
            CREATE TRIGGER trg_reject_negative_ledger_amount
              BEFORE INSERT ON ledger_with_trigger
              FOR EACH ROW EXECUTE FUNCTION reject_negative_ledger_amount()
          SQL

          conn.exec("INSERT INTO ledger_check_only (label, amount) VALUES ('deposit', 50)")
          conn.exec("INSERT INTO ledger_with_trigger (label, amount) VALUES ('deposit', 50)")

          check_err_class = nil
          check_sqlstate = nil
          begin
            conn.exec("INSERT INTO ledger_check_only (label, amount) VALUES ('bad_check', -10)")
          rescue PG::CheckViolation => e
            check_err_class = e.class.name
            check_sqlstate = e.result&.error_field(PG::PG_DIAG_SQLSTATE)
          end

          trigger_err_class = nil
          trigger_sqlstate = nil
          begin
            conn.exec("INSERT INTO ledger_with_trigger (label, amount) VALUES ('bad_trigger', -25)")
          rescue PG::RaiseException => e
            trigger_err_class = e.class.name
            trigger_sqlstate = e.result&.error_field(PG::PG_DIAG_SQLSTATE)
          end

          check_amounts = conn.exec("SELECT amount FROM ledger_check_only ORDER BY id").map { |r| r["amount"].to_i }
          trigger_amounts = conn.exec("SELECT amount FROM ledger_with_trigger ORDER BY id").map { |r| r["amount"].to_i }

          check_rejected = check_err_class == "PG::CheckViolation" && check_sqlstate == "23514"
          trigger_rejected = trigger_err_class == "PG::RaiseException" && trigger_sqlstate == "P0001"
          all_nonneg = (check_amounts + trigger_amounts).all? { |a| a >= 0 }
          checked = check_rejected && trigger_rejected &&
            check_amounts == [50] && trigger_amounts == [50] && all_nonneg

          {
            "status" => checked ? "checked" : "unknown",
            "checked" => checked,
            "valid_amount" => 50,
            "rejected_check_amount" => -10,
            "rejected_trigger_amount" => -25,
            "check_rejected" => check_rejected,
            "check_error_class" => check_err_class,
            "check_sqlstate" => check_sqlstate,
            "trigger_rejected" => trigger_rejected,
            "trigger_error_class" => trigger_err_class,
            "trigger_sqlstate" => trigger_sqlstate,
            "check_table_amounts" => check_amounts,
            "trigger_table_amounts" => trigger_amounts,
            "all_amounts_nonneg" => all_nonneg
          }
        ensure
          conn.close rescue nil
        end
      end

      # ------------------------------------------------------------------
      # Scenario 5: Honest status for uninstalled MySQL / Redis / Kafka
      # ------------------------------------------------------------------
      def scenario_external_mysql_redis(cluster)
        conn = open_pg(cluster)
        live_probe = begin
          conn.exec("SELECT 1").getvalue(0, 0).to_i == 1
        ensure
          conn.close rescue nil
        end

        {
          "status" => "unknown",
          "checked" => false,
          "reason" => "blocked_not_installed",
          "blocked" => "blocked_not_installed",
          "postgresql_18_live" => live_probe,
          "mysql_installed" => false,
          "redis_installed" => false,
          "kafka_installed" => false,
          "blocked_backends" => %w[mysql redis kafka],
          "attempted_mysql_execution" => false,
          "attempted_redis_kafka_execution" => false
        }
      end

      # ------------------------------------------------------------------
      # Lean certificate generators
      # ------------------------------------------------------------------
      def lean_bool(value, name)
        unless value == true || value == false
          raise ArgumentError, "#{name} must be boolean"
        end
        value ? "true" : "false"
      end

      def lean_nat(value, name)
        unless Integer === value && value >= 0
          raise ArgumentError, "#{name} must be a natural"
        end
        "(#{value} : Nat)"
      end

      def lean_int(value, name)
        raise ArgumentError, "#{name} must be an integer" unless Integer === value
        "(#{value} : Int)"
      end

      def lean_nat_list(values, name)
        raise ArgumentError, "#{name} must be an array" unless Array === values
        "[#{values.map { |v| lean_nat(v, name) }.join(', ')}]"
      end

      def lean_string(value, name)
        raise ArgumentError, "#{name} must be a string" unless String === value
        raise ArgumentError, "#{name} must be printable ASCII" unless /\A[A-Za-z0-9_.:-]+\z/.match?(value)
        "\"#{value}\""
      end

      def lean_repeatable_read_write_skew(report)
        init_cnt = report.fetch("initial_on_call_count")
        t1_read = report.fetch("t1_read_on_call_count")
        t2_read = report.fetch("t2_read_on_call_count")
        final_cnt = report.fetch("final_on_call_count")
        t1_comm = lean_bool(report.fetch("t1_committed"), "t1_committed")
        t2_comm = lean_bool(report.fetch("t2_committed"), "t2_committed")
        violated = lean_bool(report.fetch("invariant_violated"), "invariant_violated")
        refuted = lean_bool(report.fetch("refuted"), "refuted")
        <<~LEAN
          def concreteInitialOnCall : Nat := #{lean_nat(init_cnt, 'initial_on_call_count')}
          def concreteT1ReadCount : Nat := #{lean_nat(t1_read, 't1_read_on_call_count')}
          def concreteT2ReadCount : Nat := #{lean_nat(t2_read, 't2_read_on_call_count')}
          def concreteFinalOnCall : Nat := #{lean_nat(final_cnt, 'final_on_call_count')}
          def concreteT1Committed : Bool := #{t1_comm}
          def concreteT2Committed : Bool := #{t2_comm}
          def concreteInvariantViolated : Bool := #{violated}
          def concreteRefuted : Bool := #{refuted}

          theorem concretePgRepeatableReadWriteSkew :
              concreteInitialOnCall = 2 /\\
              concreteT1ReadCount = 2 /\\
              concreteT2ReadCount = 2 /\\
              concreteFinalOnCall = 0 /\\
              concreteT1Committed = true /\\
              concreteT2Committed = true /\\
              concreteInvariantViolated = true /\\
              concreteRefuted = true := by decide +kernel

          theorem concretePgRepeatableReadCounterexample :
              repeatableReadAdmits txnAliceOffCall txnBobOffCall /\\
              onCallCount initialOnCall = 2 /\\
              onCallCount writeSkewFinalState = 0 /\\
              Not (onCallInvariant writeSkewFinalState) :=
            pg_repeatable_read_write_skew_counterexample
        LEAN
      end

      def lean_serializable_ssi(report)
        init_cnt = report.fetch("initial_on_call_count")
        final_cnt = report.fetch("final_on_call_count")
        sqlstate = report.fetch("ssi_sqlstate")
        t1_comm = lean_bool(report.fetch("t1_committed"), "t1_committed")
        t2_comm = lean_bool(report.fetch("t2_committed"), "t2_committed")
        t2_aborted = lean_bool(report.fetch("t2_aborted_ssi"), "t2_aborted_ssi")
        preserved = lean_bool(report.fetch("invariant_preserved"), "invariant_preserved")
        checked = lean_bool(report.fetch("checked"), "checked")
        <<~LEAN
          def concreteSsiInitialOnCall : Nat := #{lean_nat(init_cnt, 'initial_on_call_count')}
          def concreteSsiFinalOnCall : Nat := #{lean_nat(final_cnt, 'final_on_call_count')}
          def concreteSsiSqlstate : String := #{lean_string(sqlstate, 'ssi_sqlstate')}
          def concreteSsiT1Committed : Bool := #{t1_comm}
          def concreteSsiT2Committed : Bool := #{t2_comm}
          def concreteSsiT2Aborted : Bool := #{t2_aborted}
          def concreteSsiInvariantPreserved : Bool := #{preserved}
          def concreteChecked : Bool := #{checked}

          theorem concretePgSerializableSsi :
              concreteSsiInitialOnCall = 2 /\\
              concreteSsiFinalOnCall = 1 /\\
              concreteSsiSqlstate = "40001" /\\
              concreteSsiT1Committed = true /\\
              concreteSsiT2Committed = false /\\
              concreteSsiT2Aborted = true /\\
              concreteSsiInvariantPreserved = true /\\
              concreteChecked = true := by decide +kernel

          theorem concretePgSerializableSsiProof :
              ssiExecuteSecond txnAliceOffCall txnBobOffCall =
                SsiOutcome.abortedSerializationFailure "40001"
                  (applyPgTxn initialOnCall txnAliceOffCall) /\\
              ssiSqlState (ssiExecuteSecond txnAliceOffCall txnBobOffCall) = some "40001" /\\
              onCallInvariant (ssiResultState (ssiExecuteSecond txnAliceOffCall txnBobOffCall)) :=
            pg_serializable_ssi_blocks_write_skew
              txnAliceOffCall txnBobOffCall concrete_doctor_cycle concrete_alice_preserves_oncall
        LEAN
      end

      def lean_for_update_and_savepoint(report)
        init_src = report.fetch("initial_src")
        init_dst = report.fetch("initial_dst")
        a1 = report.fetch("transfer_1")
        a2 = report.fetch("transfer_2")
        final_src = report.fetch("final_src")
        final_dst = report.fetch("final_dst")
        total = report.fetch("final_total_balance")
        t2_obs = report.fetch("t2_observed_src_after_t1_lock")
        outer_amounts = report.fetch("outer_audit_amounts")
        fu_seen = lean_bool(report.fetch("for_update_sql_observed"), "for_update_sql_observed")
        sp_seen = lean_bool(report.fetch("savepoint_sql_observed"), "savepoint_sql_observed")
        rb_seen = lean_bool(report.fetch("rollback_to_savepoint_sql_observed"), "rollback_to_savepoint_sql_observed")
        checked = lean_bool(report.fetch("checked"), "checked")
        <<~LEAN
          def concreteInitAcc : AccountPair :=
            { src := #{lean_nat(init_src, 'initial_src')}, dst := #{lean_nat(init_dst, 'initial_dst')} }
          def concreteTransfer1 : Nat := #{lean_nat(a1, 'transfer_1')}
          def concreteTransfer2 : Nat := #{lean_nat(a2, 'transfer_2')}
          def concreteFinalSrc : Nat := #{lean_nat(final_src, 'final_src')}
          def concreteFinalDst : Nat := #{lean_nat(final_dst, 'final_dst')}
          def concreteTotalBalance : Nat := #{lean_nat(total, 'final_total_balance')}
          def concreteT2ObservedSrc : Nat := #{lean_nat(t2_obs, 't2_observed_src_after_t1_lock')}
          def concreteOuterAuditAmounts : List Nat := #{lean_nat_list(outer_amounts, 'outer_audit_amounts')}
          def concreteForUpdateSql : Bool := #{fu_seen}
          def concreteSavepointSql : Bool := #{sp_seen}
          def concreteRollbackSavepointSql : Bool := #{rb_seen}
          def concreteChecked : Bool := #{checked}

          theorem concretePgForUpdateAndSavepoint :
              (serializedForUpdate concreteInitAcc concreteTransfer1 concreteTransfer2).src =
                concreteFinalSrc /\\
              (serializedForUpdate concreteInitAcc concreteTransfer1 concreteTransfer2).dst =
                concreteFinalDst /\\
              concreteFinalSrc + concreteFinalDst = concreteTotalBalance /\\
              concreteT2ObservedSrc = 70 /\\
              concreteOuterAuditAmounts = [100, 200] /\\
              concreteForUpdateSql = true /\\
              concreteSavepointSql = true /\\
              concreteRollbackSavepointSql = true /\\
              concreteChecked = true := by decide +kernel

          theorem concretePgForUpdateProof :
              (serializedForUpdate concreteInitAcc concreteTransfer1 concreteTransfer2).src =
                concreteInitAcc.src - concreteTransfer1 - concreteTransfer2 /\\
              (serializedForUpdate concreteInitAcc concreteTransfer1 concreteTransfer2).dst =
                concreteInitAcc.dst + concreteTransfer1 + concreteTransfer2 /\\
              (serializedForUpdate concreteInitAcc concreteTransfer1 concreteTransfer2).src +
                (serializedForUpdate concreteInitAcc concreteTransfer1 concreteTransfer2).dst =
                concreteInitAcc.src + concreteInitAcc.dst /\\
              (concreteTransfer1 > 0 ->
                (serializedForUpdate concreteInitAcc concreteTransfer1 concreteTransfer2).dst !=
                  (lostUpdateOverwrite concreteInitAcc concreteTransfer2).dst) :=
            pg_select_for_update_row_lock_prevents_lost_update
              concreteInitAcc concreteTransfer1 concreteTransfer2 (by decide)

          theorem concretePgSavepointProof :
              txCommit (txRollbackToSavepoint
                (applyInserts [999] (txSavepoint (applyInserts [100] (txBegin []))))) =
              txCommit (applyInserts [100] (txBegin [])) :=
            pg_savepoint_rollback_preserves_outer_tx [] [100] [999]
        LEAN
      end

      def lean_check_and_trigger(report)
        valid_amt = report.fetch("valid_amount")
        bad_chk = report.fetch("rejected_check_amount")
        bad_trg = report.fetch("rejected_trigger_amount")
        chk_sqlstate = report.fetch("check_sqlstate")
        trg_sqlstate = report.fetch("trigger_sqlstate")
        chk_rej = lean_bool(report.fetch("check_rejected"), "check_rejected")
        trg_rej = lean_bool(report.fetch("trigger_rejected"), "trigger_rejected")
        all_nn = lean_bool(report.fetch("all_amounts_nonneg"), "all_amounts_nonneg")
        checked = lean_bool(report.fetch("checked"), "checked")
        <<~LEAN
          def concreteValidAmount : Int := #{lean_int(valid_amt, 'valid_amount')}
          def concreteRejectedCheckAmount : Int := #{lean_int(bad_chk, 'rejected_check_amount')}
          def concreteRejectedTriggerAmount : Int := #{lean_int(bad_trg, 'rejected_trigger_amount')}
          def concreteCheckSqlstate : String := #{lean_string(chk_sqlstate, 'check_sqlstate')}
          def concreteTriggerSqlstate : String := #{lean_string(trg_sqlstate, 'trigger_sqlstate')}
          def concreteCheckRejected : Bool := #{chk_rej}
          def concreteTriggerRejected : Bool := #{trg_rej}
          def concreteAllNonNeg : Bool := #{all_nn}
          def concreteChecked : Bool := #{checked}

          theorem concretePgCheckAndTrigger :
              concreteCheckSqlstate = "23514" /\\
              concreteTriggerSqlstate = "P0001" /\\
              pgInsertWithCheckOnly [concreteValidAmount] concreteRejectedCheckAmount =
                InsertResult.rejectedCheckViolation /\\
              pgInsertWithTriggerAndCheck [concreteValidAmount] concreteRejectedTriggerAmount =
                InsertResult.rejectedTriggerException /\\
              concreteCheckRejected = true /\\
              concreteTriggerRejected = true /\\
              concreteAllNonNeg = true /\\
              concreteChecked = true := by decide +kernel

          theorem concretePgNonNegLedgerProof :
              AllNonNeg (resultLedger [(50 : Int)]
                (pgInsertWithTriggerAndCheck [(50 : Int)] (-25 : Int))) /\\
              AllNonNeg (resultLedger [(50 : Int)]
                (pgInsertWithCheckOnly [(50 : Int)] (-25 : Int))) /\\
              ((-25 : Int) < 0 ->
                pgInsertWithTriggerAndCheck [(50 : Int)] (-25 : Int) =
                  InsertResult.rejectedTriggerException /\\
                pgInsertWithCheckOnly [(50 : Int)] (-25 : Int) =
                  InsertResult.rejectedCheckViolation /\\
                resultLedger [(50 : Int)]
                  (pgInsertWithTriggerAndCheck [(50 : Int)] (-25 : Int)) = [(50 : Int)] /\\
                resultLedger [(50 : Int)]
                  (pgInsertWithCheckOnly [(50 : Int)] (-25 : Int)) = [(50 : Int)]) :=
            pg_check_constraint_and_trigger_enforces_nonneg [(50 : Int)] (-25 : Int) (by
              intro a ha
              cases ha with
              | head => decide
              | tail _ htail => cases htail)
        LEAN
      end

      def lean_external_mysql_redis(report)
        reason = report.fetch("reason")
        raise ArgumentError, "unexpected external reason" unless reason == "blocked_not_installed"
        pg_live = lean_bool(report.fetch("postgresql_18_live"), "postgresql_18_live")
        mysql_inst = lean_bool(report.fetch("mysql_installed"), "mysql_installed")
        redis_inst = lean_bool(report.fetch("redis_installed"), "redis_installed")
        kafka_inst = lean_bool(report.fetch("kafka_installed"), "kafka_installed")
        <<~LEAN
          def concretePg18Live : Bool := #{pg_live}
          def concreteMysqlInstalled : Bool := #{mysql_inst}
          def concreteRedisInstalled : Bool := #{redis_inst}
          def concreteKafkaInstalled : Bool := #{kafka_inst}

          theorem concreteExternalFlags :
              concretePg18Live = true /\\
              concreteMysqlInstalled = false /\\
              concreteRedisInstalled = false /\\
              concreteKafkaInstalled = false /\\
              liveBackendVerdict LiveDbBackend.postgresql18 =
                LiveExecutionVerdict.executedLivePostgresql18 := by decide +kernel

          theorem concreteMysqlBlocked :
              (liveBackendVerdict LiveDbBackend.mysql = LiveExecutionVerdict.blockedNotInstalled \\/
               liveBackendVerdict LiveDbBackend.mysql = LiveExecutionVerdict.unknown) /\\
              Not (liveBackendVerdict LiveDbBackend.mysql =
                LiveExecutionVerdict.executedLivePostgresql18) :=
            uninstalled_mysql_redis_kafka_remains_blocked_or_unknown LiveDbBackend.mysql True.intro

          theorem concreteRedisBlocked :
              (liveBackendVerdict LiveDbBackend.redis = LiveExecutionVerdict.blockedNotInstalled \\/
               liveBackendVerdict LiveDbBackend.redis = LiveExecutionVerdict.unknown) /\\
              Not (liveBackendVerdict LiveDbBackend.redis =
                LiveExecutionVerdict.executedLivePostgresql18) :=
            uninstalled_mysql_redis_kafka_remains_blocked_or_unknown LiveDbBackend.redis True.intro

          theorem concreteKafkaBlocked :
              (liveBackendVerdict LiveDbBackend.kafka = LiveExecutionVerdict.blockedNotInstalled \\/
               liveBackendVerdict LiveDbBackend.kafka = LiveExecutionVerdict.unknown) /\\
              Not (liveBackendVerdict LiveDbBackend.kafka =
                LiveExecutionVerdict.executedLivePostgresql18) :=
            uninstalled_mysql_redis_kafka_remains_blocked_or_unknown LiveDbBackend.kafka True.intro
        LEAN
      end
    end

    def new(spec, options = {})
      Model.new(
        spec,
        cluster: options[:cluster],
        pg_bin_dir: options.fetch(:pg_bin_dir, PG_BIN_DIR)
      )
    end

    def run(spec, dir, cluster: nil, pg_bin_dir: PG_BIN_DIR)
      Model.new(spec, cluster: cluster, pg_bin_dir: pg_bin_dir).run(dir)
    end

    def verify(spec, dir, cluster: nil, pg_bin_dir: PG_BIN_DIR)
      run(spec, dir, cluster: cluster, pg_bin_dir: pg_bin_dir)
    end
  end
end
