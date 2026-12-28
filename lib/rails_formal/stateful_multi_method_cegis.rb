# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "tmpdir"
require_relative "gen_audit"

module RailsFormal
  # W233: Cross-Method Stateful DB Transition CEGIS.
  #
  # Executes real Rails 8.0.5.2 ActiveRecord + SQLite3 WAL (isolated disposable
  # database cleaned up in `ensure`) across 5 live scenarios, each coupled with
  # a Lean 4 certificate verified through `RailsFormal::GenAudit.verify`:
  #
  #   1. cegis_length3_sequence_separates_available_vs_total_balance
  #      -> status: "checked", certificate: "proved"
  #   2. stateful_valid_workflow_invariant_preserved
  #      -> status: "checked", certificate: "proved"
  #   3. buggy_capture_after_cancel_counterexample
  #      -> status: "refuted", certificate: "proved"
  #   4. buggy_overdraw_reserved_funds_counterexample
  #      -> status: "refuted", certificate: "proved"
  #   5. cegis_budget_exhausted_and_opaque_callback_fail_closed
  #      -> status: "unknown", certificate: "proved"
  #
  # Every report contains zero PII and zero user-home paths
  # (`user_paths_redacted: true`), and preserves strict honest boundaries
  # (`normative_approved: false`, `human_understanding_evaluation: "not_run"`,
  # `whole_program_unconditional_decision: "unknown"`).
  module StatefulMultiMethodCegis
    CERT_FILENAME = "stateful_multi_method_cegis.lean"

    SCENARIOS = %w[
      cegis_length3_sequence_separates_available_vs_total_balance
      stateful_valid_workflow_invariant_preserved
      buggy_capture_after_cancel_counterexample
      buggy_overdraw_reserved_funds_counterexample
      cegis_budget_exhausted_and_opaque_callback_fail_closed
    ].freeze

    LEAN_THEOREMS = %w[
      trace_version_space_sound_and_complete
      distinguishing_sequence_witness_strictly_shrinks
      available_vs_total_balance_length3_sequence_distinguishes
      state_machine_invariant_preserved_across_valid_transitions
      invalid_transition_capture_after_cancel_refuted
      budget_exhausted_or_opaque_callback_fails_closed_non_normative
    ].freeze

    CONCRETE_THEOREMS = {
      "cegis_length3_sequence_separates_available_vs_total_balance" =>
        "concreteCegisLength3SeparatesAvailableVsTotal",
      "stateful_valid_workflow_invariant_preserved" =>
        "concreteStatefulValidWorkflowInvariantPreserved",
      "buggy_capture_after_cancel_counterexample" =>
        "concreteBuggyCaptureAfterCancelCounterexample",
      "buggy_overdraw_reserved_funds_counterexample" =>
        "concreteBuggyOverdrawReservedFundsCounterexample",
      "cegis_budget_exhausted_and_opaque_callback_fail_closed" =>
        "concreteCegisBudgetExhaustedAndOpaqueCallbackFailClosed"
    }.freeze

    ALWAYS_UNKNOWN = {
      "unmodeled_external_webhook_callbacks" => "unknown",
      "unbounded_concurrent_db_interleavings" => "unknown",
      "business_norm_approval_beyond_observed_traces" => "unknown",
      "whole_program_unconditional_decision" => "unknown"
    }.freeze

    HONEST_BOUNDARIES = ALWAYS_UNKNOWN.merge(
      "normative_approved" => false,
      "human_understanding_evaluation" => "not_run"
    ).freeze

    FORBIDDEN_CERTIFICATE_TOKENS =
      /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    STANDARD_CANDIDATES = [
      {
        "id" => "available_balance_zero_close",
        "withdraw_guard" => "check_available_balance",
        "capture_guard" => "check_reserved_only",
        "close_guard" => "require_zero_reserved"
      },
      {
        "id" => "total_balance_zero_close",
        "withdraw_guard" => "check_total_balance",
        "capture_guard" => "check_reserved_only",
        "close_guard" => "require_zero_reserved"
      },
      {
        "id" => "available_balance_any_close",
        "withdraw_guard" => "check_available_balance",
        "capture_guard" => "check_reserved_only",
        "close_guard" => "allow_non_zero_reserved"
      },
      {
        "id" => "total_balance_any_close",
        "withdraw_guard" => "check_total_balance",
        "capture_guard" => "check_reserved_only",
        "close_guard" => "allow_non_zero_reserved"
      }
    ].map(&:freeze).freeze

    # Bounded operation alphabet used by genuine BFS distinguishing-sequence synthesis.
    SYNTHESIS_OPS = [
      { "op" => "deposit", "amt" => 100 },
      { "op" => "reserve", "amt" => 60 },
      { "op" => "capture", "amt" => 40 },
      { "op" => "cancel_reserve", "amt" => 60 },
      { "op" => "withdraw", "amt" => 50 },
      { "op" => "freeze" },
      { "op" => "close" }
    ].map(&:freeze).freeze

    OPAQUE_CALLBACK_SAMPLE_SOURCE = <<~'RUBY'.freeze
      class PaymentAccount < ActiveRecord::Base
        after_commit :notify_external_payment_webhook

        def notify_external_payment_webhook
          Net::HTTP.post(URI("https://webhook.invalid/ledger-events"), to_json)
        end
      end
    RUBY

    module_function

    def analyze(spec, output_dir = nil, **options)
      output_dir ||= options[:output_dir]
      created_tmp = output_dir.nil?
      dir = output_dir || Dir.mktmpdir("stateful_multi_method_cegis_")
      FileUtils.mkdir_p(dir)

      document = parse_spec(spec)
      unless document.is_a?(Hash)
        return sanitize_value(unknown_document("spec_must_be_a_json_object"))
      end

      scenario = fetch_any(document, "scenario")
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        return sanitize_value(unknown_document("unsupported_scenario", scenario: scenario))
      end

      ar_info = load_active_record_runtime
      unless ar_info["ok"]
        return sanitize_value(blocked_document(scenario, ar_info.fetch("reason")))
      end

      fixture =
        begin
          run_live_scenario(scenario, document, ar_info)
        rescue StandardError => error
          return sanitize_value(
            unknown_document(
              "live_scenario_failed: #{error.class}: #{redact(error.message)}",
              scenario: scenario,
              ar_info: ar_info
            )
          )
        end

      initial_status = fixture.delete("initial_status")
      result = build_result(scenario, initial_status, fixture, document, ar_info)

      certificate =
        begin
          generate_certificate(scenario, result, dir)
        rescue StandardError => error
          {
            "file" => CERT_FILENAME,
            "status" => "unknown",
            "reason" => "certificate_generation_failed: #{error.class}: #{redact(error.message)}"
          }
        end

      result["certificate"] = certificate
      apply_certificate_status!(result, certificate)
      sanitize_value(result)
    rescue JSON::ParserError, SystemCallError, KeyError, TypeError, ArgumentError => error
      sanitize_value(unknown_document("#{error.class}: #{redact(error.message)}"))
    rescue StandardError => error
      sanitize_value(unknown_document("internal_failure: #{error.class}: #{redact(error.message)}"))
    ensure
      FileUtils.rm_rf(dir) if created_tmp && dir && File.directory?(dir)
    end

    def run(spec, output_dir = nil, **options)
      analyze(spec, output_dir, **options)
    end

    def verify(spec, output_dir = nil, **options)
      analyze(spec, output_dir, **options)
    end

    def cli(argv)
      unless argv.is_a?(Array) && argv.length == 2
        warn "usage: ruby tools/stateful_multi_method_cegis.rb <scenario_json> <output_dir>"
        return 2
      end

      scenario_path, output_dir = argv
      unless scenario_path.is_a?(String) && File.file?(scenario_path)
        warn "scenario_json not found"
        return 2
      end

      spec =
        begin
          JSON.parse(File.read(scenario_path, encoding: "UTF-8"))
        rescue JSON::ParserError, SystemCallError => error
          warn "invalid scenario_json: #{redact(error.message)}"
          return 2
        end

      unless spec.is_a?(Hash)
        warn "scenario_json must contain a JSON object"
        return 2
      end

      result =
        begin
          analyze(spec, output_dir)
        rescue StandardError => error
          sanitize_value(
            unknown_document(
              "cli_error: #{error.class}: #{error.message}",
              scenario: spec["scenario"]
            )
          )
        end

      FileUtils.mkdir_p(output_dir)
      json = JSON.pretty_generate(result)
      File.binwrite(File.join(output_dir, "stateful_multi_method_cegis_result.json"), json)
      File.binwrite(File.join(output_dir, "result.json"), json)
      puts json

      ok = result["status"] == "checked" &&
           result["checked"] == true &&
           result.dig("certificate", "status") == "proved"
      ok ? 0 : 1
    rescue SystemCallError, ArgumentError => error
      warn redact(error.message)
      2
    end

    def parse_spec(spec)
      return spec unless spec.is_a?(String)

      text = File.file?(spec) ? File.read(spec, encoding: "UTF-8") : spec
      JSON.parse(text)
    end

    def fetch_any(hash, *keys)
      keys.each do |key|
        return hash[key] if hash.key?(key)

        sym = key.to_sym
        return hash[sym] if hash.key?(sym)
      end
      nil
    end

    def redact(text)
      value = text.to_s.dup
      value.gsub!(/[A-Za-z]:[\\\/]Users[\\\/][^\\\/\s"'`<>|]+(?:[\\\/][^\\\/\s"'`<>|]*)*/i, "<redacted-path>")
      value.gsub!(/\/Users\/[^\/\s"'`<>|]+(?:\/[^\/\s"'`<>|]*)*/, "<redacted-path>")
      value.gsub!(/\/home\/[^\/\s"'`<>|]+(?:\/[^\/\s"'`<>|]*)*/, "<redacted-path>")
      value.gsub!(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, "<redacted-email>")
      value.gsub!(/Bearer\s+[A-Za-z0-9._-]+/i, "Bearer <redacted-token>")
      value
    end

    def sanitize_value(obj)
      case obj
      when Hash
        obj.each_with_object({}) do |(k, v), acc|
          acc[k.to_s] = sanitize_value(v)
        end
      when Array
        obj.map { |item| sanitize_value(item) }
      when String
        redact(obj)
      else
        obj
      end
    end

    # ------------------------------------------------------------------
    # ActiveRecord 8.0.5.2 + SQLite3 WAL isolated runtime setup
    # ------------------------------------------------------------------

    def load_active_record_runtime
      require "active_record"
      require "active_support/notifications"
      require "sqlite3"
      ensure_ar_models
      {
        "ok" => true,
        "active_record_version" => ActiveRecord::VERSION::STRING,
        "sqlite3_gem_version" => SQLite3::VERSION,
        "sqlite_version" => SQLite3::SQLITE_VERSION
      }
    rescue LoadError => error
      {
        "ok" => false,
        "reason" => "dependency_missing: #{redact(error.message)}"
      }
    end

    def ensure_ar_models
      unless StatefulMultiMethodCegis.const_defined?(:CegisDbBase, false)
        base_class = Class.new(ActiveRecord::Base) do
          self.abstract_class = true
        end
        StatefulMultiMethodCegis.const_set(:CegisDbBase, base_class)
      end

      unless StatefulMultiMethodCegis.const_defined?(:AccountRecord, false)
        account_class = Class.new(CegisDbBase) do
          self.table_name = "accounts"
        end
        StatefulMultiMethodCegis.const_set(:AccountRecord, account_class)
      end

      unless StatefulMultiMethodCegis.const_defined?(:AccountEventRecord, false)
        event_class = Class.new(CegisDbBase) do
          self.table_name = "account_events"
        end
        StatefulMultiMethodCegis.const_set(:AccountEventRecord, event_class)
      end
    end

    def with_isolated_sqlite_wal
      db_dir = Dir.mktmpdir("w233_ar_wal_")
      db_path = File.join(db_dir, "stateful_cegis.sqlite3")
      sql_counts = { "sql" => 0, "insert" => 0, "update" => 0, "select" => 0, "transaction" => 0 }
      journal_mode = nil

      subscriber = ActiveSupport::Notifications.subscribe("sql.active_record") do |*args|
        payload = args.last
        sql = payload[:sql].to_s
        next if payload[:name] == "SCHEMA" || sql.empty?

        sql_counts["sql"] += 1
        sql_counts["insert"] += 1 if sql.match?(/\A\s*INSERT\b/i)
        sql_counts["update"] += 1 if sql.match?(/\A\s*UPDATE\b/i)
        sql_counts["select"] += 1 if sql.match?(/\A\s*SELECT\b/i)
        sql_counts["transaction"] += 1 if sql.match?(/\A\s*(BEGIN|COMMIT|ROLLBACK|SAVEPOINT|RELEASE)\b/i)
      end

      CegisDbBase.establish_connection(adapter: "sqlite3", database: db_path)
      conn = CegisDbBase.connection
      journal_row = conn.select_value("PRAGMA journal_mode = WAL")
      journal_mode = journal_row.to_s.downcase
      conn.execute("PRAGMA synchronous = NORMAL")
      conn.execute("PRAGMA foreign_keys = ON")

      conn.execute(<<~SQL)
        CREATE TABLE accounts (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          name TEXT NOT NULL UNIQUE,
          balance INTEGER NOT NULL,
          reserved INTEGER NOT NULL,
          status TEXT NOT NULL CHECK (status IN ('active', 'frozen', 'closed'))
        );
      SQL

      conn.execute(<<~SQL)
        CREATE TABLE account_events (
          id INTEGER PRIMARY KEY AUTOINCREMENT,
          account_id INTEGER NOT NULL REFERENCES accounts(id),
          op TEXT NOT NULL,
          amount INTEGER,
          balance_after INTEGER NOT NULL,
          reserved_after INTEGER NOT NULL,
          status_after TEXT NOT NULL
        );
      SQL

      AccountRecord.reset_column_information
      AccountEventRecord.reset_column_information

      result = yield(journal_mode, sql_counts, File.basename(db_path))
      result
    ensure
      ActiveSupport::Notifications.unsubscribe(subscriber) if subscriber
      begin
        CegisDbBase.connection_pool.disconnect! if defined?(CegisDbBase)
      rescue StandardError
        nil
      end
      if db_dir && File.directory?(db_dir)
        begin
          FileUtils.rm_rf(db_dir)
        rescue Errno::EACCES, Errno::EBUSY
          GC.start
          FileUtils.rm_rf(db_dir) rescue nil
        end
      end
    end

    # ------------------------------------------------------------------
    # Live ActiveRecord multi-method account services
    # ------------------------------------------------------------------

    def snapshot_record(account)
      account.reload
      {
        "balance" => account.balance,
        "reserved" => account.reserved,
        "status" => account.status
      }
    end

    def invariant_holds?(state)
      return false unless state.is_a?(Hash)

      bal = state.fetch("balance")
      res = state.fetch("reserved")
      res >= 0 && res <= bal
    end

    def log_ar_event!(account, op_name, amt)
      AccountEventRecord.create!(
        account_id: account.id,
        op: op_name,
        amount: amt,
        balance_after: account.balance,
        reserved_after: account.reserved,
        status_after: account.status
      )
    end

    def ar_step(account, op_spec, mode: :sound)
      op = op_spec.fetch("op")
      amt = op_spec["amt"]
      accepted = false

      AccountRecord.transaction(requires_new: true) do
        account.reload
        case op
        when "deposit"
          if account.status == "active" && amt.is_a?(Integer) && amt > 0
            account.update!(balance: account.balance + amt)
            log_ar_event!(account, op, amt)
            accepted = true
          end
        when "reserve"
          if account.status == "active" && amt.is_a?(Integer) && amt > 0 &&
             (account.balance - account.reserved) >= amt
            account.update!(reserved: account.reserved + amt)
            log_ar_event!(account, op, amt)
            accepted = true
          end
        when "capture"
          if account.status == "active" && amt.is_a?(Integer) && amt > 0
            if mode == :buggy_capture_after_cancel
              if account.balance >= amt
                new_res = account.reserved >= amt ? account.reserved - amt : 0
                account.update!(balance: account.balance - amt, reserved: new_res)
                log_ar_event!(account, op, amt)
                accepted = true
              end
            elsif account.reserved >= amt && account.balance >= amt
              account.update!(balance: account.balance - amt, reserved: account.reserved - amt)
              log_ar_event!(account, op, amt)
              accepted = true
            end
          end
        when "cancel_reserve"
          if account.status == "active" && amt.is_a?(Integer) && amt > 0 &&
             account.reserved >= amt
            account.update!(reserved: account.reserved - amt)
            log_ar_event!(account, op, amt)
            accepted = true
          end
        when "withdraw"
          if account.status == "active" && amt.is_a?(Integer) && amt > 0
            allowed =
              if mode == :buggy_total_balance_withdraw
                account.balance >= amt
              else
                (account.balance - account.reserved) >= amt
              end
            if allowed
              account.update!(balance: account.balance - amt)
              log_ar_event!(account, op, amt)
              accepted = true
            end
          end
        when "freeze"
          if account.status == "active"
            account.update!(status: "frozen")
            log_ar_event!(account, op, nil)
            accepted = true
          end
        when "close"
          if account.status != "closed" && account.reserved == 0
            account.update!(status: "closed")
            log_ar_event!(account, op, nil)
            accepted = true
          end
        end

        raise ActiveRecord::Rollback unless accepted
      end

      accepted ? snapshot_record(account) : nil
    end

    def replay_sequence_live_ar(init_state, ops, name_prefix:, mode: :sound)
      account = AccountRecord.create!(
        name: "#{name_prefix}_#{AccountRecord.count + 1}",
        balance: init_state.fetch("balance"),
        reserved: init_state.fetch("reserved"),
        status: init_state.fetch("status")
      )
      step_log = []
      final_state = snapshot_record(account)

      ops.each_with_index do |op_spec, idx|
        next_state = ar_step(account, op_spec, mode: mode)
        if next_state.nil?
          step_log << {
            "step" => idx + 1,
            "op" => op_spec,
            "accepted" => false,
            "db_state_after" => snapshot_record(account),
            "invariant_holds" => invariant_holds?(snapshot_record(account))
          }
          return {
            "accepted" => false,
            "observed" => nil,
            "last_persisted_state" => snapshot_record(account),
            "steps" => step_log,
            "events_persisted" => AccountEventRecord.where(account_id: account.id).count
          }
        end
        final_state = next_state
        step_log << {
          "step" => idx + 1,
          "op" => op_spec,
          "accepted" => true,
          "db_state_after" => final_state,
          "invariant_holds" => invariant_holds?(final_state)
        }
      end

      {
        "accepted" => true,
        "observed" => final_state,
        "last_persisted_state" => final_state,
        "steps" => step_log,
        "events_persisted" => AccountEventRecord.where(account_id: account.id).count
      }
    end

    # ------------------------------------------------------------------
    # Finite multi-method specification semantics and BFS CEGIS engine
    # ------------------------------------------------------------------

    def step_hypothesis(hyp, state, op_spec)
      op = op_spec.fetch("op")
      amt = op_spec["amt"]
      bal = state.fetch("balance")
      res = state.fetch("reserved")
      st = state.fetch("status")

      case op
      when "deposit"
        return nil unless st == "active" && amt.is_a?(Integer) && amt > 0
        { "balance" => bal + amt, "reserved" => res, "status" => st }
      when "reserve"
        return nil unless st == "active" && amt.is_a?(Integer) && amt > 0 && (bal - res) >= amt
        { "balance" => bal, "reserved" => res + amt, "status" => st }
      when "capture"
        return nil unless st == "active" && amt.is_a?(Integer) && amt > 0
        if hyp["capture_guard"] == "allow_after_cancel_buggy"
          return nil unless bal >= amt
          new_res = res >= amt ? res - amt : 0
          { "balance" => bal - amt, "reserved" => new_res, "status" => st }
        else
          return nil unless res >= amt && bal >= amt
          { "balance" => bal - amt, "reserved" => res - amt, "status" => st }
        end
      when "cancel_reserve"
        return nil unless st == "active" && amt.is_a?(Integer) && amt > 0 && res >= amt
        { "balance" => bal, "reserved" => res - amt, "status" => st }
      when "withdraw"
        return nil unless st == "active" && amt.is_a?(Integer) && amt > 0
        allowed =
          if hyp["withdraw_guard"] == "check_total_balance"
            bal >= amt
          else
            (bal - res) >= amt
          end
        return nil unless allowed
        { "balance" => bal - amt, "reserved" => res, "status" => st }
      when "freeze"
        return nil unless st == "active"
        { "balance" => bal, "reserved" => res, "status" => "frozen" }
      when "close"
        return nil if st == "closed"
        if hyp["close_guard"] == "require_zero_reserved"
          return nil unless res == 0
        end
        { "balance" => bal, "reserved" => res, "status" => "closed" }
      end
    end

    def run_hypothesis_seq(hyp, init_state, ops)
      curr = init_state
      ops.each do |op_spec|
        curr = step_hypothesis(hyp, curr, op_spec)
        return nil if curr.nil?
      end
      curr
    end

    def filter_version_space(candidates, traces)
      candidates.select do |hyp|
        traces.all? do |obs|
          run_hypothesis_seq(hyp, obs.fetch("init"), obs.fetch("ops")) == obs["observed"]
        end
      end
    end

    # Genuine BFS over call sequences up to max_length to find the shortest
    # distinguishing call sequence separating at least two surviving hypotheses.
    def find_distinguishing_sequence(survivors, init_state, max_length: 3)
      return nil if survivors.length < 2

      queue = [[]]
      until queue.empty?
        prefix = queue.shift
        next if prefix.length >= max_length

        SYNTHESIS_OPS.each do |op_spec|
          seq = prefix + [op_spec]
          outputs = survivors.map { |hyp| run_hypothesis_seq(hyp, init_state, seq) }
          if outputs.uniq.length > 1
            return {
              "sequence" => seq,
              "length" => seq.length,
              "predictions" => survivors.each_with_index.to_h { |hyp, i| [hyp.fetch("id"), outputs[i]] }
            }
          end
          queue << seq if seq.length < max_length
        end
      end
      nil
    end

    def verify_length1_indistinguishable(candidates, init_state)
      checks = SYNTHESIS_OPS.map do |op_spec|
        outputs = candidates.map { |hyp| run_hypothesis_seq(hyp, init_state, [op_spec]) }
        {
          "op" => op_spec,
          "all_agree" => outputs.uniq.length == 1,
          "shared_outcome" => outputs.first
        }
      end
      {
        "init_state" => init_state,
        "ops_checked" => checks.length,
        "all_length1_agree" => checks.all? { |row| row["all_agree"] },
        "checks" => checks
      }
    end

    def detect_opaque_external_callbacks(source_code)
      detected = []
      detected << "after_commit_webhook" if source_code.match?(/\bafter_commit\s+:[^\s]+webhook/i)
      detected << "net_http_call" if source_code.match?(/\bNet::HTTP\./)
      detected
    end

    # ------------------------------------------------------------------
    # Live Scenarios 1-5
    # ------------------------------------------------------------------

    def run_live_scenario(scenario, document, ar_info)
      case scenario
      when "cegis_length3_sequence_separates_available_vs_total_balance"
        scenario_cegis_length3_separation(document, ar_info)
      when "stateful_valid_workflow_invariant_preserved"
        scenario_stateful_valid_workflow(document, ar_info)
      when "buggy_capture_after_cancel_counterexample"
        scenario_buggy_capture_after_cancel(document, ar_info)
      when "buggy_overdraw_reserved_funds_counterexample"
        scenario_buggy_overdraw_reserved_funds(document, ar_info)
      when "cegis_budget_exhausted_and_opaque_callback_fail_closed"
        scenario_budget_exhausted_and_opaque_callback(document, ar_info)
      else
        raise ArgumentError, "unsupported_scenario"
      end
    end

    # Scenario 1: Genuine BFS length-3 CEGIS shrinking 4 -> 2 -> 1 on live AR SQLite WAL
    def scenario_cegis_length3_separation(_document, ar_info)
      init_zero = { "balance" => 0, "reserved" => 0, "status" => "active" }
      init_100 = { "balance" => 100, "reserved" => 0, "status" => "active" }
      max_rounds = 4

      len1_100 = verify_length1_indistinguishable(STANDARD_CANDIDATES, init_100)
      len1_zero = verify_length1_indistinguishable(STANDARD_CANDIDATES, init_zero)

      with_isolated_sqlite_wal do |journal_mode, sql_counts, db_file|
        traces = []
        survivors = STANDARD_CANDIDATES.dup
        survivor_counts = [survivors.length]
        rounds = []

        max_rounds.times do |idx|
          break if survivors.length <= 1

          witness = find_distinguishing_sequence(survivors, init_zero, max_length: 3)
          break unless witness

          replay = replay_sequence_live_ar(
            init_zero,
            witness.fetch("sequence"),
            name_prefix: "cegis_round_#{idx + 1}",
            mode: :sound
          )
          obs = {
            "init" => init_zero,
            "ops" => witness.fetch("sequence"),
            "observed" => replay["observed"]
          }
          traces << obs
          before_ids = survivors.map { |h| h.fetch("id") }
          survivors = filter_version_space(STANDARD_CANDIDATES, traces)
          after_ids = survivors.map { |h| h.fetch("id") }
          survivor_counts << survivors.length

          rounds << {
            "round" => idx + 1,
            "distinguishing_sequence" => witness.fetch("sequence"),
            "sequence_length" => witness.fetch("length"),
            "predictions" => witness.fetch("predictions"),
            "live_ar_observed" => replay["observed"],
            "live_ar_accepted" => replay["accepted"],
            "survivors_before" => before_ids,
            "survivors_after" => after_ids,
            "strictly_shrunk" => after_ids.length < before_ids.length
          }
        end

        withdraw_round = rounds.find do |r|
          r.fetch("distinguishing_sequence").any? { |op| op["op"] == "withdraw" }
        end

        all_ok =
          journal_mode == "wal" &&
          sql_counts["sql"].positive? &&
          len1_100["all_length1_agree"] == true &&
          len1_zero["all_length1_agree"] == true &&
          survivor_counts == [4, 2, 1] &&
          survivors.map { |h| h.fetch("id") } == ["available_balance_zero_close"] &&
          !withdraw_round.nil? &&
          withdraw_round["sequence_length"] == 3 &&
          rounds.all? { |r| r["strictly_shrunk"] == true }

        {
          "initial_status" => all_ok ? "checked" : "unknown",
          "fail_closed" => false,
          "cegis" => {
            "initial_candidates" => STANDARD_CANDIDATES.map { |h| h.fetch("id") },
            "survivor_counts" => survivor_counts,
            "surviving_candidates" => survivors.map { |h| h.fetch("id") },
            "rounds_executed" => rounds.length,
            "rounds" => rounds,
            "length1_indistinguishable_from_100_0" => len1_100,
            "length1_indistinguishable_from_0_0" => len1_zero,
            "normative_approved" => false
          },
          "sqlite_wal" => {
            "journal_mode" => journal_mode,
            "database_file" => db_file,
            "sql_counts" => sql_counts,
            "active_record_used" => sql_counts["sql"].positive?
          },
          "reason" => (all_ok ? nil : "cegis_convergence_conditions_not_met"),
          "runtime" => runtime_info(ar_info, "journal_mode" => journal_mode)
        }
      end
    end

    # Scenario 2: Live ActiveRecord deposit -> reserve -> capture -> withdraw -> close
    def scenario_stateful_valid_workflow(_document, ar_info)
      init_zero = { "balance" => 0, "reserved" => 0, "status" => "active" }
      workflow = [
        { "op" => "deposit", "amt" => 100 },
        { "op" => "reserve", "amt" => 60 },
        { "op" => "capture", "amt" => 60 },
        { "op" => "withdraw", "amt" => 40 },
        { "op" => "close" }
      ]

      with_isolated_sqlite_wal do |journal_mode, sql_counts, db_file|
        replay = replay_sequence_live_ar(
          init_zero,
          workflow,
          name_prefix: "valid_workflow",
          mode: :sound
        )
        account = AccountRecord.last
        closed_capture_after = ar_step(account, { "op" => "capture", "amt" => 10 }, mode: :sound)
        persisted_after_closed_capture = snapshot_record(account)

        all_steps_valid =
          replay["accepted"] == true &&
          replay["steps"].length == 5 &&
          replay["steps"].all? { |s| s["accepted"] == true && s["invariant_holds"] == true } &&
          replay["observed"] == { "balance" => 0, "reserved" => 0, "status" => "closed" } &&
          replay["events_persisted"] == 5 &&
          closed_capture_after.nil? &&
          persisted_after_closed_capture == { "balance" => 0, "reserved" => 0, "status" => "closed" } &&
          journal_mode == "wal" &&
          sql_counts["sql"].positive?

        {
          "initial_status" => all_steps_valid ? "checked" : "unknown",
          "fail_closed" => false,
          "workflow" => {
            "init_state" => init_zero,
            "operations" => workflow,
            "accepted" => replay["accepted"],
            "steps" => replay["steps"],
            "final_state" => replay["observed"],
            "events_persisted" => replay["events_persisted"],
            "invariant_preserved_every_step" => replay["steps"].all? { |s| s["invariant_holds"] == true },
            "capture_on_closed_rejected" => closed_capture_after.nil?,
            "state_after_closed_capture_attempt" => persisted_after_closed_capture
          },
          "sqlite_wal" => {
            "journal_mode" => journal_mode,
            "database_file" => db_file,
            "sql_counts" => sql_counts,
            "active_record_used" => sql_counts["sql"].positive?
          },
          "reason" => (all_steps_valid ? nil : "workflow_invariant_conditions_not_met"),
          "runtime" => runtime_info(ar_info, "journal_mode" => journal_mode)
        }
      end
    end

    # Scenario 3: Buggy implementation allows capture after cancel_reserve
    def scenario_buggy_capture_after_cancel(_document, ar_info)
      init_zero = { "balance" => 0, "reserved" => 0, "status" => "active" }
      seq = [
        { "op" => "deposit", "amt" => 100 },
        { "op" => "reserve", "amt" => 60 },
        { "op" => "cancel_reserve", "amt" => 60 },
        { "op" => "capture", "amt" => 60 }
      ]

      with_isolated_sqlite_wal do |journal_mode, sql_counts, db_file|
        sound_replay = replay_sequence_live_ar(init_zero, seq, name_prefix: "sound_cap", mode: :sound)
        buggy_replay = replay_sequence_live_ar(
          init_zero,
          seq,
          name_prefix: "buggy_cap",
          mode: :buggy_capture_after_cancel
        )

        reproduced =
          journal_mode == "wal" &&
          sound_replay["accepted"] == false &&
          sound_replay["observed"].nil? &&
          buggy_replay["accepted"] == true &&
          buggy_replay["observed"] == { "balance" => 40, "reserved" => 0, "status" => "active" } &&
          sound_replay["observed"] != buggy_replay["observed"]

        {
          "initial_status" => reproduced ? "refuted" : "unknown",
          "fail_closed" => false,
          "counterexample_reproduced" => reproduced,
          "counterexample" => {
            "init_state" => init_zero,
            "minimal_sequence" => seq,
            "sequence_length" => seq.length,
            "sound_ar_result" => sound_replay,
            "buggy_ar_result" => buggy_replay,
            "violation" => "buggy_implementation_allowed_capture_after_cancel_reserve"
          },
          "sqlite_wal" => {
            "journal_mode" => journal_mode,
            "database_file" => db_file,
            "sql_counts" => sql_counts,
            "active_record_used" => sql_counts["sql"].positive?
          },
          "reason" => (reproduced ? "capture_after_cancel_reserve_counterexample" : "counterexample_not_reproduced"),
          "runtime" => runtime_info(ar_info, "journal_mode" => journal_mode)
        }
      end
    end

    # Scenario 4: Buggy withdraw checks total balance instead of available balance
    def scenario_buggy_overdraw_reserved_funds(_document, ar_info)
      init_zero = { "balance" => 0, "reserved" => 0, "status" => "active" }
      seq = [
        { "op" => "deposit", "amt" => 100 },
        { "op" => "reserve", "amt" => 60 },
        { "op" => "withdraw", "amt" => 50 }
      ]

      with_isolated_sqlite_wal do |journal_mode, sql_counts, db_file|
        sound_replay = replay_sequence_live_ar(init_zero, seq, name_prefix: "sound_wd", mode: :sound)
        buggy_replay = replay_sequence_live_ar(
          init_zero,
          seq,
          name_prefix: "buggy_wd",
          mode: :buggy_total_balance_withdraw
        )

        buggy_state = buggy_replay["observed"]
        inv_violated = !buggy_state.nil? && !invariant_holds?(buggy_state)
        reproduced =
          journal_mode == "wal" &&
          sound_replay["accepted"] == false &&
          sound_replay["observed"].nil? &&
          buggy_replay["accepted"] == true &&
          buggy_state == { "balance" => 50, "reserved" => 60, "status" => "active" } &&
          inv_violated

        {
          "initial_status" => reproduced ? "refuted" : "unknown",
          "fail_closed" => false,
          "counterexample_reproduced" => reproduced,
          "invariant_violated" => inv_violated,
          "counterexample" => {
            "init_state" => init_zero,
            "minimal_sequence" => seq,
            "sequence_length" => seq.length,
            "sound_ar_result" => sound_replay,
            "buggy_ar_result" => buggy_replay,
            "violated_invariant" => "0 <= reserved <= balance",
            "observed_buggy_balance" => buggy_state && buggy_state["balance"],
            "observed_buggy_reserved" => buggy_state && buggy_state["reserved"]
          },
          "sqlite_wal" => {
            "journal_mode" => journal_mode,
            "database_file" => db_file,
            "sql_counts" => sql_counts,
            "active_record_used" => sql_counts["sql"].positive?
          },
          "reason" => (reproduced ? "overdraw_reserved_funds_violates_balance_invariant" : "counterexample_not_reproduced"),
          "runtime" => runtime_info(ar_info, "journal_mode" => journal_mode)
        }
      end
    end

    # Scenario 5: Budget exhausted (>=2 survivors) and opaque external webhook callback fail closed
    def scenario_budget_exhausted_and_opaque_callback(_document, ar_info)
      init_zero = { "balance" => 0, "reserved" => 0, "status" => "active" }
      budget = 1

      with_isolated_sqlite_wal do |journal_mode, sql_counts, db_file|
        traces = []
        survivors = STANDARD_CANDIDATES.dup
        rounds = []

        budget.times do |idx|
          witness = find_distinguishing_sequence(survivors, init_zero, max_length: 3)
          break unless witness

          replay = replay_sequence_live_ar(
            init_zero,
            witness.fetch("sequence"),
            name_prefix: "budget_round_#{idx + 1}",
            mode: :sound
          )
          traces << {
            "init" => init_zero,
            "ops" => witness.fetch("sequence"),
            "observed" => replay["observed"]
          }
          survivors = filter_version_space(STANDARD_CANDIDATES, traces)
          rounds << {
            "round" => idx + 1,
            "distinguishing_sequence" => witness.fetch("sequence"),
            "live_ar_observed" => replay["observed"],
            "survivors_after" => survivors.map { |h| h.fetch("id") }
          }
        end

        opaque_findings = detect_opaque_external_callbacks(OPAQUE_CALLBACK_SAMPLE_SOURCE)

        {
          "initial_status" => "unknown",
          "fail_closed" => true,
          "budget_exhaustion" => {
            "max_rounds" => budget,
            "rounds_executed" => rounds.length,
            "budget_remaining" => [budget - rounds.length, 0].max,
            "survivor_count" => survivors.length,
            "surviving_candidates" => survivors.map { |h| h.fetch("id") },
            "rounds" => rounds,
            "status" => "unknown",
            "normative_approved" => false
          },
          "opaque_external_callback" => {
            "callbacks_detected" => opaque_findings,
            "executed" => false,
            "approved" => false,
            "status" => "unknown",
            "normative_approved" => false
          },
          "sqlite_wal" => {
            "journal_mode" => journal_mode,
            "database_file" => db_file,
            "sql_counts" => sql_counts,
            "active_record_used" => sql_counts["sql"].positive?
          },
          "reason" => "cegis_budget_exhausted_with_multiple_survivors_and_opaque_webhook_callback",
          "runtime" => runtime_info(ar_info, "journal_mode" => journal_mode)
        }
      end
    end

    # ------------------------------------------------------------------
    # Result assembly and honest fail-closed boundary enforcement
    # ------------------------------------------------------------------

    def runtime_info(ar_info, extra = {})
      base = {
        "ruby_engine" => RUBY_ENGINE,
        "ruby_version" => RUBY_VERSION,
        "active_record_version" => ar_info ? ar_info["active_record_version"] : nil,
        "sqlite3_gem_version" => ar_info ? ar_info["sqlite3_gem_version"] : nil,
        "sqlite_version" => ar_info ? ar_info["sqlite_version"] : nil
      }
      base.merge(extra)
    end

    def unknown_document(reason, scenario: nil, ar_info: nil)
      {
        "scenario" => scenario,
        "status" => "unknown",
        "model_status" => "unknown",
        "verify_outcome" => "unknown",
        "checked" => false,
        "refuted" => false,
        "proved" => false,
        "fail_closed" => true,
        "user_paths_redacted" => true,
        "reason" => redact(reason),
        "runtime" => runtime_info(ar_info),
        "certificate" => { "file" => CERT_FILENAME, "status" => "unknown", "reason" => redact(reason) },
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => HONEST_BOUNDARIES.dup,
        "lean_theorems" => LEAN_THEOREMS.dup
      }.merge(HONEST_BOUNDARIES)
    end

    def blocked_document(scenario, reason)
      unknown_document(reason, scenario: scenario).merge("status" => "blocked")
    end

    def build_result(scenario, initial_status, fixture, document, ar_info)
      result = {
        "scenario" => scenario,
        "status" => initial_status,
        "model_status" => initial_status,
        "verify_outcome" => outcome_for_status(initial_status),
        "checked" => initial_status == "checked",
        "refuted" => initial_status == "refuted",
        "proved" => false,
        "fail_closed" => fixture["fail_closed"] == true,
        "user_paths_redacted" => true,
        "spec_scenario" => fetch_any(document, "scenario"),
        "runtime" => runtime_info(ar_info),
        "unknowns" => ALWAYS_UNKNOWN.dup,
        "honest_boundaries" => HONEST_BOUNDARIES.dup,
        "lean_theorems" => LEAN_THEOREMS.dup
      }.merge(fixture)
      result["checked"] = result["status"] == "checked"
      result["refuted"] = result["status"] == "refuted"
      result["model_status"] = result["status"]
      result["verify_outcome"] = outcome_for_status(result["status"])
      result["user_paths_redacted"] = true
      result.merge(HONEST_BOUNDARIES)
    end

    def outcome_for_status(status)
      case status
      when "checked" then "checked"
      when "refuted" then "refuted"
      else "unknown"
      end
    end

    def apply_certificate_status!(result, certificate)
      initial = result["model_status"]
      cert_status = certificate["status"]
      if initial == "unknown"
        result["status"] = "unknown"
      elsif cert_status == "proved"
        result["status"] = initial
      elsif cert_status == "blocked"
        result["status"] = "blocked"
      else
        result["status"] = "unknown"
      end

      if result["scenario"] == "cegis_budget_exhausted_and_opaque_callback_fail_closed"
        result["status"] = "unknown"
        result["fail_closed"] = true
      end

      result["checked"] = result["status"] == "checked"
      result["refuted"] = result["status"] == "refuted"
      result["verify_outcome"] = outcome_for_status(result["status"])
      result["proved"] = cert_status == "proved"
      result["model_status"] = result["status"]
      result["user_paths_redacted"] = true
      result["normative_approved"] = false
      result["human_understanding_evaluation"] = "not_run"
      result["whole_program_unconditional_decision"] = "unknown"
    end

    # ------------------------------------------------------------------
    # Lean certificate generation and tamper-resistant verification
    # ------------------------------------------------------------------

    def generate_certificate(scenario, result, dir)
      source = certificate_source(scenario, result)
      concrete_theorem = CONCRETE_THEOREMS.fetch(scenario)
      expected = LEAN_THEOREMS + [concrete_theorem]
      cert = verify_certificate(dir, CERT_FILENAME, source, expected_theorems: expected)
      cert.merge("concrete_theorem" => concrete_theorem, "lean_module" => "Rails.StatefulMultiMethodCegis")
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
      unless source.ascii_only?
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => Digest::SHA256.hexdigest(source),
          "reason" => "non_ascii_certificate"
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
      result = result.merge("theorem_names" => Array(expected_theorems)) if expected_theorems
      sanitize_value(result)
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" => "certificate_verification_failed: #{error.class}: #{redact(error.message)}"
      }
    end

    def verify_certificate_file(dir, filename = CERT_FILENAME,
                                expected_sha256: nil, expected_theorems: nil)
      path = File.join(dir, filename)
      unless File.file?(path)
        return {
          "file" => filename,
          "status" => "unknown",
          "reason" => "certificate_missing"
        }
      end
      source = File.read(path, encoding: "UTF-8")
      digest = Digest::SHA256.hexdigest(source)
      if expected_sha256 && digest != expected_sha256
        return {
          "file" => filename,
          "status" => "unknown",
          "sha256" => digest,
          "reason" => "certificate_sha256_mismatch"
        }
      end
      verify_certificate(dir, filename, source, expected_theorems: expected_theorems)
    rescue StandardError => error
      {
        "file" => filename,
        "status" => "unknown",
        "reason" => "certificate_read_failed: #{error.class}: #{redact(error.message)}"
      }
    end

    def certificate_intact?(dir, report)
      certificate = report["certificate"]
      return false unless certificate.is_a?(Hash)
      expected = certificate["sha256"]
      return false unless expected.is_a?(String)
      filename = certificate["file"]
      return false unless filename.is_a?(String)
      path = File.join(dir, filename)
      return false unless File.file?(path)

      Digest::SHA256.hexdigest(File.read(path, encoding: "UTF-8")) == expected
    end

    def strip_lean_comments(source)
      out = +""
      i = 0
      len = source.length
      block_depth = 0
      in_str = false
      while i < len
        ch = source[i]
        nxt = source[i + 1]
        if block_depth > 0
          if ch == "/" && nxt == "-"
            block_depth += 1
            i += 2
          elsif ch == "-" && nxt == "/"
            block_depth -= 1
            i += 2
          else
            out << "\n" if ch == "\n"
            i += 1
          end
        elsif in_str
          out << ch
          if ch == "\\" && i + 1 < len
            out << nxt
            i += 2
          elsif ch == "\""
            in_str = false
            i += 1
          else
            i += 1
          end
        else
          if ch == "/" && nxt == "-"
            block_depth = 1
            i += 2
          elsif ch == "-" && nxt == "-"
            i += 1 while i < len && source[i] != "\n"
          elsif ch == "\""
            in_str = true
            out << ch
            i += 1
          else
            out << ch
            i += 1
          end
        end
      end
      out
    end

    def prohibited_certificate_source?(source)
      cleaned = strip_lean_comments(source)
      cleaned.match?(FORBIDDEN_CERTIFICATE_TOKENS) || cleaned.match?(/^\s*axiom\b/)
    end

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/StatefulMultiMethodCegis.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def certificate_source(scenario, _result)
      body =
        case scenario
        when "cegis_length3_sequence_separates_available_vs_total_balance"
          lean_cert_cegis_length3
        when "stateful_valid_workflow_invariant_preserved"
          lean_cert_valid_workflow
        when "buggy_capture_after_cancel_counterexample"
          lean_cert_buggy_capture_after_cancel
        when "buggy_overdraw_reserved_funds_counterexample"
          lean_cert_buggy_overdraw_reserved
        when "cegis_budget_exhausted_and_opaque_callback_fail_closed"
          lean_cert_budget_and_opaque_fail_closed
        else
          raise ArgumentError, "unsupported scenario"
        end
      "#{base_lean.rstrip}\n\nopen StatefulMultiMethodCegis\n\n#{body.rstrip}\n"
    end

    def lean_cert_cegis_length3
      <<~LEAN
        theorem concreteCegisLength3SeparatesAvailableVsTotal :
            standardCandidates.length = 4 /\\
            (versionSpace standardCandidates
              [{ init := initAccountZero, ops := closeDistinguishingSeq3, observed := none }]).length = 2 /\\
            versionSpace standardCandidates
              [{ init := initAccountZero, ops := closeDistinguishingSeq3, observed := none },
               { init := initAccountZero, ops := distinguishingSeq3, observed := none }] = [candidateB] /\\
            runSeq candidateA initAccountZero distinguishingSeq3 =
              some { balance := 50, reserved := 60, status := AccountStatus.active } /\\
            runSeq candidateB initAccountZero distinguishingSeq3 = none /\\
            (evaluateCegisBoundary
              { survivorCount := 1, budgetRemaining := 2,
                hasOpaqueExternalCallback := false, hasInvariantViolation := false }).normativeApproved = false := by
          have h3 := available_vs_total_balance_length3_sequence_distinguishes
          have h6 := budget_exhausted_or_opaque_callback_fails_closed_non_normative
            { survivorCount := 1, budgetRemaining := 2,
              hasOpaqueExternalCallback := false, hasInvariantViolation := false }
          exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro h3.2.2.2.1 (And.intro h3.2.2.2.2.2.1 h6.1))))
      LEAN
    end

    def lean_cert_valid_workflow
      <<~LEAN
        def concreteValidWorkflow : List Op :=
          [Op.deposit 100, Op.reserve 60, Op.capture 60, Op.withdraw 40, Op.close]

        theorem concreteStatefulValidWorkflowInvariantPreserved :
            runSeq soundSpec initAccountZero concreteValidWorkflow =
              some { balance := 0, reserved := 0, status := AccountStatus.closed } /\\
            stateInvariant { balance := 0, reserved := 0, status := AccountStatus.closed } /\\
            stepSpec soundSpec { balance := 0, reserved := 0, status := AccountStatus.closed } (Op.capture 10) = none := by
          have h4 := state_machine_invariant_preserved_across_valid_transitions
          have hinit : stateInvariant initAccountZero := by
            unfold stateInvariant initAccountZero
            dsimp only
            omega
          have hrun : runSeq soundSpec initAccountZero concreteValidWorkflow =
              some { balance := 0, reserved := 0, status := AccountStatus.closed } := rfl
          have hinv := h4.1 initAccountZero { balance := 0, reserved := 0, status := AccountStatus.closed }
            concreteValidWorkflow hinit hrun
          have hclosed := h4.2.1 { balance := 0, reserved := 0, status := AccountStatus.closed } 10 rfl
          exact And.intro hrun (And.intro hinv hclosed)
      LEAN
    end

    def lean_cert_buggy_capture_after_cancel
      <<~LEAN
        theorem concreteBuggyCaptureAfterCancelCounterexample :
            runSeq soundSpec initAccountZero captureAfterCancelSeq = none /\\
            runSeq buggyCaptureSpec initAccountZero captureAfterCancelSeq =
              some { balance := 40, reserved := 0, status := AccountStatus.active } /\\
            classifyAgainstSoundSpec buggyCaptureSpec initAccountZero captureAfterCancelSeq =
              VerifyStatus.refuted := by
          have h5 := invalid_transition_capture_after_cancel_refuted
          exact And.intro h5.2.1 (And.intro h5.2.2.1 h5.2.2.2.1)
      LEAN
    end

    def lean_cert_buggy_overdraw_reserved
      <<~LEAN
        theorem concreteBuggyOverdrawReservedFundsCounterexample :
            runSeq candidateA initAccountZero distinguishingSeq3 =
              some { balance := 50, reserved := 60, status := AccountStatus.active } /\\
            Not (stateInvariant { balance := 50, reserved := 60, status := AccountStatus.active }) /\\
            runSeq candidateB initAccountZero distinguishingSeq3 = none /\\
            classifyAgainstSoundSpec candidateA initAccountZero distinguishingSeq3 =
              VerifyStatus.refuted := by
          have h3 := available_vs_total_balance_length3_sequence_distinguishes
          have h5 := invalid_transition_capture_after_cancel_refuted
          exact And.intro h3.2.2.2.1 (And.intro h3.2.2.2.2.1 (And.intro h3.2.2.2.2.2.1 h5.2.2.2.2))
      LEAN
    end

    def lean_cert_budget_and_opaque_fail_closed
      <<~LEAN
        theorem concreteCegisBudgetExhaustedAndOpaqueCallbackFailClosed :
            evaluateCegisBoundary
              { survivorCount := 2, budgetRemaining := 0,
                hasOpaqueExternalCallback := false, hasInvariantViolation := false } =
              { status := VerifyStatus.unknown, normativeApproved := false } /\\
            evaluateCegisBoundary
              { survivorCount := 1, budgetRemaining := 2,
                hasOpaqueExternalCallback := true, hasInvariantViolation := false } =
              { status := VerifyStatus.unknown, normativeApproved := false } := by
          have hb := budget_exhausted_or_opaque_callback_fails_closed_non_normative
            { survivorCount := 2, budgetRemaining := 0,
              hasOpaqueExternalCallback := false, hasInvariantViolation := false }
          have ho := budget_exhausted_or_opaque_callback_fails_closed_non_normative
            { survivorCount := 1, budgetRemaining := 2,
              hasOpaqueExternalCallback := true, hasInvariantViolation := false }
          have hbStatus : (evaluateCegisBoundary
              { survivorCount := 2, budgetRemaining := 0,
                hasOpaqueExternalCallback := false, hasInvariantViolation := false }).status =
              VerifyStatus.unknown := hb.2.2.1 rfl rfl rfl (by decide)
          have hoStatus : (evaluateCegisBoundary
              { survivorCount := 1, budgetRemaining := 2,
                hasOpaqueExternalCallback := true, hasInvariantViolation := false }).status =
              VerifyStatus.unknown := ho.2.1 rfl
          constructor
          case left =>
            cases hres : evaluateCegisBoundary
              { survivorCount := 2, budgetRemaining := 0,
                hasOpaqueExternalCallback := false, hasInvariantViolation := false } with
            | mk st norm =>
                rw [hres] at hbStatus
                have hnorm := hb.1
                rw [hres] at hnorm
                dsimp only at hbStatus hnorm
                rw [hbStatus, hnorm]
          case right =>
            cases hres : evaluateCegisBoundary
              { survivorCount := 1, budgetRemaining := 2,
                hasOpaqueExternalCallback := true, hasInvariantViolation := false } with
            | mk st norm =>
                rw [hres] at hoStatus
                have hnorm := ho.1
                rw [hres] at hnorm
                dsimp only at hoStatus hnorm
                rw [hoStatus, hnorm]
      LEAN
    end
  end
end
