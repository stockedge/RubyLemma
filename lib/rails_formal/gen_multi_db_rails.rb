# frozen_string_literal: true
require "digest"
require "fileutils"
require "json"
require_relative "gen_audit"

module RailsFormal
  # W84: real Rails 8 ActiveRecord multi-database notification extraction
  # plus 3PC non-blocking recovery vs partition split-brain.
  class GenMultiDbRails
    SCENARIOS = %w[
      ar_balanced_transfer
      ar_rollback_isolation
      three_pc_no_partition
      three_pc_partition_split_brain
    ].freeze

    UNKNOWNS = {
      "external_db_engine_correctness" => "unknown",
      "power_loss_durability" => "unknown",
      "partition_tolerant_strong_consistency" => "unknown",
      "arbitrary_sql_equivalence" => "unknown"
    }.freeze

    SQLITE_MIN = -(2**63)
    SQLITE_MAX = (2**63) - 1

    attr_reader :scenario, :initial_a, :initial_b, :amount, :delta_a, :delta_b

    def initialize(spec)
      raise ArgumentError, "model must be a JSON object" unless Hash === spec
      @scenario = fetch_first(spec, %w[scenario protocol kind]).last
      raise ArgumentError, "unsupported scenario" unless String === @scenario && SCENARIOS.include?(@scenario)
      parse_initial(spec)
      parse_scenario_parameters(spec)
      validate_parameters
    end

    def run(dir)
      FileUtils.mkdir_p(dir)
      body = case @scenario
             when "ar_balanced_transfer", "ar_rollback_isolation"
               run_activerecord(dir)
             when "three_pc_no_partition"
               run_three_pc_no_partition(dir)
             when "three_pc_partition_split_brain"
               run_three_pc_partition_split_brain(dir)
             end
      report = base_report.merge(body).merge(UNKNOWNS).merge("unknowns" => UNKNOWNS.dup)
      cert = GenAudit.verify(dir, "multi_db_rails.lean", lean(report))
      report["certificate"] = cert
      if cert["status"] != "proved"
        report["model_status"] = report["status"]
        report["status"] = cert["status"] == "blocked" ? "blocked" : "unknown"
      end
      report
    rescue LoadError => e
      base_unknown.merge("status" => "blocked", "reason" => e.message)
    rescue StandardError => e
      base_unknown.merge("status" => "unknown", "reason" => e.message)
    end

    def lean(report)
      raise ArgumentError, "report must be an object" unless Hash === report
      scenario = report.fetch("scenario")
      body = case scenario
             when "ar_balanced_transfer" then lean_ar_balanced(report)
             when "ar_rollback_isolation" then lean_ar_rollback(report)
             when "three_pc_no_partition" then lean_three_pc_no_partition(report)
             when "three_pc_partition_split_brain" then lean_three_pc_split_brain(report)
             else raise ArgumentError, "unsupported scenario"
             end
      "#{base_lean}\nopen GenMultiDbRails\n\n#{body}"
    end

    # Real Rails 8 ActiveRecord execution over two independent SQLite files.
    def run_activerecord(dir)
      require "active_record"
      require "active_support/notifications"
      require "sqlite3"
      shard_a, shard_b, account_a, account_b = ensure_ar_classes
      a_path = File.join(dir, "ar_shard_a.sqlite3")
      b_path = File.join(dir, "ar_shard_b.sqlite3")
      cleanup_db_files([a_path, b_path])
      begin
        shard_a.establish_connection(adapter: "sqlite3", database: a_path)
        shard_b.establish_connection(adapter: "sqlite3", database: b_path)
        prepare_ar_table(shard_a, account_a, @initial_a)
        prepare_ar_table(shard_b, account_b, @initial_b)
        conn_a = shard_a.connection
        conn_b = shard_b.connection
        conn_map = { conn_a.object_id => 0, conn_b.object_id => 1 }
        captured = capture_ar_notifications(conn_map) do
          if @scenario == "ar_balanced_transfer"
            execute_balanced_transfer(account_a, account_b)
          else
            execute_rollback_isolation(account_a)
          end
        end
        observed_a = read_sqlite_balance(a_path)
        observed_b = read_sqlite_balance(b_path)
        build_ar_report(captured, observed_a, observed_b)
      ensure
        disconnect_ar(shard_a, shard_b)
      end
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

    def validate_int(value, name)
      raise ArgumentError, "#{name} must be an integer" unless Integer === value
      raise ArgumentError, "#{name} out of range" unless value.between?(SQLITE_MIN, SQLITE_MAX)
      value
    end

    def ensure_sqlite_range(value)
      raise ArgumentError, "integer overflow" unless Integer === value && value.between?(SQLITE_MIN, SQLITE_MAX)
      value
    end

    def parse_optional_int(spec, keys, default, name)
      found, value = fetch_first(spec, keys)
      validate_int(found ? value : default, name)
    end

    def parse_initial(spec)
      _found, container = fetch_first(spec, %w[initial init balances])
      container = nil unless Hash === container
      @initial_a = extract_bound(container, spec, %w[a A initial_a shard_a initialA initA init_a],
                                 %w[initial_a a A], 10, "initial_a")
      @initial_b = extract_bound(container, spec, %w[b B initial_b shard_b initialB initB init_b],
                                 %w[initial_b b B], 10, "initial_b")
    end

    def extract_bound(container, spec, nested_keys, top_keys, default, name)
      if container
        found, value = fetch_first(container, nested_keys)
        return validate_int(value, name) if found
      end
      found, value = fetch_first(spec, top_keys + nested_keys)
      found ? validate_int(value, name) : default
    end

    def parse_scenario_parameters(spec)
      case @scenario
      when "ar_balanced_transfer", "ar_rollback_isolation"
        default = @scenario == "ar_balanced_transfer" ? 5 : 4
        @amount = parse_optional_int(spec, %w[amount transfer_amount amt], default, "amount")
        @delta_a = @amount
        @delta_b = -@amount
      when "three_pc_no_partition"
        @amount = parse_optional_int(spec, %w[amount amt], 5, "amount")
        @delta_a, @delta_b = parse_balanced_deltas(spec)
      when "three_pc_partition_split_brain"
        @amount = parse_optional_int(spec, %w[amount amt], 5, "amount")
        @delta_a = parse_optional_int(spec, %w[delta delta_a dA deltaA d], @amount, "delta")
        @delta_b = 0
      end
    end

    def parse_balanced_deltas(spec)
      _found, container = fetch_first(spec, %w[deltas delta])
      if Hash === container
        found_a, da = fetch_first(container, %w[a dA delta_a A])
        found_b, db = fetch_first(container, %w[b dB delta_b B])
        da = validate_int(da, "dA") if found_a
        db = validate_int(db, "dB") if found_b
        return [@amount, -@amount] if !found_a && !found_b
        return [da, -da] if found_a && !found_b
        return [-db, db] if !found_a && found_b
        return [da, db]
      end
      found_a, da = fetch_first(spec, %w[dA delta_a deltaA])
      found_b, db = fetch_first(spec, %w[dB delta_b deltaB])
      if !found_a
        found_delta, delta = fetch_first(spec, %w[delta d])
        if found_delta && !found_b
          found_a = true
          da = delta
        end
      end
      if !found_a && !found_b
        found_amt, amt = fetch_first(spec, %w[amount amt])
        if found_amt
          found_a = true
          da = amt
        end
      end
      if !found_a && !found_b
        found_a = true
        da = @amount
      end
      da = validate_int(da, "dA") if found_a
      db = validate_int(db, "dB") if found_b
      if found_a && !found_b
        db = -da
      elsif !found_a && found_b
        da = -db
      end
      [da, db]
    end

    def validate_parameters
      [@initial_a, @initial_b].each { |v| ensure_sqlite_range(v) }
      case @scenario
      when "ar_balanced_transfer", "ar_rollback_isolation"
        raise ArgumentError, "amount must be positive" unless @amount.positive?
        ensure_sqlite_range(@amount)
        if @scenario == "ar_balanced_transfer"
          ensure_sqlite_range(@initial_a - @amount)
          ensure_sqlite_range(@initial_b + @amount)
        end
      when "three_pc_no_partition"
        [@delta_a, @delta_b].each { |v| ensure_sqlite_range(v) }
        raise ArgumentError, "delta_a + delta_b must be zero" unless @delta_a + @delta_b == 0
        ensure_sqlite_range(@initial_a + @delta_a)
        ensure_sqlite_range(@initial_b + @delta_b)
      when "three_pc_partition_split_brain"
        ensure_sqlite_range(@delta_a)
        raise ArgumentError, "delta must be nonzero" if @delta_a.zero?
        ensure_sqlite_range(@initial_a + @delta_a)
      end
    end

    def base_report
      {
        "scenario" => @scenario,
        "protocol" => @scenario,
        "initial_a" => @initial_a,
        "initial_b" => @initial_b,
        "initial" => { "a" => @initial_a, "b" => @initial_b },
        "initial_total" => @initial_a + @initial_b,
        "amount" => @amount,
        "delta_a" => @delta_a,
        "delta_b" => @delta_b,
        "dA" => @delta_a,
        "dB" => @delta_b,
        "deltas" => { "a" => @delta_a, "b" => @delta_b }
      }
    end

    def base_unknown
      base_report.merge(UNKNOWNS).merge("unknowns" => UNKNOWNS.dup)
    end

    def ensure_ar_classes
      unless self.class.const_defined?(:ShardABase, false)
        shard_a = Class.new(ActiveRecord::Base)
        shard_a.abstract_class = true
        self.class.const_set(:ShardABase, shard_a)
        shard_b = Class.new(ActiveRecord::Base)
        shard_b.abstract_class = true
        self.class.const_set(:ShardBBase, shard_b)
        account_a = Class.new(shard_a) { self.table_name = "accounts" }
        self.class.const_set(:AccountShardA, account_a)
        account_b = Class.new(shard_b) { self.table_name = "accounts" }
        self.class.const_set(:AccountShardB, account_b)
      end
      [
        self.class.const_get(:ShardABase, false),
        self.class.const_get(:ShardBBase, false),
        self.class.const_get(:AccountShardA, false),
        self.class.const_get(:AccountShardB, false)
      ]
    end

    def cleanup_db_files(paths)
      paths.each do |path|
        [path, "#{path}-wal", "#{path}-shm", "#{path}-journal"].each do |file|
          File.delete(file) if File.file?(file)
        end
      end
    end

    def prepare_ar_table(shard, account, balance)
      shard.connection.create_table(:accounts, force: true) do |t|
        t.integer :balance, null: false
      end
      account.reset_column_information
      account.create!(id: 1, balance: balance)
    end

    def execute_balanced_transfer(account_a, account_b)
      account_a.transaction do
        record = account_a.find(1)
        record.update!(balance: record.balance - @amount)
      end
      account_b.transaction do
        record = account_b.find(1)
        record.update!(balance: record.balance + @amount)
      end
    end

    def execute_rollback_isolation(account_a)
      account_a.transaction do
        record = account_a.find(1)
        record.update!(balance: record.balance - @amount)
        raise ActiveRecord::Rollback
      end
    end

    def classify_sql_operation(sql)
      case sql
      when /\A\s*BEGIN\b/i then :begin
      when /\A\s*UPDATE\b/i then :update
      when /\A\s*SELECT\b/i then :select
      when /\A\s*(?:COMMIT|ROLLBACK)\b/i then :transaction_end
      else :other
      end
    end

    def extract_update_delta(payload)
      binds = payload[:binds]
      return nil unless binds.is_a?(Array)
      balance_bind = binds.find { |b| b.respond_to?(:name) && b.name.to_s == "balance" }
      return nil unless balance_bind
      new_value = balance_bind.respond_to?(:value) ? balance_bind.value : nil
      old_value =
        if balance_bind.respond_to?(:original_value)
          balance_bind.original_value
        else
          original = balance_bind.instance_variable_get(:@original_attribute)
          original && original.respond_to?(:value) ? original.value : nil
        end
      return new_value - old_value if Integer === new_value && Integer === old_value
      nil
    end

    def capture_ar_notifications(conn_map)
      events = []
      outcomes = []
      sql_count = 0
      transaction_count = 0
      callback = proc do |name, _start, _finish, _id, payload|
        shard = conn_map[payload[:connection]&.object_id]
        next unless shard
        case name
        when "sql.active_record"
          sql_count += 1
          case classify_sql_operation(payload[:sql].to_s)
          when :begin
            events << { "kind" => "beginTx", "shard" => shard }
          when :update
            delta = extract_update_delta(payload)
            events << if Integer === delta
                        { "kind" => "update", "shard" => shard, "delta" => delta }
                      else
                        { "kind" => "unknownUpdate", "shard" => shard }
                      end
          end
        when "transaction.active_record"
          transaction_count += 1
          outcome = payload[:outcome].to_s
          next unless outcome == "commit" || outcome == "rollback"
          outcomes << { "shard" => shard, "outcome" => outcome }
          events << { "kind" => outcome == "commit" ? "commitTx" : "rollbackTx", "shard" => shard }
        end
      end
      matcher = /\Asql\.active_record\z|\Atransaction\.active_record\z/
      ActiveSupport::Notifications.subscribed(callback, matcher) { yield }
      {
        events: events,
        outcomes: outcomes,
        sql_count: sql_count,
        transaction_count: transaction_count
      }
    end

    def read_sqlite_balance(path)
      db = SQLite3::Database.new(path, readonly: true)
      db.busy_timeout = 5000
      value = db.get_first_value("SELECT balance FROM accounts WHERE id = 1")
      raise "missing balance row" unless Integer === value
      value
    ensure
      db&.close
    end

    def disconnect_ar(*classes)
      classes.compact.each do |klass|
        klass.connection_pool.disconnect!
      rescue StandardError
        nil
      end
    end

    def canonical_event(event)
      case event["kind"]
      when "beginTx" then "beginTx #{event["shard"]}"
      when "update" then "update #{event["shard"]} #{event["delta"]}"
      when "commitTx" then "commitTx #{event["shard"]}"
      when "rollbackTx" then "rollbackTx #{event["shard"]}"
      else "#{event["kind"]} #{event["shard"]}"
      end
    end

    def simulate_events(events)
      balances = [@initial_a, @initial_b]
      buffers = [0, 0]
      active = [false, false]
      events.each do |event|
        shard = event["shard"]
        return nil unless shard == 0 || shard == 1
        case event["kind"]
        when "beginTx"
          buffers[shard] = 0
          active[shard] = true
        when "update"
          delta = event["delta"]
          return nil unless Integer === delta
          buffers[shard] += delta if active[shard]
        when "commitTx"
          if active[shard]
            balances[shard] += buffers[shard]
            buffers[shard] = 0
            active[shard] = false
          end
        when "rollbackTx"
          if active[shard]
            buffers[shard] = 0
            active[shard] = false
          end
        else
          return nil
        end
      end
      {
        "a" => balances[0], "b" => balances[1],
        "buffer0" => buffers[0], "buffer1" => buffers[1],
        "active0" => active[0], "active1" => active[1]
      }
    end

    def build_ar_report(captured, observed_a, observed_b)
      events = captured[:events]
      outcomes = captured[:outcomes]
      simulated = simulate_events(events)
      simulated_a = simulated && simulated["a"]
      simulated_b = simulated && simulated["b"]
      final_total = observed_a + observed_b
      initial_total = @initial_a + @initial_b
      events_match_db = !simulated.nil? && simulated_a == observed_a && simulated_b == observed_b
      result =
        if @scenario == "ar_balanced_transfer"
          expected = [
            { "kind" => "beginTx", "shard" => 0 },
            { "kind" => "update", "shard" => 0, "delta" => -@amount },
            { "kind" => "commitTx", "shard" => 0 },
            { "kind" => "beginTx", "shard" => 1 },
            { "kind" => "update", "shard" => 1, "delta" => @amount },
            { "kind" => "commitTx", "shard" => 1 }
          ]
          expected_outcomes = [
            { "shard" => 0, "outcome" => "commit" },
            { "shard" => 1, "outcome" => "commit" }
          ]
          expected_balances = [@initial_a - @amount, @initial_b + @amount]
          ok = events == expected && outcomes == expected_outcomes &&
               [observed_a, observed_b] == expected_balances &&
               final_total == initial_total && events_match_db &&
               observed_a >= 0 && observed_b >= 0
          {
            "status" => ok ? "checked" : "unknown", "checked" => ok,
            "final_a" => observed_a, "final_b" => observed_b,
            "final_total" => final_total, "sum_preserved" => final_total == initial_total,
            "total_preserved" => final_total == initial_total,
            "events_well_formed" => events == expected,
            "expected_a" => expected_balances[0], "expected_b" => expected_balances[1]
          }
        else
          expected = [
            { "kind" => "beginTx", "shard" => 0 },
            { "kind" => "update", "shard" => 0, "delta" => -@amount },
            { "kind" => "rollbackTx", "shard" => 0 }
          ]
          expected_outcomes = [{ "shard" => 0, "outcome" => "rollback" }]
          preserved = observed_a == @initial_a && observed_b == @initial_b
          ok = events == expected && outcomes == expected_outcomes &&
               preserved && events_match_db && final_total == initial_total
          {
            "status" => ok ? "checked" : "unknown", "checked" => ok,
            "final_a" => observed_a, "final_b" => observed_b,
            "final_total" => final_total, "sum_preserved" => preserved,
            "total_preserved" => preserved, "balances_preserved" => preserved,
            "rollback_observed" => outcomes == expected_outcomes,
            "events_well_formed" => events == expected
          }
        end
      counts = {
        "sql" => captured[:sql_count],
        "transaction" => captured[:transaction_count],
        "total" => captured[:sql_count] + captured[:transaction_count]
      }
      result.merge(
        "runtime" => "activerecord",
        "active_record_version" => ActiveRecord::VERSION::STRING,
        "sqlite3_version" => SQLite3::VERSION,
        "database_files" => ["ar_shard_a.sqlite3", "ar_shard_b.sqlite3"],
        "observed_a" => observed_a, "observed_b" => observed_b,
        "simulated_a" => simulated_a, "simulated_b" => simulated_b,
        "events_match_db" => events_match_db,
        "ar_events" => events,
        "events" => events.map { |event| canonical_event(event) },
        "transaction_outcomes" => outcomes,
        "outcomes" => outcomes.map { |outcome| outcome["outcome"] },
        "notification_counts" => counts,
        "notifications" => counts,
        "sql_text_stored" => false,
        "raw_sql_stored" => false
      )
    end

    def run_three_pc_no_partition(_dir)
      final_a = @initial_a + @delta_a
      final_b = @initial_b + @delta_b
      final_total = final_a + final_b
      initial_total = @initial_a + @initial_b
      ok = final_total == initial_total && @delta_a + @delta_b == 0
      {
        "status" => ok ? "checked" : "unknown",
        "checked" => ok,
        "phase_a" => "committed", "phase_b" => "committed",
        "final_a" => final_a, "final_b" => final_b,
        "final_total" => final_total,
        "final" => { "a" => final_a, "b" => final_b },
        "sum_preserved" => final_total == initial_total,
        "total_preserved" => final_total == initial_total,
        "non_blocking" => true,
        "converged" => true,
        "waiting_abort" => {
          "phase_a" => "aborted", "phase_b" => "aborted",
          "balance_a" => @initial_a, "balance_b" => @initial_b
        }
      }
    end

    def run_three_pc_partition_split_brain(_dir)
      final_a = @initial_a + @delta_a
      final_b = @initial_b
      final_total = final_a + final_b
      initial_total = @initial_a + @initial_b
      violated = final_total != initial_total && @delta_a != 0
      {
        "status" => violated ? "violated" : "unknown",
        "checked" => false,
        "violated" => violated,
        "split_brain" => violated,
        "phase_a" => "committed", "phase_b" => "aborted",
        "final_a" => final_a, "final_b" => final_b,
        "final_total" => final_total,
        "final" => { "a" => final_a, "b" => final_b },
        "delta" => @delta_a,
        "difference" => final_total - initial_total,
        "sum_preserved" => final_total == initial_total,
        "total_preserved" => final_total == initial_total,
        "partition" => "network_partition",
        "timeout_a" => "commit", "timeout_b" => "abort"
      }
    end

    def base_lean
      @base_lean ||= File.read(File.expand_path("../../Rails/GenMultiDbRails.lean", __dir__),
                               encoding: "UTF-8")
    end

    def lean_int(value)
      raise ArgumentError, "expected integer" unless Integer === value
      "(#{value} : Int)"
    end

    def lean_nat(value)
      raise ArgumentError, "expected natural" unless Integer === value && value >= 0
      "(#{value} : Nat)"
    end

    def lean_event(event)
      raise ArgumentError, "invalid event" unless Hash === event
      shard = event.fetch("shard")
      raise ArgumentError, "invalid shard" unless Integer === shard && shard >= 0
      case event.fetch("kind")
      when "beginTx" then "ArEvent.beginTx #{lean_nat(shard)}"
      when "update" then "ArEvent.update #{lean_nat(shard)} #{lean_int(event.fetch("delta"))}"
      when "commitTx" then "ArEvent.commitTx #{lean_nat(shard)}"
      when "rollbackTx" then "ArEvent.rollbackTx #{lean_nat(shard)}"
      else raise ArgumentError, "unsupported event kind"
      end
    end

    def lean_event_list(events)
      raise ArgumentError, "invalid events" unless Array === events && !events.empty?
      "[#{events.map { |event| lean_event(event) }.join(", ")}]"
    end

    def lean_ar_balanced(report)
      ia = lean_int(report.fetch("initial_a"))
      ib = lean_int(report.fetch("initial_b"))
      amt = lean_int(report.fetch("amount"))
      fa = lean_int(report.fetch("final_a"))
      fb = lean_int(report.fetch("final_b"))
      ft = lean_int(report.fetch("final_total"))
      it = lean_int(report.fetch("initial_total"))
      events = lean_event_list(report.fetch("ar_events"))
      <<~LEAN
        def concreteEvents : List ArEvent := #{events}
        def concreteInit : ArState := arInit #{ia} #{ib}
        def concreteExpectedEvents : List ArEvent := arBalancedEvents #{amt}
        def concreteFinal : ArState := runAr concreteInit concreteEvents

        theorem concreteBalancedEvents :
            concreteEvents = concreteExpectedEvents := by decide +kernel

        theorem concreteBalancedState :
            concreteFinal.balance0 = #{fa} ∧
            concreteFinal.balance1 = #{fb} ∧
            concreteFinal.balance0 + concreteFinal.balance1 = #{ft} ∧
            concreteFinal.balance0 + concreteFinal.balance1 = #{it} := by decide +kernel

        theorem concreteBalancedGeneral :
            let base := arInit #{ia} #{ib}
            let final := runAr base (arBalancedEvents #{amt})
            final.balance0 + final.balance1 = base.balance0 + base.balance1 :=
          ar_balanced_dual_commit_preserves_total #{ia} #{ib} #{amt}
      LEAN
    end

    def lean_ar_rollback(report)
      ia = lean_int(report.fetch("initial_a"))
      ib = lean_int(report.fetch("initial_b"))
      amt = lean_int(report.fetch("amount"))
      fa = lean_int(report.fetch("final_a"))
      fb = lean_int(report.fetch("final_b"))
      it = lean_int(report.fetch("initial_total"))
      events = lean_event_list(report.fetch("ar_events"))
      neg_amt = lean_int(-@amount)
      <<~LEAN
        def concreteEvents : List ArEvent := #{events}
        def concreteInit : ArState := arInit #{ia} #{ib}
        def concreteFinal : ArState := runAr concreteInit concreteEvents

        theorem concreteRollbackState :
            concreteFinal.balance0 = #{fa} ∧
            concreteFinal.balance1 = #{fb} ∧
            concreteFinal.balance0 = #{ia} ∧
            concreteFinal.balance1 = #{ib} ∧
            concreteFinal.buffer0 = 0 ∧ concreteFinal.buffer1 = 0 ∧
            concreteFinal.active0 = false ∧ concreteFinal.active1 = false ∧
            concreteFinal.balance0 + concreteFinal.balance1 = #{it} := by decide +kernel

        theorem concreteRollbackGeneral :
            let base := arInit #{ia} #{ib}
            let after :=
              stepAr (stepAr (stepAr base (ArEvent.beginTx 0)) (ArEvent.update 0 #{neg_amt})) (ArEvent.rollbackTx 0)
            after = base ∧ after.balance0 = #{ia} ∧ after.balance1 = #{ib} := by
          simpa using ar_rollback_restores_shard #{ia} #{ib} 0 #{neg_amt}
      LEAN
    end

    def lean_three_pc_no_partition(report)
      ia = lean_int(report.fetch("initial_a"))
      ib = lean_int(report.fetch("initial_b"))
      da = lean_int(report.fetch("delta_a"))
      db = lean_int(report.fetch("delta_b"))
      fa = lean_int(report.fetch("final_a"))
      fb = lean_int(report.fetch("final_b"))
      ft = lean_int(report.fetch("final_total"))
      it = lean_int(report.fetch("initial_total"))
      <<~LEAN
        def concreteInitA : Int := #{ia}
        def concreteInitB : Int := #{ib}
        def concreteDeltaA : Int := #{da}
        def concreteDeltaB : Int := #{db}
        def concreteNodeA : Node3 :=
          node3TimeoutCommit (node3PreCommit (node3Init concreteInitA) concreteDeltaA)
        def concreteNodeB : Node3 :=
          node3TimeoutCommit (node3PreCommit (node3Init concreteInitB) concreteDeltaB)
        def concreteWaitA : Node3 :=
          node3TimeoutAbort (node3Wait (node3Init concreteInitA))
        def concreteWaitB : Node3 :=
          node3TimeoutAbort (node3Wait (node3Init concreteInitB))

        theorem concreteNoPartitionState :
            concreteNodeA.phase = .committed ∧ concreteNodeB.phase = .committed ∧
            concreteNodeA.balance = #{fa} ∧ concreteNodeB.balance = #{fb} ∧
            concreteNodeA.balance + concreteNodeB.balance = #{ft} ∧
            concreteNodeA.balance + concreteNodeB.balance = #{it} ∧
            concreteDeltaA + concreteDeltaB = 0 := by decide +kernel

        theorem concreteWaitingAbortState :
            concreteWaitA.phase = .aborted ∧ concreteWaitB.phase = .aborted ∧
            concreteWaitA.balance = concreteInitA ∧ concreteWaitB.balance = concreteInitB ∧
            concreteWaitA.balance + concreteWaitB.balance = #{it} := by decide +kernel

        theorem concreteNoPartitionGeneral :
            let a := node3TimeoutCommit (node3PreCommit (node3Init #{ia}) #{da})
            let b := node3TimeoutCommit (node3PreCommit (node3Init #{ib}) #{db})
            a.phase = .committed ∧ b.phase = .committed ∧
            a.balance + b.balance = #{ia} + #{ib} := by
          have hsum : #{da} + #{db} = 0 := by decide +kernel
          exact three_pc_no_partition_precommit_safe #{ia} #{ib} #{da} #{db} hsum

        theorem concreteWaitingAbortGeneral :
            let a := node3TimeoutAbort (node3Wait (node3Init #{ia}))
            let b := node3TimeoutAbort (node3Wait (node3Init #{ib}))
            a.phase = .aborted ∧ b.phase = .aborted ∧
            a.balance = #{ia} ∧ b.balance = #{ib} ∧
            a.balance + b.balance = #{ia} + #{ib} :=
          three_pc_no_partition_waiting_abort_safe #{ia} #{ib}
      LEAN
    end

    def lean_three_pc_split_brain(report)
      ia = lean_int(report.fetch("initial_a"))
      ib = lean_int(report.fetch("initial_b"))
      delta = lean_int(report.fetch("delta"))
      fa = lean_int(report.fetch("final_a"))
      fb = lean_int(report.fetch("final_b"))
      ft = lean_int(report.fetch("final_total"))
      it = lean_int(report.fetch("initial_total"))
      <<~LEAN
        def concreteInitA : Int := #{ia}
        def concreteInitB : Int := #{ib}
        def concreteDelta : Int := #{delta}
        def concreteNodeA : Node3 :=
          node3TimeoutCommit (node3PreCommit (node3Init concreteInitA) concreteDelta)
        def concreteNodeB : Node3 :=
          node3TimeoutAbort (node3Wait (node3Init concreteInitB))

        theorem concreteSplitBrainState :
            concreteNodeA.phase = .committed ∧ concreteNodeB.phase = .aborted ∧
            concreteNodeA.balance = #{fa} ∧ concreteNodeB.balance = #{fb} ∧
            concreteNodeA.balance + concreteNodeB.balance = #{ft} ∧
            concreteNodeA.balance + concreteNodeB.balance ≠ #{it} ∧
            concreteDelta ≠ 0 := by decide +kernel

        theorem concreteSplitBrainGeneral :
            ∃ (initA initB d : Int),
              d ≠ 0 ∧
              let a := node3TimeoutCommit (node3PreCommit (node3Init initA) d)
              let b := node3TimeoutAbort (node3Wait (node3Init initB))
              a.phase = .committed ∧ b.phase = .aborted ∧
              a.balance + b.balance ≠ initA + initB :=
          three_pc_partition_split_brain_exists
      LEAN
    end
  end
end
