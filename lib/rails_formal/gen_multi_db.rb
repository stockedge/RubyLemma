# frozen_string_literal: true
require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require_relative "gen_audit"

module RailsFormal
  # W74: two independent SQLite shard files model cross-database consistency,
  # persistent-log saga compensation and cross-shard write skew.
  class GenMultiDb
    PROTOCOLS = %w[
      naive_dual_commit
      saga_compensation
      cross_db_write_skew
      serialized_cross_db
    ].freeze

    UNKNOWNS = {
      "external_db_engine_correctness" => "unknown",
      "power_loss_durability" => "unknown",
      "arbitrary_sql_equivalence" => "unknown",
      "non_blocking_atomic_commit_under_partition" => "unknown"
    }.freeze

    SQLITE_MIN = -(2**63)
    SQLITE_MAX = (2**63) - 1

    attr_reader :protocol, :initial_a, :initial_b, :amount, :min_total, :tx_id

    def initialize(spec)
      raise ArgumentError, "model must be a JSON object" unless Hash === spec
      @protocol = fetch_first(spec, %w[protocol kind]).last
      raise ArgumentError, "unsupported protocol" unless String === @protocol && PROTOCOLS.include?(@protocol)

      parse_initial(spec)
      @amount = parse_integer_field(spec, %w[amount debit debit_amount], 5, "amount")
      @min_total = parse_integer_field(spec, %w[min_total minimum_total minTotal], 6, "min_total")
      found_tx, tx = fetch_first(spec, %w[tx_id saga_id])
      @tx_id = found_tx ? validate_int(tx, "tx_id") : 1
      raise ArgumentError, "tx_id out of range" unless @tx_id.between?(SQLITE_MIN, SQLITE_MAX)

      validate_protocol_parameters
    end

    def run(dir)
      FileUtils.mkdir_p(dir)
      cleanup_shards(dir)
      require "sqlite3"
      body = case @protocol
             when "naive_dual_commit" then run_naive(dir)
             when "saga_compensation" then run_saga(dir)
             when "cross_db_write_skew" then run_write_skew(dir)
             when "serialized_cross_db" then run_serialized(dir)
             end
      report = body.merge(UNKNOWNS).merge("unknowns" => UNKNOWNS.dup)
      cert = GenAudit.verify(dir, "multi_db.lean", lean(report))
      report["certificate"] = cert
      if cert["status"] != "proved"
        report["model_status"] = report["status"]
        report["status"] = cert["status"] == "blocked" ? "blocked" : "unknown"
      end
      report
    rescue LoadError => e
      UNKNOWNS.merge("status" => "blocked", "reason" => e.message, "unknowns" => UNKNOWNS.dup)
    rescue StandardError => e
      UNKNOWNS.merge("status" => "unknown", "reason" => e.message, "unknowns" => UNKNOWNS.dup)
    end

    def lean(report)
      raise ArgumentError, "report must be an object" unless Hash === report
      code = +base_lean
      code << "\nopen GenMultiDb\n\n"
      code << case report.fetch("protocol")
              when "naive_dual_commit" then lean_naive(report)
              when "saga_compensation" then lean_saga(report)
              when "cross_db_write_skew" then lean_write_skew(report)
              when "serialized_cross_db" then lean_serialized(report)
              else raise ArgumentError, "unsupported protocol"
              end
      code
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

    def parse_integer_field(spec, keys, default, name)
      found, value = fetch_first(spec, keys)
      value = default unless found
      validate_int(value, name)
    end

    def parse_initial(spec)
      found, init = fetch_first(spec, %w[initial db])
      if found
        raise ArgumentError, "initial must be an object" unless Hash === init
        found_a, a = fetch_first(init, %w[a dbA db_a shard_a shardA initial_a A])
        found_b, b = fetch_first(init, %w[b dbB db_b shard_b shardB initial_b B])
      else
        found_a, a = fetch_first(spec, %w[initial_a a])
        found_b, b = fetch_first(spec, %w[initial_b b])
      end
      unless found_a && found_b
        defaults = %w[naive_dual_commit saga_compensation].include?(@protocol) ? [10, 0] : [6, 6]
        a = defaults[0] unless found_a
        b = defaults[1] unless found_b
      end
      @initial_a = validate_int(a, "initial_a")
      @initial_b = validate_int(b, "initial_b")
    end

    def validate_protocol_parameters
      case @protocol
      when "naive_dual_commit"
        raise ArgumentError, "amount must be nonzero" if @amount.zero?
        ensure_arithmetic([@initial_a - @amount, @initial_b])
      when "saga_compensation"
        raise ArgumentError, "amount must be positive" unless @amount.positive?
        ensure_arithmetic([@initial_a - @amount, @initial_a + @amount, @initial_b])
      when "cross_db_write_skew", "serialized_cross_db"
        raise ArgumentError, "amount must be positive" unless @amount.positive?
        raise ArgumentError, "initial total must satisfy min_total" if @initial_a + @initial_b < @min_total
        ensure_arithmetic([@initial_a - @amount, @initial_b - @amount, @initial_a + @initial_b - @amount])
      end
    end

    def ensure_arithmetic(values)
      raise ArgumentError, "integer overflow" unless values.all? { |v| v.between?(SQLITE_MIN, SQLITE_MAX) }
    end

    def cleanup_shards(dir)
      %w[shard_a.sqlite3 shard_b.sqlite3].each do |name|
        base = File.join(dir, name)
        [base, "#{base}-wal", "#{base}-shm", "#{base}-journal"].each do |path|
          File.delete(path) if File.file?(path)
        end
      end
    end

    def shard_paths(dir)
      [File.join(dir, "shard_a.sqlite3"), File.join(dir, "shard_b.sqlite3")]
    end

    def setup_shard(path, balance, saga: false)
      db = SQLite3::Database.new(path)
      db.busy_timeout = 5000
      mode = db.get_first_value("PRAGMA journal_mode=WAL")
      raise "WAL unavailable" unless mode.to_s.downcase == "wal"
      db.execute("CREATE TABLE accounts(id INTEGER PRIMARY KEY, balance INTEGER NOT NULL)")
      db.execute("INSERT INTO accounts(id, balance) VALUES(1, ?)", [balance])
      if saga
        db.execute("CREATE TABLE saga_log(id INTEGER PRIMARY KEY, amount INTEGER NOT NULL, compensated INTEGER NOT NULL)")
      end
    ensure
      db&.close
    end

    def open_rw(path)
      db = SQLite3::Database.new(path)
      db.busy_timeout = 5000
      db
    end

    def read_balance(path)
      db = SQLite3::Database.new(path, readonly: true)
      db.busy_timeout = 5000
      value = db.get_first_value("SELECT balance FROM accounts WHERE id = 1")
      raise "missing balance row" unless Integer === value
      value
    ensure
      db&.close
    end

    def read_saga_log(path)
      db = SQLite3::Database.new(path, readonly: true)
      db.busy_timeout = 5000
      db.execute("SELECT id, amount, compensated FROM saga_log ORDER BY id").map do |id, amount, compensated|
        {"id" => id, "amount" => amount, "compensated" => compensated != 0}
      end
    ensure
      db&.close
    end

    def run_child(dir, filename, source)
      path = File.join(dir, filename)
      File.binwrite(path, source)
      out, err, status = Open3.capture3(RbConfig.ruby, path)
      [status.exitstatus, out, err]
    rescue StandardError => e
      [nil, "", e.message]
    end

    def finish_read_txn(db)
      db.execute("COMMIT")
    rescue StandardError
      begin
        db.execute("ROLLBACK")
      rescue StandardError
        nil
      end
    end

    def compensate_once(path)
      db = SQLite3::Database.new(path)
      db.busy_timeout = 5000
      count = 0
      db.transaction(:immediate) do
        rows = db.execute("SELECT id, amount FROM saga_log WHERE compensated = 0 ORDER BY id")
        rows.each do |id, amount|
          db.execute("UPDATE accounts SET balance = balance + ? WHERE id = 1", [amount])
          db.execute("UPDATE saga_log SET compensated = 1 WHERE id = ? AND compensated = 0", [id])
          count += 1
        end
      end
      count
    ensure
      db&.close
    end

    def run_naive(dir)
      a_path, b_path = shard_paths(dir)
      setup_shard(a_path, @initial_a)
      setup_shard(b_path, @initial_b)
      child = <<~RUBY
        require "sqlite3"
        db = SQLite3::Database.new(#{File.expand_path(a_path).inspect})
        db.busy_timeout = 5000
        db.transaction(:immediate) do
          db.execute("UPDATE accounts SET balance = balance - ? WHERE id = 1", [#{@amount}])
        end
        db.close
        exit! 79
      RUBY
      code, = run_child(dir, "child_naive.rb", child)
      a_after = read_balance(a_path)
      b_after = read_balance(b_path)
      initial_total = @initial_a + @initial_b
      torn_total = a_after + b_after
      violated = torn_total != initial_total
      status = if code == 79 && violated && a_after == @initial_a - @amount && b_after == @initial_b
                 "violated"
               else
                 "unknown"
               end
      {
        "protocol" => @protocol,
        "status" => status,
        "initial_a" => @initial_a,
        "initial_b" => @initial_b,
        "initial" => {"a" => @initial_a, "b" => @initial_b},
        "initial_total" => initial_total,
        "amount" => @amount,
        "child_exit_code" => code,
        "shard_a_after" => a_after,
        "shard_b_after" => b_after,
        "torn_total" => torn_total,
        "violated" => violated
      }
    end

    def run_saga(dir)
      a_path, b_path = shard_paths(dir)
      setup_shard(a_path, @initial_a, saga: true)
      setup_shard(b_path, @initial_b)
      child = <<~RUBY
        require "sqlite3"
        db = SQLite3::Database.new(#{File.expand_path(a_path).inspect})
        db.busy_timeout = 5000
        db.transaction(:immediate) do
          db.execute("UPDATE accounts SET balance = balance - ? WHERE id = 1", [#{@amount}])
          db.execute("INSERT INTO saga_log(id, amount, compensated) VALUES(?, ?, 0)", [#{@tx_id}, #{@amount}])
        end
        db.close
        exit! 79
      RUBY
      code, = run_child(dir, "child_saga.rb", child)
      initial_total = @initial_a + @initial_b
      intermediate_a = read_balance(a_path)
      intermediate_b = read_balance(b_path)
      intermediate_sum = intermediate_a + intermediate_b
      intermediate_visible = intermediate_sum < initial_total
      log_after_begin = read_saga_log(a_path)
      runs = []
      2.times do |i|
        compensated = compensate_once(a_path)
        a_now = read_balance(a_path)
        b_now = read_balance(b_path)
        runs << {
          "run" => i + 1,
          "compensated" => compensated,
          "db_a" => a_now,
          "db_b" => b_now,
          "total" => a_now + b_now
        }
      end
      final_a = runs.last["db_a"]
      final_b = runs.last["db_b"]
      final_total = final_a + final_b
      log_final = read_saga_log(a_path)
      compensation_count = runs.sum { |row| row["compensated"] }
      restored = final_a == @initial_a && final_b == @initial_b &&
                 final_total == initial_total && compensation_count == 1 &&
                 runs.last["compensated"].zero? &&
                 log_final.size == 1 && log_final.first["compensated"] == true
      status = if code == 79 && intermediate_visible && restored
                 "restored"
               else
                 "unknown"
               end
      {
        "protocol" => @protocol,
        "status" => status,
        "initial_a" => @initial_a,
        "initial_b" => @initial_b,
        "initial" => {"a" => @initial_a, "b" => @initial_b},
        "initial_total" => initial_total,
        "amount" => @amount,
        "tx_id" => @tx_id,
        "child_exit_code" => code,
        "intermediate_a" => intermediate_a,
        "intermediate_b" => intermediate_b,
        "intermediate_sum" => intermediate_sum,
        "intermediate_visible" => intermediate_visible,
        "log_after_begin" => log_after_begin,
        "compensation_runs" => runs,
        "compensation_count" => compensation_count,
        "log_final" => log_final,
        "final_a" => final_a,
        "final_b" => final_b,
        "final" => {"a" => final_a, "b" => final_b},
        "final_total" => final_total,
        "restored" => restored
      }
    end

    def run_write_skew(dir)
      a_path, b_path = shard_paths(dir)
      setup_shard(a_path, @initial_a)
      setup_shard(b_path, @initial_b)
      conns = {}
      t1_error = nil
      t2_error = nil
      t1_guard = false
      t2_guard = false
      t1_snap_a = t1_snap_b = t2_snap_a = t2_snap_b = nil
      begin
        t1a = conns[:t1a] = open_rw(a_path)
        t1b = conns[:t1b] = open_rw(b_path)
        t2a = conns[:t2a] = open_rw(a_path)
        t2b = conns[:t2b] = open_rw(b_path)
        [t1a, t1b, t2a, t2b].each { |db| db.execute("BEGIN") }
        t1_snap_a = t1a.get_first_value("SELECT balance FROM accounts WHERE id = 1")
        t1_snap_b = t1b.get_first_value("SELECT balance FROM accounts WHERE id = 1")
        t2_snap_a = t2a.get_first_value("SELECT balance FROM accounts WHERE id = 1")
        t2_snap_b = t2b.get_first_value("SELECT balance FROM accounts WHERE id = 1")
        t1_guard = t1_snap_a + t1_snap_b - @amount >= @min_total
        t2_guard = t2_snap_a + t2_snap_b - @amount >= @min_total
        if t1_guard
          begin
            t1a.execute("UPDATE accounts SET balance = balance - ? WHERE id = 1", [@amount])
            t1a.execute("COMMIT")
          rescue StandardError => e
            t1_error = "#{e.class}: #{e.message}"
            begin
              t1a.execute("ROLLBACK")
            rescue StandardError
              nil
            end
          end
        else
          finish_read_txn(t1a)
        end
        finish_read_txn(t1b)
        mid_a = read_balance(a_path)
        mid_b = read_balance(b_path)
        if t2_guard
          begin
            t2b.execute("UPDATE accounts SET balance = balance - ? WHERE id = 1", [@amount])
            t2b.execute("COMMIT")
          rescue StandardError => e
            t2_error = "#{e.class}: #{e.message}"
            begin
              t2b.execute("ROLLBACK")
            rescue StandardError
              nil
            end
          end
        else
          finish_read_txn(t2b)
        end
        finish_read_txn(t2a)
      ensure
        conns.each_value do |db|
          begin
            db.close unless db.closed?
          rescue StandardError
            nil
          end
        end
      end
      final_a = read_balance(a_path)
      final_b = read_balance(b_path)
      final_total = final_a + final_b
      t1_commit_succeeded = t1_guard && t1_error.nil?
      t2_commit_succeeded = t2_guard && t2_error.nil?
      both_commits_succeeded = t1_commit_succeeded && t2_commit_succeeded
      violated = both_commits_succeeded && final_total < @min_total
      status = if both_commits_succeeded && final_total < @min_total
                 "violated"
               elsif t1_error.nil? && t2_error.nil? && final_total >= @min_total
                 "checked"
               else
                 "unknown"
               end
      {
        "protocol" => @protocol,
        "status" => status,
        "initial_a" => @initial_a,
        "initial_b" => @initial_b,
        "initial" => {"a" => @initial_a, "b" => @initial_b},
        "initial_total" => @initial_a + @initial_b,
        "amount" => @amount,
        "min_total" => @min_total,
        "snapshot_a" => t1_snap_a,
        "snapshot_b" => t1_snap_b,
        "snapshot" => {"a" => t1_snap_a, "b" => t1_snap_b},
        "t1_snapshot" => {"a" => t1_snap_a, "b" => t1_snap_b},
        "t2_snapshot" => {"a" => t2_snap_a, "b" => t2_snap_b},
        "decisions" => [t1_guard, t2_guard],
        "t1_guard_passed" => t1_guard,
        "t2_guard_passed" => t2_guard,
        "t1_commit_error" => t1_error,
        "t2_commit_error" => t2_error,
        "t1_commit_succeeded" => t1_commit_succeeded,
        "t2_commit_succeeded" => t2_commit_succeeded,
        "both_commits_succeeded" => both_commits_succeeded,
        "after_t1" => {"a" => mid_a, "b" => mid_b},
        "t1_state_a" => mid_a,
        "t1_state_b" => mid_b,
        "final_a" => final_a,
        "final_b" => final_b,
        "final" => {"a" => final_a, "b" => final_b},
        "final_total" => final_total,
        "violated" => violated
      }
    end

    def run_serialized(dir)
      a_path, b_path = shard_paths(dir)
      setup_shard(a_path, @initial_a)
      setup_shard(b_path, @initial_b)
      a = open_rw(a_path)
      b = open_rw(b_path)
      steps = []
      begin
        [[:a, @amount], [:b, @amount]].each_with_index do |(shard, amt), index|
          a.execute("BEGIN IMMEDIATE")
          b.execute("BEGIN IMMEDIATE")
          a_before = a.get_first_value("SELECT balance FROM accounts WHERE id = 1")
          b_before = b.get_first_value("SELECT balance FROM accounts WHERE id = 1")
          guard = a_before + b_before - amt >= @min_total
          if guard
            if shard == :a
              a.execute("UPDATE accounts SET balance = balance - ? WHERE id = 1", [amt])
            else
              b.execute("UPDATE accounts SET balance = balance - ? WHERE id = 1", [amt])
            end
          end
          a_after = a.get_first_value("SELECT balance FROM accounts WHERE id = 1")
          b_after = b.get_first_value("SELECT balance FROM accounts WHERE id = 1")
          a.execute("COMMIT")
          b.execute("COMMIT")
          steps << {
            "index" => index,
            "shard" => shard.to_s,
            "amount" => amt,
            "snapshot_a" => a_before,
            "snapshot_b" => b_before,
            "guard_passed" => guard,
            "committed" => true,
            "db_a_after" => a_after,
            "db_b_after" => b_after,
            "total_after" => a_after + b_after,
            "invariant_preserved" => a_after + b_after >= @min_total
          }
        end
      rescue StandardError
        begin
          a.execute("ROLLBACK")
        rescue StandardError
          nil
        end
        begin
          b.execute("ROLLBACK")
        rescue StandardError
          nil
        end
        raise
      ensure
        a&.close
        b&.close
      end
      final_a = read_balance(a_path)
      final_b = read_balance(b_path)
      final_total = final_a + final_b
      decisions = steps.map { |step| step["guard_passed"] }
      invariant_preserved = steps.all? { |step| step["invariant_preserved"] } &&
                            final_total >= @min_total &&
                            final_a == steps.last["db_a_after"] &&
                            final_b == steps.last["db_b_after"]
      status = invariant_preserved ? "checked" : "unknown"
      {
        "protocol" => @protocol,
        "status" => status,
        "initial_a" => @initial_a,
        "initial_b" => @initial_b,
        "initial" => {"a" => @initial_a, "b" => @initial_b},
        "initial_total" => @initial_a + @initial_b,
        "amount" => @amount,
        "min_total" => @min_total,
        "steps" => steps,
        "decisions" => decisions,
        "guards" => decisions,
        "t1_guard_passed" => decisions[0],
        "t2_guard_passed" => decisions[1],
        "final_a" => final_a,
        "final_b" => final_b,
        "final" => {"a" => final_a, "b" => final_b},
        "final_total" => final_total,
        "invariant_preserved" => invariant_preserved,
        "violated" => !invariant_preserved
      }
    end

    def base_lean
      @base_lean ||= File.read(File.expand_path("../../Rails/GenMultiDb.lean", __dir__), encoding: "UTF-8")
    end

    def lean_int(value)
      raise ArgumentError, "expected integer" unless Integer === value
      "(#{value} : Int)"
    end

    def lean_nat(value)
      raise ArgumentError, "expected natural" unless Integer === value && value >= 0
      "(#{value} : Nat)"
    end

    def lean_bool(value)
      raise ArgumentError, "expected boolean" unless value == true || value == false
      value ? "true" : "false"
    end

    def lean_naive(report)
      ia = report.fetch("initial_a")
      ib = report.fetch("initial_b")
      amt = report.fetch("amount")
      aa = report.fetch("shard_a_after")
      ab = report.fetch("shard_b_after")
      torn = report.fetch("torn_total")
      code = report.fetch("child_exit_code")
      violated = report.fetch("violated")
      lhs = "(commitA naiveInit naiveAmount).dbA + (commitA naiveInit naiveAmount).dbB"
      rhs = "naiveInit.dbA + naiveInit.dbB"
      relation = violated ? "#{lhs} ≠ #{rhs}" : "¬ (#{lhs} ≠ #{rhs})"
      <<~LEAN
        def naiveInit : ClusterState :=
          { dbA := #{lean_int(ia)}, dbB := #{lean_int(ib)}, sagaLog := fun _ => none }

        def naiveAmount : Int := #{lean_int(amt)}

        theorem concreteNaiveCommit :
            (commitA naiveInit naiveAmount).dbA = #{lean_int(aa)} ∧
            (commitA naiveInit naiveAmount).dbB = #{lean_int(ab)} ∧
            (commitA naiveInit naiveAmount).dbA + (commitA naiveInit naiveAmount).dbB = #{lean_int(torn)} ∧
            #{relation} := by
          decide +kernel

        theorem concreteNaiveExit : #{lean_nat(code)} = 79 := by
          decide +kernel

        theorem concreteNaiveGeneral :
            (commitA naiveInit naiveAmount).dbA + (commitA naiveInit naiveAmount).dbB ≠
              naiveInit.dbA + naiveInit.dbB := by
          apply naive_dual_commit_torn_state
          decide +kernel
      LEAN
    end

    def lean_saga(report)
      ia = report.fetch("initial_a")
      ib = report.fetch("initial_b")
      amt = report.fetch("amount")
      tx = report.fetch("tx_id")
      code = report.fetch("child_exit_code")
      inter_a = report.fetch("intermediate_a")
      inter_b = report.fetch("intermediate_b")
      inter_sum = report.fetch("intermediate_sum")
      visible = report.fetch("intermediate_visible")
      final_a = report.fetch("final_a")
      final_b = report.fetch("final_b")
      final_total = report.fetch("final_total")
      restored = report.fetch("restored")
      runs = report.fetch("compensation_runs")
      raise ArgumentError, "invalid compensation_runs" unless Array === runs && runs.size == 2
      run1 = runs[0].fetch("compensated")
      run2 = runs[1].fetch("compensated")
      count = report.fetch("compensation_count")
      inter_lhs = "sagaAfterBegin.dbA + sagaAfterBegin.dbB"
      inter_rhs = "sagaInit.dbA + sagaInit.dbB"
      visible_claim = visible ? "#{inter_lhs} < #{inter_rhs}" : "¬ (#{inter_lhs} < #{inter_rhs})"
      total_claim = restored ? "sagaRestored.dbA + sagaRestored.dbB = sagaInit.dbA + sagaInit.dbB" :
                               "¬ (sagaRestored.dbA + sagaRestored.dbB = sagaInit.dbA + sagaInit.dbB)"
      <<~LEAN
        def sagaInit : ClusterState :=
          { dbA := #{lean_int(ia)}, dbB := #{lean_int(ib)}, sagaLog := fun _ => none }

        def sagaTxId : Nat := #{lean_nat(tx)}

        def sagaAmount : Int := #{lean_int(amt)}

        def sagaAfterBegin : ClusterState := sagaBeginA sagaInit sagaTxId sagaAmount
        def sagaRestored : ClusterState := sagaCompensateA sagaAfterBegin sagaTxId
        def sagaRestoredAgain : ClusterState := sagaCompensateA sagaRestored sagaTxId

        theorem concreteSagaIntermediate :
            sagaAfterBegin.dbA = #{lean_int(inter_a)} ∧
            sagaAfterBegin.dbB = #{lean_int(inter_b)} ∧
            sagaAfterBegin.dbA + sagaAfterBegin.dbB = #{lean_int(inter_sum)} ∧
            #{visible_claim} ∧
            sagaAfterBegin.sagaLog sagaTxId = some (sagaAmount, false) := by
          decide +kernel

        theorem concreteSagaCompensation :
            sagaRestored.dbA = #{lean_int(final_a)} ∧
            sagaRestored.dbB = #{lean_int(final_b)} ∧
            sagaRestored.dbA + sagaRestored.dbB = #{lean_int(final_total)} ∧
            #{total_claim} ∧
            sagaRestoredAgain.dbA = sagaRestored.dbA ∧
            sagaRestoredAgain.dbB = sagaRestored.dbB ∧
            sagaRestored.sagaLog sagaTxId = some (sagaAmount, true) ∧
            sagaRestoredAgain.sagaLog sagaTxId = some (sagaAmount, true) := by
          decide +kernel

        theorem concreteSagaRunCounts :
            #{lean_nat(run1)} = 1 ∧ #{lean_nat(run2)} = 0 ∧ #{lean_nat(count)} = 1 := by
          decide +kernel

        theorem concreteSagaExit : #{lean_nat(code)} = 79 := by
          decide +kernel

        theorem concreteSagaGeneralRestore :
            (sagaCompensateA (sagaBeginA sagaInit sagaTxId sagaAmount) sagaTxId).dbA +
            (sagaCompensateA (sagaBeginA sagaInit sagaTxId sagaAmount) sagaTxId).dbB =
            sagaInit.dbA + sagaInit.dbB :=
          saga_compensation_restores_total sagaInit sagaTxId sagaAmount

        theorem concreteSagaGeneralIdempotent (n : Nat) :
            compensateN (sagaBeginA sagaInit sagaTxId sagaAmount) sagaTxId (n + 1) =
            sagaCompensateA (sagaBeginA sagaInit sagaTxId sagaAmount) sagaTxId :=
          saga_compensation_idempotent (sagaBeginA sagaInit sagaTxId sagaAmount) sagaTxId n

        theorem concreteSagaGeneralVisible :
            (sagaBeginA sagaInit sagaTxId sagaAmount).dbA +
            (sagaBeginA sagaInit sagaTxId sagaAmount).dbB <
            sagaInit.dbA + sagaInit.dbB := by
          apply saga_intermediate_inconsistency_visible
          decide +kernel
      LEAN
    end

    def lean_write_skew(report)
      ia = report.fetch("initial_a")
      ib = report.fetch("initial_b")
      amt = report.fetch("amount")
      min_total = report.fetch("min_total")
      snap_a = report.fetch("snapshot_a")
      snap_b = report.fetch("snapshot_b")
      t1_guard = report.fetch("t1_guard_passed")
      t2_guard = report.fetch("t2_guard_passed")
      both = report.fetch("both_commits_succeeded")
      mid_a = report.fetch("t1_state_a")
      mid_b = report.fetch("t1_state_b")
      final_a = report.fetch("final_a")
      final_b = report.fetch("final_b")
      final_total = report.fetch("final_total")
      violated = report.fetch("violated")
      lhs = "wsT2.dbA + wsT2.dbB"
      rhs = "wsMinTotal"
      claim = violated ? "#{lhs} < #{rhs}" : "¬ (#{lhs} < #{rhs})"
      guard_expr = "decide (wsSnapA + wsSnapB - wsAmount ≥ wsMinTotal)"
      <<~LEAN
        def wsInit : ClusterState :=
          { dbA := #{lean_int(ia)}, dbB := #{lean_int(ib)}, sagaLog := fun _ => none }

        def wsSnapA : Int := #{lean_int(snap_a)}
        def wsSnapB : Int := #{lean_int(snap_b)}
        def wsAmount : Int := #{lean_int(amt)}
        def wsMinTotal : Int := #{lean_int(min_total)}

        def wsT1 : ClusterState := applyOnA wsSnapA wsSnapB wsAmount wsMinTotal wsInit
        def wsT2 : ClusterState := applyOnB wsSnapA wsSnapB wsAmount wsMinTotal wsT1

        theorem concreteWriteSkewSnapshot :
            wsSnapA = wsInit.dbA ∧ wsSnapB = wsInit.dbB := by
          decide +kernel

        theorem concreteWriteSkewGuards :
            #{guard_expr} = #{lean_bool(t1_guard)} ∧
            #{guard_expr} = #{lean_bool(t2_guard)} := by
          decide +kernel

        theorem concreteWriteSkewResult :
            wsT1.dbA = #{lean_int(mid_a)} ∧
            wsT1.dbB = #{lean_int(mid_b)} ∧
            wsT2.dbA = #{lean_int(final_a)} ∧
            wsT2.dbB = #{lean_int(final_b)} ∧
            wsT2.dbA + wsT2.dbB = #{lean_int(final_total)} ∧
            #{claim} ∧
            #{lean_bool(both)} = true := by
          decide +kernel

        theorem concreteWriteSkewGeneral : True := by
          have _ := cross_db_write_skew_exists
          trivial
      LEAN
    end

    def lean_serialized(report)
      ia = report.fetch("initial_a")
      ib = report.fetch("initial_b")
      amt = report.fetch("amount")
      min_total = report.fetch("min_total")
      steps = report.fetch("steps")
      raise ArgumentError, "invalid steps" unless Array === steps && steps.size == 2
      s1, s2 = steps
      final_a = report.fetch("final_a")
      final_b = report.fetch("final_b")
      final_total = report.fetch("final_total")
      invariant_preserved = report.fetch("invariant_preserved")
      decisions = report.fetch("decisions")
      raise ArgumentError, "invalid decisions" unless Array === decisions && decisions.size == 2
      s1_after_a = s1.fetch("db_a_after")
      s1_after_b = s1.fetch("db_b_after")
      s1_total = s1.fetch("total_after")
      s1_guard = s1.fetch("guard_passed")
      s1_preserved = s1.fetch("invariant_preserved")
      s2_snap_a = s2.fetch("snapshot_a")
      s2_snap_b = s2.fetch("snapshot_b")
      s2_after_a = s2.fetch("db_a_after")
      s2_after_b = s2.fetch("db_b_after")
      s2_total = s2.fetch("total_after")
      s2_guard = s2.fetch("guard_passed")
      s2_preserved = s2.fetch("invariant_preserved")
      g1 = "decide (serInit.dbA + serInit.dbB - serAmount ≥ serMinTotal)"
      g2 = "decide (serStep1.dbA + serStep1.dbB - serAmount ≥ serMinTotal)"
      <<~LEAN
        def serInit : ClusterState :=
          { dbA := #{lean_int(ia)}, dbB := #{lean_int(ib)}, sagaLog := fun _ => none }

        def serAmount : Int := #{lean_int(amt)}
        def serMinTotal : Int := #{lean_int(min_total)}
        def serReq1 : Shard × Int := (Shard.a, serAmount)
        def serReq2 : Shard × Int := (Shard.b, serAmount)
        def serReqs : List (Shard × Int) := [serReq1, serReq2]
        def serStep1 : ClusterState := serializedStep serMinTotal serReq1 serInit
        def serStep2 : ClusterState := serializedStep serMinTotal serReq2 serStep1

        theorem concreteSerializedStep1 :
            serStep1.dbA = #{lean_int(s1_after_a)} ∧
            serStep1.dbB = #{lean_int(s1_after_b)} ∧
            serStep1.dbA + serStep1.dbB = #{lean_int(s1_total)} ∧
            #{g1} = #{lean_bool(s1_guard)} ∧
            #{lean_bool(s1_preserved)} = decide (serStep1.dbA + serStep1.dbB ≥ serMinTotal) := by
          decide +kernel

        theorem concreteSerializedStep2 :
            serStep1.dbA = #{lean_int(s2_snap_a)} ∧
            serStep1.dbB = #{lean_int(s2_snap_b)} ∧
            serStep2.dbA = #{lean_int(s2_after_a)} ∧
            serStep2.dbB = #{lean_int(s2_after_b)} ∧
            serStep2.dbA + serStep2.dbB = #{lean_int(s2_total)} ∧
            #{g2} = #{lean_bool(s2_guard)} ∧
            #{lean_bool(s2_preserved)} = decide (serStep2.dbA + serStep2.dbB ≥ serMinTotal) := by
          decide +kernel

        theorem concreteSerializedFinal :
            serStep2.dbA = #{lean_int(final_a)} ∧
            serStep2.dbB = #{lean_int(final_b)} ∧
            serStep2.dbA + serStep2.dbB = #{lean_int(final_total)} ∧
            #{lean_bool(invariant_preserved)} = true := by
          decide +kernel

        theorem concreteSerializedDecisions :
            [#{g1}, #{g2}] = [#{lean_bool(decisions[0])}, #{lean_bool(decisions[1])}] := by
          decide +kernel

        theorem concreteSerializedRun :
            (runSerialized serMinTotal serReqs serInit).dbA = serStep2.dbA ∧
            (runSerialized serMinTotal serReqs serInit).dbB = serStep2.dbB := by
          decide +kernel

        theorem concreteSerializedGeneral :
            (runSerialized serMinTotal serReqs serInit).dbA +
            (runSerialized serMinTotal serReqs serInit).dbB ≥ serMinTotal := by
          apply serialized_cross_db_preserves_invariant
          decide +kernel
      LEAN
    end
  end
end
