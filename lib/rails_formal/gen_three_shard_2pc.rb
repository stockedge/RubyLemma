# frozen_string_literal: true
require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require_relative "gen_audit"
module RailsFormal
  # W79: three independent SQLite WAL shards with a persistent 2PC coordinator.
  class GenThreeShard2pc
    SCENARIOS = %w[commit_after_coord_crash abort_before_coord_decision
                   vote_no_insufficient_funds blocking_uncertainty_probe].freeze
    UNKNOWNS = {
      "external_db_engine_correctness" => "unknown",
      "power_loss_durability" => "unknown",
      "non_blocking_2pc_under_coordinator_crash" => "unknown",
      "arbitrary_sql_equivalence" => "unknown"
    }.freeze
    SQLITE_MIN = -(2**63)
    SQLITE_MAX = (2**63) - 1
    SHARDS = %w[a b c].freeze
    attr_reader :scenario, :initial, :deltas, :tx_id
    def initialize(spec)
      raise ArgumentError, "model must be a JSON object" unless Hash === spec
      @scenario = fetch_first(spec, %w[protocol scenario kind]).last
      raise ArgumentError, "unsupported scenario" unless SCENARIOS.include?(@scenario)
      parse_initial(spec)
      parse_deltas(spec)
      totals = SHARDS.map { |n| @initial[n] + @deltas[n] }
      raise ArgumentError, "integer overflow" unless totals.all? { |v| v.between?(SQLITE_MIN, SQLITE_MAX) }
      raise ArgumentError, "delta sum must be zero" unless @deltas.values.sum.zero?
      found, tx = fetch_first(spec, %w[tx_id transaction_id])
      @tx_id = found ? validate_int(tx, "tx_id") : 1
      raise ArgumentError, "tx_id must be nonnegative" if @tx_id.negative?
    end
    def run(dir)
      FileUtils.mkdir_p(dir)
      require "sqlite3"
      cleanup(dir)
      body = case @scenario
             when "commit_after_coord_crash" then run_commit_crash(dir)
             when "abort_before_coord_decision" then run_abort_crash(dir)
             when "vote_no_insufficient_funds" then run_vote_no(dir)
             when "blocking_uncertainty_probe" then run_blocking_probe(dir)
             end
      report = base_report.merge(body).merge(UNKNOWNS).merge("unknowns" => UNKNOWNS.dup)
      cert = GenAudit.verify(dir, "three_shard_2pc.lean", lean(report))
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
      suffix = case report.fetch("scenario")
               when "commit_after_coord_crash" then lean_commit(report)
               when "abort_before_coord_decision" then lean_abort(report)
               when "vote_no_insufficient_funds" then lean_vote_no(report)
               when "blocking_uncertainty_probe" then lean_blocking(report)
               else raise ArgumentError, "unsupported scenario"
               end
      "#{base_lean}\nopen GenThreeShard2pc\n\n#{suffix}"
    end
    private
    def base_report
      {"scenario" => @scenario, "protocol" => @scenario, "tx_id" => @tx_id,
       "initial_a" => @initial["a"], "initial_b" => @initial["b"], "initial_c" => @initial["c"],
       "initial" => @initial.dup, "initial_total" => initial_total,
       "dA" => @deltas["a"], "dB" => @deltas["b"], "dC" => @deltas["c"],
       "deltas" => @deltas.dup, "delta" => @deltas.dup}
    end
    def base_unknown
      base_report.merge(UNKNOWNS).merge("unknowns" => UNKNOWNS.dup)
    end
    def initial_total
      @initial.values.sum
    end
    def shard_path(dir, name)
      File.join(dir, "shard_#{name}.sqlite3")
    end
    def coord_path(dir)
      File.join(dir, "coordinator.sqlite3")
    end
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
    def parse_initial(spec)
      @initial = {}
      init = fetch_first(spec, %w[initial]).last
      init = nil unless Hash === init
      SHARDS.each do |name|
        found, value = init ? fetch_first(init, [name, "initial_#{name}", name.upcase]) :
                              fetch_first(spec, ["initial_#{name}", name])
        @initial[name] = validate_int(found ? value : 10, "initial_#{name}")
      end
    end
    def parse_deltas(spec)
      @deltas = {}
      container = fetch_first(spec, %w[deltas delta]).last
      container = nil unless Hash === container
      defaults = @scenario == "vote_no_insufficient_funds" ?
        {"a" => 5, "b" => -15, "c" => 10} : {"a" => 5, "b" => -5, "c" => 0}
      SHARDS.each do |name|
        key = "d#{name.upcase}"
        found, value = container ? fetch_first(container, [name, key, "delta_#{name}"]) :
                                   fetch_first(spec, [key, "delta_#{name}"])
        @deltas[name] = validate_int(found ? value : defaults[name], key)
      end
    end
    def cleanup(dir)
      Dir.glob(File.join(dir, "*")).each do |path|
        next unless File.file?(path)
        base = File.basename(path)
        next unless base.start_with?("shard_a.sqlite3", "shard_b.sqlite3", "shard_c.sqlite3",
                                     "coordinator.sqlite3", "child_crash")
        File.delete(path)
      end
    end
    def setup_shard(path, balance)
      db = SQLite3::Database.new(path)
      db.busy_timeout = 5000
      raise "WAL unavailable" unless db.get_first_value("PRAGMA journal_mode=WAL").to_s.downcase == "wal"
      db.execute("CREATE TABLE accounts(id INTEGER PRIMARY KEY, balance INTEGER NOT NULL)")
      db.execute("INSERT INTO accounts(id, balance) VALUES(1, ?)", [balance])
      db.execute("CREATE TABLE prepared_tx(tx_id INTEGER PRIMARY KEY, delta INTEGER NOT NULL)")
      db.execute("CREATE TABLE applied_tx(tx_id INTEGER PRIMARY KEY, delta INTEGER NOT NULL)")
    ensure
      db&.close
    end
    def setup_coordinator(path)
      db = SQLite3::Database.new(path)
      db.busy_timeout = 5000
      raise "WAL unavailable" unless db.get_first_value("PRAGMA journal_mode=WAL").to_s.downcase == "wal"
      db.execute("CREATE TABLE decisions(tx_id INTEGER PRIMARY KEY, decision TEXT NOT NULL)")
    ensure
      db&.close
    end
    def setup_all(dir)
      SHARDS.each { |name| setup_shard(shard_path(dir, name), @initial[name]) }
      setup_coordinator(coord_path(dir))
    end
    def open_db(path)
      db = SQLite3::Database.new(path)
      db.busy_timeout = 5000
      yield db
    ensure
      db&.close
    end
    def read_balance(path)
      open_db(path) do |db|
        value = db.execute("SELECT balance FROM accounts WHERE id = 1").dig(0, 0)
        raise "missing balance row" unless Integer === value
        value
      end
    end
    def read_balances(dir)
      SHARDS.to_h { |name| [name, read_balance(shard_path(dir, name))] }
    end
    def read_prepared(path)
      open_db(path) { |db| db.execute("SELECT tx_id, delta FROM prepared_tx ORDER BY tx_id") }
    end
    def shard_snapshot(path)
      open_db(path) do |db|
        {"accounts" => db.execute("SELECT id, balance FROM accounts ORDER BY id"),
         "prepared_tx" => db.execute("SELECT tx_id, delta FROM prepared_tx ORDER BY tx_id"),
         "applied_tx" => db.execute("SELECT tx_id, delta FROM applied_tx ORDER BY tx_id")}
      end
    end
    def coordinator_decision(dir)
      path = coord_path(dir)
      return nil unless File.file?(path)
      open_db(path) { |db| db.execute("SELECT decision FROM decisions WHERE tx_id = ?", [@tx_id]).dig(0, 0) }
    end
    def spawn_crash_child(dir, filename, write_commit)
      specs = SHARDS.map { |name| [name, File.expand_path(shard_path(dir, name)), @deltas[name]] }
      commit_code = write_commit ? <<~RUBY : ""
        coord = SQLite3::Database.new(#{File.expand_path(coord_path(dir)).inspect})
        coord.busy_timeout = 5000
        coord.transaction(:immediate) do
          coord.execute("INSERT INTO decisions(tx_id, decision) VALUES(?, 'COMMIT')", [#{@tx_id}])
        end
      RUBY
      source = <<~RUBY
        require "sqlite3"
        shards = #{specs.inspect}
        shards.each do |_name, path, delta|
          db = SQLite3::Database.new(path)
          db.busy_timeout = 5000
          balance = db.get_first_value("SELECT balance FROM accounts WHERE id = 1")
          exit! 82 if balance.nil? || balance + delta < 0
          db.transaction(:immediate) do
            db.execute("INSERT INTO prepared_tx(tx_id, delta) VALUES(?, ?)", [#{@tx_id}, delta])
          end
        end
        #{commit_code}
        exit! 81
      RUBY
      path = File.join(dir, filename)
      File.binwrite(path, source)
      _out, _err, status = Open3.capture3(RbConfig.ruby, path)
      status.exitstatus
    rescue StandardError
      nil
    end
    def apply_commit_shard(path)
      applied = false
      open_db(path) do |db|
        db.transaction(:immediate) do
          row = db.execute("SELECT delta FROM prepared_tx WHERE tx_id = ?", [@tx_id]).first
          next unless row
          unless db.execute("SELECT 1 FROM applied_tx WHERE tx_id = ?", [@tx_id]).first
            db.execute("UPDATE accounts SET balance = balance + ? WHERE id = 1", [row[0]])
            db.execute("INSERT INTO applied_tx(tx_id, delta) VALUES(?, ?)", [@tx_id, row[0]])
            applied = true
          end
          db.execute("DELETE FROM prepared_tx WHERE tx_id = ?", [@tx_id])
        end
      end
      applied ? 1 : 0
    end
    def apply_abort_shard(path)
      removed = 0
      open_db(path) do |db|
        db.transaction(:immediate) do
          db.execute("DELETE FROM prepared_tx WHERE tx_id = ?", [@tx_id])
          removed = db.changes
        end
      end
      removed
    end
    def persist_abort(dir)
      open_db(coord_path(dir)) do |db|
        db.transaction(:immediate) do
          db.execute("INSERT OR IGNORE INTO decisions(tx_id, decision) VALUES(?, 'ABORT')", [@tx_id])
        end
      end
    end
    def recover_commit(dir)
      counts = SHARDS.map { |name| apply_commit_shard(shard_path(dir, name)) }
      {"applied" => counts.sum.positive? ? 1 : 0, "shard_applied" => counts}
    end
    def recover_abort(dir)
      counts = SHARDS.map { |name| apply_abort_shard(shard_path(dir, name)) }
      {"discarded" => counts.sum.positive? ? 1 : 0, "shard_discarded" => counts}
    end
    def balance_report(dir)
      balances = read_balances(dir)
      final_total = balances.values.sum
      {"final_a" => balances["a"], "final_b" => balances["b"], "final_c" => balances["c"],
       "final" => balances, "final_total" => final_total,
       "sum_preserved" => final_total == initial_total}
    end
    def run_commit_crash(dir)
      setup_all(dir)
      code = spawn_crash_child(dir, "child_crash_commit.rb", true)
      pre_decision = coordinator_decision(dir)
      prepared_before = SHARDS.map { |name| read_prepared(shard_path(dir, name)).any? }
      runs = 2.times.map do |index|
        outcome = recover_commit(dir)
        balances = read_balances(dir)
        {"run" => index + 1, "applied" => outcome["applied"],
         "shard_applied" => outcome["shard_applied"], "balances" => balances,
         "total" => balances.values.sum}
      end
      apply_counts = runs.map { |row| row["applied"] }
      shard_counts = runs.map { |row| row["shard_applied"] }
      expected = SHARDS.to_h { |name| [name, @initial[name] + @deltas[name]] }
      state = balance_report(dir)
      expected_match = SHARDS.all? { |name| state["final"][name] == expected[name] }
      nonnegative = state["final"].values.all? { |v| v >= 0 }
      outcome = code == 81 && pre_decision == "COMMIT" && prepared_before.all? &&
                apply_counts == [1, 0] && shard_counts == [[1, 1, 1], [0, 0, 0]] &&
                state["sum_preserved"] && expected_match && nonnegative
      state.merge("status" => outcome ? "committed" : "unknown", "checked" => outcome,
        "child_exit_code" => code, "coordinator_decision_at_crash" => pre_decision,
        "prepared_at_crash" => prepared_before, "apply_counts" => apply_counts,
        "shard_apply_counts" => shard_counts, "apply_runs" => runs,
        "idempotent_resend" => apply_counts == [1, 0], "expected_balances" => expected,
        "expected_balances_match" => expected_match, "nonnegative" => nonnegative)
    end
    def run_abort_crash(dir)
      setup_all(dir)
      code = spawn_crash_child(dir, "child_crash_abort.rb", false)
      pre_decision = coordinator_decision(dir)
      prepared_before = SHARDS.map { |name| read_prepared(shard_path(dir, name)).any? }
      persist_abort(dir) if pre_decision.nil?
      recovered = coordinator_decision(dir)
      outcome = recover_abort(dir)
      state = balance_report(dir)
      prepared_after = SHARDS.map { |name| read_prepared(shard_path(dir, name)).size }
      preserved = SHARDS.all? { |name| state["final"][name] == @initial[name] }
      ok = code == 81 && pre_decision.nil? && prepared_before.all? && recovered == "ABORT" &&
           outcome["shard_discarded"] == [1, 1, 1] && preserved && state["sum_preserved"] &&
           prepared_after.all?(&:zero?)
      state.merge("status" => ok ? "aborted" : "unknown", "checked" => ok,
        "child_exit_code" => code, "decision_before_recovery" => pre_decision,
        "prepared_at_crash" => prepared_before, "recovered_decision" => recovered,
        "aborted_shards" => outcome["shard_discarded"], "prepared_after_abort" => prepared_after,
        "balances_preserved" => preserved)
    end
    def run_vote_no(dir)
      setup_all(dir)
      votes = SHARDS.to_h { |name| [name, @initial[name] + @deltas[name] >= 0] }
      unless votes.values.any? { |v| !v }
        return balance_report(dir).merge("status" => "unknown", "checked" => false,
          "votes" => votes, "vote_results" => [true, true, true], "vote_no_shards" => [],
          "insufficient_funds" => false, "reason" => "no insufficient funds vote")
      end
      SHARDS.each do |name|
        next unless votes[name]
        open_db(shard_path(dir, name)) do |db|
          db.transaction(:immediate) do
            db.execute("INSERT INTO prepared_tx(tx_id, delta) VALUES(?, ?)", [@tx_id, @deltas[name]])
          end
        end
      end
      persist_abort(dir)
      abort_result = recover_abort(dir)
      state = balance_report(dir)
      prepared_after = SHARDS.map { |name| read_prepared(shard_path(dir, name)).size }
      decision = coordinator_decision(dir)
      preserved = SHARDS.all? { |name| state["final"][name] == @initial[name] }
      outcome = decision == "ABORT" && preserved && state["sum_preserved"] && prepared_after.all?(&:zero?)
      state.merge("status" => outcome ? "aborted" : "unknown", "checked" => outcome,
        "votes" => votes, "vote_results" => SHARDS.map { |name| votes[name] },
        "vote_no_shards" => SHARDS.reject { |name| votes[name] }, "insufficient_funds" => true,
        "coordinator_decision" => decision, "aborted_shards" => abort_result["shard_discarded"],
        "prepared_after_abort" => prepared_after, "balances_preserved" => preserved)
    end
    def file_digests(path)
      [path, "#{path}-wal"].select { |f| File.file?(f) }.to_h do |file|
        [File.basename(file), Digest::SHA256.hexdigest(File.binread(file))]
      end
    end
    def run_blocking_probe(dir)
      abort_dir = File.join(dir, "abort_history")
      FileUtils.mkdir_p(abort_dir)
      cleanup(abort_dir)
      setup_all(dir)
      setup_all(abort_dir)
      commit_code = spawn_crash_child(dir, "child_crash_commit.rb", true)
      abort_code = spawn_crash_child(abort_dir, "child_crash_abort.rb", false)
      a_commit = shard_path(dir, "a")
      a_abort = shard_path(abort_dir, "a")
      commit_rows = shard_snapshot(a_commit)
      abort_rows = shard_snapshot(a_abort)
      commit_digest = file_digests(a_commit)
      abort_digest = file_digests(a_abort)
      rows_identical = commit_rows == abort_rows
      bitwise_identical = commit_digest == abort_digest
      prepared_present = commit_rows["prepared_tx"] == [[@tx_id, @deltas["a"]]] &&
                         abort_rows["prepared_tx"] == [[@tx_id, @deltas["a"]]]
      same_balance = commit_rows["accounts"] == [[1, @initial["a"]]] &&
                     abort_rows["accounts"] == [[1, @initial["a"]]]
      commit_crash = coordinator_decision(dir)
      abort_crash = coordinator_decision(abort_dir)
      commit_recovery = recover_commit(dir)
      abort_recovery = if abort_crash.nil?
        persist_abort(abort_dir)
        recover_abort(abort_dir)
      else
        {"discarded" => 0, "shard_discarded" => [0, 0, 0]}
      end
      commit_decision = coordinator_decision(dir)
      abort_decision = coordinator_decision(abort_dir)
      observed = commit_code == 81 && abort_code == 81 && rows_identical && prepared_present &&
                 same_balance && commit_crash == "COMMIT" && abort_crash.nil? &&
                 commit_decision == "COMMIT" && abort_decision == "ABORT"
      {"status" => observed ? "blocked_uncertain" : "unknown", "checked" => observed,
       "child_exit_codes" => [commit_code, abort_code], "local_a_same" => rows_identical,
       "local_a_rows_identical" => rows_identical, "local_a_bitwise_identical" => bitwise_identical,
       "local_a_commit" => commit_rows, "local_a_abort" => abort_rows,
       "local_a_commit_digests" => commit_digest, "local_a_abort_digests" => abort_digest,
       "local_a_balance" => commit_rows.dig("accounts", 0, 1),
       "local_a_prepared_delta" => commit_rows.dig("prepared_tx", 0, 1),
       "prepared_at_crash" => prepared_present,
       "coordinator_decision_commit_crash" => commit_crash,
       "coordinator_decision_abort_crash" => abort_crash,
       "global_decisions" => [commit_decision, abort_decision],
       "commit_decision" => commit_decision, "abort_decision" => abort_decision,
       "commit_recovery" => commit_recovery, "abort_recovery" => abort_recovery,
       "a_after_commit_recovery" => shard_snapshot(a_commit),
       "a_after_abort_recovery" => shard_snapshot(a_abort),
       "lean_theorem" => "two_pc_prepared_uncertain_blocking"}
    end
    def base_lean
      @base_lean ||= File.read(File.expand_path("../../Rails/GenThreeShard2pc.lean", __dir__),
                               encoding: "UTF-8")
    end
    def lean_int(value)
      raise ArgumentError, "expected integer" unless Integer === value
      "(#{value} : Int)"
    end
    def lean_string(value)
      raise ArgumentError, "expected string" unless String === value
      value.inspect
    end
    def lean_initial_defs(report)
      ia, ib, ic = %w[initial_a initial_b initial_c].map { |k| lean_int(report.fetch(k)) }
      da, db, dc = %w[dA dB dC].map { |k| lean_int(report.fetch(k)) }
      <<~LEAN
        def concreteInit : Cluster3 := initialCluster #{ia} #{ib} #{ic}
        def concreteDA : Int := #{da}
        def concreteDB : Int := #{db}
        def concreteDC : Int := #{dc}
        def concretePrepared : Cluster3 := prepareAll concreteInit concreteDA concreteDB concreteDC
      LEAN
    end
    def lean_commit(report)
      fa, fb, fc = %w[final_a final_b final_c].map { |k| lean_int(report.fetch(k)) }
      ft, it = lean_int(report.fetch("final_total")), lean_int(report.fetch("initial_total"))
      counts = report.fetch("apply_counts")
      raise ArgumentError, "invalid apply_counts" unless Array === counts && counts.size == 2
      lean_initial_defs(report) + <<~LEAN
        def concreteDecided : Cluster3 := decideCommit concretePrepared
        def concreteApplied : Cluster3 := applyAll concreteDecided
        theorem concreteCommitState :
            concretePrepared.a.phase = .prepared ∧ concretePrepared.b.phase = .prepared ∧
            concretePrepared.c.phase = .prepared ∧ concreteDecided.coord = .commit ∧
            concreteApplied.a.balance = #{fa} ∧ concreteApplied.b.balance = #{fb} ∧
            concreteApplied.c.balance = #{fc} ∧ totalBalance concreteApplied = #{ft} ∧
            totalBalance concreteApplied = #{it} ∧
            totalBalance concreteApplied = totalBalance concreteInit ∧
            concreteApplied.a.phase = .committed ∧ concreteApplied.b.phase = .committed ∧
            concreteApplied.c.phase = .committed := by decide +kernel
        theorem concreteCommitIdempotent :
            applyAll concreteApplied = concreteApplied ∧
            applyShard concreteApplied.a .commit = concreteApplied.a := by decide +kernel
        theorem concreteCommitApplyCounts :
            [#{lean_int(counts[0])}, #{lean_int(counts[1])}] = [#{lean_int(1)}, #{lean_int(0)}] := by
          decide +kernel
        theorem concreteCommitGeneral :
            totalBalance concreteApplied = totalBalance concreteInit := by
          have hsum : concreteDA + concreteDB + concreteDC = 0 := by decide +kernel
          have hprep : concreteInit.a.balance + concreteDA ≥ 0 ∧
              concreteInit.b.balance + concreteDB ≥ 0 ∧
              concreteInit.c.balance + concreteDC ≥ 0 := by decide +kernel
          exact (two_pc_commit_preserves_three_shard_total
            concreteInit concreteDA concreteDB concreteDC hsum hprep).1
      LEAN
    end
    def lean_abort(report)
      fa, fb, fc = %w[final_a final_b final_c].map { |k| lean_int(report.fetch(k)) }
      ft, it = lean_int(report.fetch("final_total")), lean_int(report.fetch("initial_total"))
      decision = lean_string(report.fetch("recovered_decision"))
      lean_initial_defs(report) + <<~LEAN
        def concreteAborted : Cluster3 := applyAll (decideAbort concretePrepared)
        theorem concreteAbortState :
            concretePrepared.a.phase = .prepared ∧ concretePrepared.b.phase = .prepared ∧
            concretePrepared.c.phase = .prepared ∧ concreteAborted.coord = .abort ∧
            concreteAborted.a.balance = #{fa} ∧ concreteAborted.b.balance = #{fb} ∧
            concreteAborted.c.balance = #{fc} ∧
            concreteAborted.a.balance = concreteInit.a.balance ∧
            concreteAborted.b.balance = concreteInit.b.balance ∧
            concreteAborted.c.balance = concreteInit.c.balance ∧
            totalBalance concreteAborted = #{ft} ∧ totalBalance concreteAborted = #{it} ∧
            concreteAborted.a.phase = .aborted ∧ concreteAborted.b.phase = .aborted ∧
            concreteAborted.c.phase = .aborted := by decide +kernel
        theorem concreteAbortDecision : #{decision} = "ABORT" := by decide +kernel
        theorem concreteAbortGeneral :
            concreteAborted.a.balance = concreteInit.a.balance ∧
            concreteAborted.b.balance = concreteInit.b.balance ∧
            concreteAborted.c.balance = concreteInit.c.balance := by
          have hcoord : concreteInit.coord = .undecided := by decide +kernel
          have hprep : concreteInit.a.balance + concreteDA ≥ 0 ∧
              concreteInit.b.balance + concreteDB ≥ 0 ∧
              concreteInit.c.balance + concreteDC ≥ 0 := by decide +kernel
          exact two_pc_abort_preserves_initial_state
            concreteInit concreteDA concreteDB concreteDC hcoord hprep
      LEAN
    end
    def lean_vote_no(report)
      fa, fb, fc = %w[final_a final_b final_c].map { |k| lean_int(report.fetch(k)) }
      ft, it = lean_int(report.fetch("final_total")), lean_int(report.fetch("initial_total"))
      decision = lean_string(report.fetch("coordinator_decision"))
      lean_initial_defs(report) + <<~LEAN
        theorem concreteVoteNoState :
            (concreteInit.a.balance + concreteDA < 0 ∨
             concreteInit.b.balance + concreteDB < 0 ∨
             concreteInit.c.balance + concreteDC < 0) ∧
            concretePrepared.coord = .abort ∧
            concretePrepared.a.balance = #{fa} ∧ concretePrepared.b.balance = #{fb} ∧
            concretePrepared.c.balance = #{fc} ∧
            concretePrepared.a.balance = concreteInit.a.balance ∧
            concretePrepared.b.balance = concreteInit.b.balance ∧
            concretePrepared.c.balance = concreteInit.c.balance ∧
            totalBalance concretePrepared = #{ft} ∧ totalBalance concretePrepared = #{it} := by
          decide +kernel
        theorem concreteVoteNoDecision : #{decision} = "ABORT" := by decide +kernel
        theorem concreteVoteNoGeneral :
            concretePrepared.coord = .abort ∧
            concretePrepared.a.balance = concreteInit.a.balance ∧
            concretePrepared.b.balance = concreteInit.b.balance ∧
            concretePrepared.c.balance = concreteInit.c.balance := by
          have hneg : concreteInit.a.balance + concreteDA < 0 ∨
              concreteInit.b.balance + concreteDB < 0 ∨
              concreteInit.c.balance + concreteDC < 0 := by decide +kernel
          exact two_pc_insufficient_vote_aborts
            concreteInit concreteDA concreteDB concreteDC hneg
      LEAN
    end
    def lean_blocking(report)
      rows = report.fetch("local_a_commit")
      balance = lean_int(report.fetch("local_a_balance"))
      delta = lean_int(report.fetch("local_a_prepared_delta"))
      cd = lean_string(report.fetch("commit_decision"))
      ad = lean_string(report.fetch("abort_decision"))
      raise ArgumentError, "invalid local_a_commit" unless Hash === rows
      raise ArgumentError, "local_a rows not prepared" unless rows["prepared_tx"] == [[@tx_id, report.fetch("local_a_prepared_delta")]]
      lean_initial_defs(report) + <<~LEAN
        def concreteH1 : Cluster3 :=
          { concretePrepared with coord := .commit, b := applyShard concretePrepared.b .commit }
        def concreteH2 : Cluster3 :=
          { concretePrepared with coord := .abort, b := applyShard concretePrepared.b .abort }
        theorem concreteBlockingObservation :
            concreteH1.a = concreteH2.a ∧ concreteH1.a.phase = .prepared ∧
            concreteH1.a.balance = #{balance} ∧ concreteH1.a.delta = #{delta} ∧
            concreteH1.a = { balance := #{balance}, phase := .prepared, delta := #{delta} } ∧
            concreteH1.coord = .commit ∧ concreteH2.coord = .abort ∧
            concreteH1.b.phase = .committed ∧ concreteH2.b.phase = .aborted := by
          decide +kernel
        theorem concreteBlockingDecisions :
            #{cd} = "COMMIT" ∧ #{ad} = "ABORT" := by decide +kernel
        theorem concreteBlockingUncertainty (localRule : ShardState → CoordDecision) :
            ∃ h1 h2 : Cluster3,
              Reachable h1 ∧ Reachable h2 ∧
              h1.a = h2.a ∧ h1.a.phase = .prepared ∧
              h1.coord = .commit ∧ h1.b.phase = .committed ∧
              h2.coord = .abort ∧ h2.b.phase = .aborted ∧
              (localRule h1.a ≠ h1.coord ∨ localRule h2.a ≠ h2.coord) :=
          two_pc_prepared_uncertain_blocking localRule
      LEAN
    end
  end
end
