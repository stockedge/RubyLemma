# frozen_string_literal: true

require "json"
require "fileutils"
require "tmpdir"
require "open3"
require "rbconfig"
require_relative "gen_audit"

module RailsFormal
  # W89: general N-resource wait-for graph deadlock theorems and transactional
  # outbox + persistent dedup inbox effectively-once verification, with real
  # CRuby threads and SQLite3 WAL runtime probes.
  class GenOutboxWfg
    DEFAULT_LIMIT = 5000
    KINDS = %w[
      wfg_ordered
      wfg_cyclic
      no_outbox_crash
      outbox_inbox_effectively_once
    ].freeze
    CRASH_EXIT_CODE = 83
    WFG_CYCLIC_TIMEOUT = 0.25
    ORDERED_TIMEOUT = 2.0
    BOUNDARIES = {
      "unbounded_threads" => "unknown",
      "os_scheduler_fairness" => "unknown",
      "external_broker_exactly_once" => "unknown",
      "unbounded_retry_without_fairness" => "unknown"
    }.freeze

    CRASH_CHILD = <<~'RUBY'
      require "sqlite3"
      require "json"
      path, id = JSON.parse(STDIN.read)
      db = SQLite3::Database.new(path)
      db.busy_timeout = 5000
      db.execute("PRAGMA journal_mode=WAL")
      db.execute("BEGIN IMMEDIATE")
      db.execute("INSERT INTO orders(id, status) VALUES(?, ?)", [id, "committed"])
      db.execute("COMMIT")
      exit! 83
    RUBY

    attr_reader :kind, :limit

    def self.replay_runtime(model)
      new(model).replay_runtime
    end

    def initialize(model, limit: nil)
      raise ArgumentError, "model must be a JSON object" unless model.is_a?(Hash)
      @model = model
      @kind = model.fetch("kind") { raise ArgumentError, "missing kind" }
      raise ArgumentError, "invalid kind" unless KINDS.include?(@kind)
      @limit = limit.nil? ? (model.key?("limit") ? model["limit"] : DEFAULT_LIMIT) : limit
      unless @limit.is_a?(Integer) && @limit.positive?
        raise ArgumentError, "limit must be a positive integer"
      end
      send("validate_#{@kind}")
    end

    def run(dir)
      FileUtils.mkdir_p(dir)
      result = explore
      if result["status"] == "unknown"
        write_unknown_certificate(dir, result["reason"])
        runtime = { "status" => "skipped", "reason" => result["reason"] }
        proof = { "file" => "outbox_wfg.lean", "status" => "unknown", "reason" => result["reason"] }
      else
        runtime = replay_runtime
        proof = GenAudit.verify(dir, "outbox_wfg.lean", certificate_lean(result))
        if proof["status"] != "proved"
          result["status"] = "unknown"
          result["reason"] = "certificate_#{proof['status']}"
        end
      end
      report = result.reject { |key, _| key.start_with?("__") }
      report["kind"] = @kind
      report["limit"] = @limit
      report["certificate"] = proof
      report["runtime"] = runtime
      report["replay"] = runtime
      report.merge!(BOUNDARIES)
      report
    end

    def replay_runtime
      case @kind
      when "wfg_ordered" then replay_wfg_ordered
      when "wfg_cyclic" then replay_wfg_cyclic
      when "no_outbox_crash" then replay_no_outbox_crash
      when "outbox_inbox_effectively_once" then replay_outbox_inbox
      else raise ArgumentError, "invalid kind"
      end
    end

    private

    # ---------- Model validation ----------

    def validate_wfg_ordered
      allowed = %w[kind resources edges limit threads]
      raise ArgumentError, "unsupported wfg_ordered field" unless (@model.keys - allowed).empty?
      resources = @model.key?("resources") ? @model["resources"] : [0, 1, 2]
      if resources.is_a?(Integer)
        raise ArgumentError, "resources must be a positive integer or non-empty array" unless resources.positive?
        resources = (0...resources).to_a
      end
      unless resources.is_a?(Array) && !resources.empty? &&
             resources.all? { |r| r.is_a?(Integer) && r >= 0 } &&
             resources.uniq.length == resources.length
        raise ArgumentError, "resources must be a non-empty array of distinct non-negative integers"
      end
      @resources = resources.dup
      @rank_by_resource = @resources.each_with_index.to_h
      if @model.key?("edges")
        edges = @model["edges"]
        raise ArgumentError, "edges must be an array" unless edges.is_a?(Array)
        @edges = edges.map do |edge|
          unless edge.is_a?(Array) && edge.length == 2 &&
                 edge.all? { |v| v.is_a?(Integer) && v >= 0 }
            raise ArgumentError, "edge must be [from, to] non-negative integers"
          end
          from, to = edge
          unless @rank_by_resource.key?(from) && @rank_by_resource.key?(to)
            raise ArgumentError, "edge endpoint must be a declared resource"
          end
          unless @rank_by_resource[from] < @rank_by_resource[to]
            raise ArgumentError, "wfg_ordered edges must increase resource rank"
          end
          [from, to]
        end
      else
        @edges = @resources.each_cons(2).to_a
      end
      @thread_count = @model.fetch("threads", 3)
      unless @thread_count.is_a?(Integer) && @thread_count.between?(1, 64)
        raise ArgumentError, "threads must be an integer between 1 and 64"
      end
    end

    def validate_wfg_cyclic
      allowed = %w[kind resources limit]
      raise ArgumentError, "unsupported wfg_cyclic field" unless (@model.keys - allowed).empty?
      resources = @model.fetch("resources", 3)
      if resources.is_a?(Integer)
        raise ArgumentError, "resources must be a positive integer" unless resources.positive?
        @resources = (0...resources).to_a
      elsif resources.is_a?(Array) && !resources.empty? &&
            resources.all? { |r| r.is_a?(Integer) && r >= 0 } &&
            resources.uniq.length == resources.length &&
            resources.sort == (0...resources.length).to_a
        @resources = (0...resources.length).to_a
      else
        raise ArgumentError, "resources must be a positive integer or permutation of 0..k-1"
      end
    end

    def validate_no_outbox_crash
      allowed = %w[kind message_id id limit]
      raise ArgumentError, "unsupported no_outbox_crash field" unless (@model.keys - allowed).empty?
      if @model.key?("message_id") && @model.key?("id") && @model["message_id"] != @model["id"]
        raise ArgumentError, "conflicting message_id and id"
      end
      value = @model.fetch("message_id", @model.fetch("id", 1))
      unless value.is_a?(Integer) && value >= 0
        raise ArgumentError, "message_id must be a non-negative integer"
      end
      @message_id = value
    end

    def validate_outbox_inbox_effectively_once
      allowed = %w[kind orders messages deliveries duplicates limit]
      unless (@model.keys - allowed).empty?
        raise ArgumentError, "unsupported outbox_inbox_effectively_once field"
      end
      orders = @model.key?("orders") ? @model["orders"] :
        (@model.key?("messages") ? @model["messages"] : [1, 2, 3])
      unless orders.is_a?(Array) && !orders.empty? &&
             orders.all? { |id| id.is_a?(Integer) && id >= 0 } &&
             orders.uniq.length == orders.length
        raise ArgumentError, "orders must be a non-empty array of distinct non-negative integers"
      end
      @orders = orders.dup
      if @model.key?("deliveries")
        deliveries = @model["deliveries"]
        unless deliveries.is_a?(Array) && !deliveries.empty? &&
               deliveries.all? { |id| id.is_a?(Integer) && @orders.include?(id) } &&
               @orders.all? { |id| deliveries.include?(id) }
          raise ArgumentError, "deliveries must contain every order id and no unknown ids"
        end
        @deliveries = deliveries.dup
      else
        duplicates = @model.fetch("duplicates", 2)
        unless duplicates.is_a?(Integer) && duplicates >= 0 && duplicates <= 1000
          raise ArgumentError, "duplicates must be a non-negative integer up to 1000"
        end
        @deliveries = @orders.flat_map { |id| [id] * (duplicates + 1) }
      end
    end

    # ---------- Bounded finite exploration ----------

    def explore
      case @kind
      when "wfg_ordered" then explore_wfg_ordered
      when "wfg_cyclic" then explore_wfg_cyclic
      when "no_outbox_crash" then explore_no_outbox_crash
      when "outbox_inbox_effectively_once" then explore_outbox_inbox
      else raise ArgumentError, "invalid kind"
      end
    end

    def state_limit_result(count)
      {
        "status" => "unknown",
        "reason" => "state_limit",
        "states_explored" => count,
        "limit" => @limit
      }
    end

    def explore_wfg_ordered
      count = 1
      return state_limit_result(count) if count > @limit
      trace = []
      @edges.each do |from, to|
        count += 1
        return state_limit_result(count) if count > @limit
        trace << {
          "step" => "wait_edge",
          "from" => from,
          "to" => to,
          "rank_from" => @rank_by_resource.fetch(from),
          "rank_to" => @rank_by_resource.fetch(to)
        }
      end
      unblocked = @resources.reverse.find { |r| @edges.none? { |from, _| from == r } }
      {
        "status" => "checked",
        "reason" => "strict_order_acyclic",
        "states_explored" => count,
        "trace" => trace,
        "unblocked" => unblocked,
        "final_state" => {
          "resources" => @resources.dup,
          "edges" => @edges.map(&:dup),
          "unblocked" => unblocked,
          "acyclic" => true
        },
        "__resources" => @resources.dup,
        "__edges" => @edges.map(&:dup),
        "__unblocked" => unblocked
      }
    end

    def explore_wfg_cyclic
      k = @resources.length
      count = 1
      return state_limit_result(count) if count > @limit
      trace = []
      (0...k).each do |i|
        count += 1
        return state_limit_result(count) if count > @limit
        requested = (i + 1) % k
        trace << {
          "step" => "hold_and_wait",
          "thread" => i,
          "holds" => i,
          "requests" => requested,
          "enabled" => false
        }
      end
      {
        "status" => "refuted",
        "reason" => "wfg_cycle_deadlock",
        "states_explored" => count,
        "trace" => trace,
        "deadlocked" => true,
        "final_state" => {
          "resources" => @resources.dup,
          "cycle" => @resources + [0],
          "enabled_threads" => [],
          "deadlocked" => true
        },
        "__resources" => @resources.dup
      }
    end

    def explore_no_outbox_crash
      count = 1
      return state_limit_result(count) if count > @limit
      trace = [{ "step" => "commit", "message_id" => @message_id, "outbox" => [] }]
      count += 1
      return state_limit_result(count) if count > @limit
      trace << { "step" => "crash", "exit_code" => CRASH_EXIT_CODE }
      count += 1
      return state_limit_result(count) if count > @limit
      trace << { "step" => "broker_publish", "delivered" => false }
      {
        "status" => "refuted",
        "reason" => "no_outbox_crash_loses_message",
        "states_explored" => count,
        "trace" => trace,
        "lost" => true,
        "final_state" => {
          "committed" => [@message_id],
          "outbox" => [],
          "published" => [],
          "crashed" => true,
          "lost" => true
        },
        "__message_id" => @message_id
      }
    end

    def explore_outbox_inbox
      count = 1
      return state_limit_result(count) if count > @limit
      inbox = []
      effects = 0
      trace = []
      @deliveries.each_with_index do |id, index|
        count += 1
        return state_limit_result(count) if count > @limit
        duplicate = inbox.include?(id)
        unless duplicate
          inbox << id
          effects += 1
        end
        trace << {
          "delivery" => index,
          "message_id" => id,
          "duplicate" => duplicate,
          "applied" => !duplicate,
          "effects" => effects,
          "inbox_count" => inbox.length
        }
      end
      matched = effects == @orders.length &&
        inbox.sort == @orders.sort &&
        @orders.all? { |id| inbox.include?(id) }
      {
        "status" => matched ? "checked" : "unknown",
        "reason" => matched ? "effectively_once" : "effect_mismatch",
        "states_explored" => count,
        "trace" => trace,
        "matched" => matched,
        "final_state" => {
          "orders" => @orders.dup,
          "inbox" => inbox.dup,
          "applied" => inbox.dup,
          "effects" => effects,
          "deliveries" => @deliveries.length,
          "duplicates" => @deliveries.length - inbox.length,
          "matched" => matched
        },
        "__orders" => @orders.dup,
        "__deliveries" => @deliveries.dup
      }
    end

    # ---------- Real CRuby runtime probes ----------

    def monotonic
      Process.clock_gettime(Process::CLOCK_MONOTONIC)
    end

    def wait_threads(threads, timeout)
      deadline = monotonic + timeout
      threads.each do |thread|
        remaining = deadline - monotonic
        if remaining <= 0
          return false if thread.alive?
        else
          return false if thread.join(remaining).nil?
        end
      end
      true
    end

    def replay_wfg_ordered
      mutexes = @resources.map { Mutex.new }
      order = @resources.each_index.to_a
      outcomes = Array.new(@thread_count)
      acquired = Array.new(@thread_count) { [] }
      ready = Queue.new
      gate = Queue.new
      threads = @thread_count.times.map do |worker|
        Thread.new do
          ready << worker
          gate.pop
          held = []
          begin
            order.each do |index|
              mutex = mutexes.fetch(index)
              mutex.lock
              held << index
              acquired[worker] << index
              Thread.pass
              sleep(0.0005)
            end
            outcomes[worker] = :completed
          rescue StandardError
            outcomes[worker] = :error
          ensure
            held.reverse_each do |index|
              mutex = mutexes.fetch(index)
              mutex.unlock if mutex.owned?
            end
          end
        end
      end
      @thread_count.times { ready.pop }
      @thread_count.times { gate << :go }
      finished = wait_threads(threads, ORDERED_TIMEOUT)
      unless finished
        threads.each(&:kill)
        threads.each { |thread| thread.join(0.1) }
      end
      deadlocked = !finished
      completed = finished && outcomes.all? { |o| o == :completed }
      status = deadlocked ? "reproduced" : (completed ? "completed" : "unknown")
      reason = deadlocked ? "ordered_deadlock" : (completed ? "ordered_no_deadlock" : "thread_error")
      {
        "status" => status,
        "reason" => reason,
        "outcome" => deadlocked ? "deadlock_timeout" : (completed ? "completed" : "unknown"),
        "deadlocked" => deadlocked,
        "runtime_version" => RUBY_VERSION,
        "threads" => @thread_count,
        "thread_results" => outcomes.map { |o| o.nil? ? "unfinished" : o.to_s },
        "acquired" => acquired,
        "resources" => @resources.dup
      }
    rescue StandardError => e
      { "status" => "unknown", "reason" => e.message }
    end

    def replay_wfg_cyclic
      k = @resources.length
      mutexes = Array.new(k) { Mutex.new }
      outcomes = Array.new(k)
      ready = Queue.new
      gate = Queue.new
      threads = k.times.map do |worker|
        Thread.new do
          held = nil
          begin
            mutexes[worker].lock
            held = worker
            ready << worker
            gate.pop
            requested = (worker + 1) % k
            mutexes[requested].lock
            outcomes[worker] = :acquired_second
            mutexes[requested].unlock
          rescue ThreadError
            outcomes[worker] = :deadlock_error
          rescue StandardError
            outcomes[worker] = :error
          ensure
            if held && mutexes[held].owned?
              mutexes[held].unlock
            end
          end
        end
      end
      k.times { ready.pop }
      k.times { gate << :go }
      finished = wait_threads(threads, WFG_CYCLIC_TIMEOUT)
      alive = threads.count(&:alive?)
      unless finished
        threads.each(&:kill)
        threads.each { |thread| thread.join(0.1) }
      end
      deadlocked = !finished || outcomes.include?(:deadlock_error)
      status = deadlocked ? "reproduced" : "completed"
      {
        "status" => status,
        "reason" => deadlocked ? "wfg_cycle_deadlock" : "unexpected_progress",
        "outcome" => deadlocked ? "deadlock_timeout" : "completed",
        "deadlocked" => deadlocked,
        "runtime_version" => RUBY_VERSION,
        "threads" => k,
        "timeout" => WFG_CYCLIC_TIMEOUT,
        "alive_threads" => alive,
        "cycle" => @resources + [0],
        "thread_results" => outcomes.map { |o| o.nil? ? "blocked" : o.to_s }
      }
    rescue StandardError => e
      { "status" => "unknown", "reason" => e.message }
    end

    def replay_no_outbox_crash
      require "sqlite3"
      require "open3"
      Dir.mktmpdir do |dir|
        db_path = File.join(dir, "orders.db")
        broker_path = File.join(dir, "broker.db")
        mode = nil
        db = SQLite3::Database.new(db_path)
        begin
          db.busy_timeout = 5000
          mode = db.get_first_value("PRAGMA journal_mode=WAL").to_s.downcase
          db.execute("CREATE TABLE orders(id INTEGER PRIMARY KEY, status TEXT NOT NULL)")
        ensure
          db.close
        end
        broker = SQLite3::Database.new(broker_path)
        begin
          broker.busy_timeout = 5000
          broker.execute("PRAGMA journal_mode=WAL")
          broker.execute("CREATE TABLE published(id INTEGER PRIMARY KEY)")
        ensure
          broker.close
        end
        stdout, stderr, status = Open3.capture3(
          RbConfig.ruby, "-rsqlite3", "-rjson", "-e", CRASH_CHILD,
          stdin_data: JSON.generate([db_path, @message_id])
        )
        exit_code = status.exitstatus
        committed = 0
        published = 0
        SQLite3::Database.open(db_path, readonly: true) do |check|
          committed = check.get_first_value(
            "SELECT COUNT(*) FROM orders WHERE id = ?", [@message_id]
          ).to_i
        end
        SQLite3::Database.open(broker_path, readonly: true) do |check|
          published = check.get_first_value(
            "SELECT COUNT(*) FROM published WHERE id = ?", [@message_id]
          ).to_i
        end
        matched = exit_code == CRASH_EXIT_CODE && committed == 1 && published.zero?
        {
          "status" => matched ? "reproduced" : "unknown",
          "reason" => matched ? "committed_unpublished" : "state_mismatch",
          "outcome" => matched ? "message_lost" : "unknown",
          "runtime_version" => RUBY_VERSION,
          "sqlite_version" => SQLite3::SQLITE_VERSION,
          "journal_mode" => mode,
          "wal" => mode == "wal",
          "exit_code" => exit_code,
          "exitstatus" => exit_code,
          "child_exit_code" => exit_code,
          "stdout" => stdout,
          "stderr" => stderr,
          "message_id" => @message_id,
          "committed" => committed == 1,
          "published" => published == 1,
          "committed_count" => committed,
          "published_count" => published,
          "lost" => matched,
          "matched" => matched
        }
      end
    rescue LoadError => e
      { "status" => "blocked", "reason" => "sqlite3", "message" => e.message }
    rescue StandardError => e
      { "status" => "unknown", "reason" => e.message }
    end

    def replay_outbox_inbox
      require "sqlite3"
      Dir.mktmpdir do |dir|
        sender_path = File.join(dir, "sender.db")
        receiver_path = File.join(dir, "receiver.db")
        sender_mode = nil
        receiver_mode = nil
        effects = 0
        duplicate_deliveries = 0
        trace = []
        sender = SQLite3::Database.new(sender_path)
        receiver = SQLite3::Database.new(receiver_path)
        begin
          sender.busy_timeout = 5000
          receiver.busy_timeout = 5000
          sender_mode = sender.get_first_value("PRAGMA journal_mode=WAL").to_s.downcase
          receiver_mode = receiver.get_first_value("PRAGMA journal_mode=WAL").to_s.downcase
          sender.execute("CREATE TABLE orders(id INTEGER PRIMARY KEY, amount INTEGER NOT NULL)")
          sender.execute(
            "CREATE TABLE outbox(id INTEGER PRIMARY KEY, payload TEXT NOT NULL, " \
            "published INTEGER NOT NULL DEFAULT 0)"
          )
          receiver.execute(
            "CREATE TABLE inbox(message_id INTEGER PRIMARY KEY, payload TEXT NOT NULL)"
          )
          receiver.execute(
            "CREATE TABLE applied(message_id INTEGER PRIMARY KEY, amount INTEGER NOT NULL)"
          )
          @orders.each do |id|
            amount = (id * 10) + 1
            payload = JSON.generate({ "id" => id, "amount" => amount })
            sender.execute("BEGIN IMMEDIATE")
            begin
              sender.execute("INSERT INTO orders(id, amount) VALUES(?, ?)", [id, amount])
              sender.execute(
                "INSERT INTO outbox(id, payload, published) VALUES(?, ?, 0)", [id, payload]
              )
              sender.execute("COMMIT")
            rescue StandardError
              sender.execute("ROLLBACK") rescue nil
              raise
            end
          end
          outbox = {}
          sender.execute("SELECT id, payload FROM outbox").each do |id, payload|
            outbox[id] = payload
          end
          @deliveries.each_with_index do |id, index|
            payload = outbox.fetch(id)
            duplicate = false
            receiver.execute("BEGIN IMMEDIATE")
            begin
              begin
                receiver.execute(
                  "INSERT INTO inbox(message_id, payload) VALUES(?, ?)", [id, payload]
                )
                message = JSON.parse(payload)
                receiver.execute(
                  "INSERT INTO applied(message_id, amount) VALUES(?, ?)",
                  [id, message.fetch("amount")]
                )
                effects += 1
              rescue SQLite3::ConstraintException
                duplicate = true
                duplicate_deliveries += 1
              end
              receiver.execute("COMMIT")
            rescue StandardError
              receiver.execute("ROLLBACK") rescue nil
              raise
            end
            sender.execute("BEGIN IMMEDIATE")
            begin
              sender.execute(
                "UPDATE outbox SET published = 1 WHERE id = ? AND published = 0", [id]
              )
              sender.execute("COMMIT")
            rescue StandardError
              sender.execute("ROLLBACK") rescue nil
              raise
            end
            trace << {
              "delivery" => index,
              "message_id" => id,
              "duplicate" => duplicate,
              "applied" => !duplicate,
              "effects" => effects
            }
          end
        ensure
          sender.close unless sender.closed?
          receiver.close unless receiver.closed?
        end
        inbox_count = 0
        applied_ids = []
        SQLite3::Database.open(receiver_path, readonly: true) do |check|
          inbox_count = check.get_first_value("SELECT COUNT(*) FROM inbox").to_i
          applied_ids = check.execute(
            "SELECT message_id FROM applied ORDER BY message_id"
          ).map(&:first)
        end
        matched = effects == @orders.length &&
          inbox_count == @orders.length &&
          applied_ids.length == @orders.length &&
          applied_ids.sort == @orders.sort &&
          duplicate_deliveries == @deliveries.length - @orders.length &&
          sender_mode == "wal" && receiver_mode == "wal"
        {
          "status" => matched ? "completed" : "unknown",
          "reason" => matched ? "effectively_once" : "effect_mismatch",
          "outcome" => matched ? "effectively_once" : "unknown",
          "runtime_version" => RUBY_VERSION,
          "sqlite_version" => SQLite3::SQLITE_VERSION,
          "journal_mode" => sender_mode,
          "receiver_journal_mode" => receiver_mode,
          "wal" => sender_mode == "wal" && receiver_mode == "wal",
          "orders" => @orders.dup,
          "deliveries" => @deliveries.dup,
          "delivery_count" => @deliveries.length,
          "duplicate_deliveries" => duplicate_deliveries,
          "duplicates" => duplicate_deliveries,
          "inbox_count" => inbox_count,
          "effects" => effects,
          "applied" => applied_ids,
          "applied_ids" => applied_ids,
          "matched" => matched,
          "trace" => trace
        }
      end
    rescue LoadError => e
      { "status" => "blocked", "reason" => "sqlite3", "message" => e.message }
    rescue StandardError => e
      { "status" => "unknown", "reason" => e.message }
    end

    # ---------- Lean certificate generation ----------

    def lean_module_source
      @lean_module_source ||= File.read(
        File.expand_path("../../Rails/GenOutboxWfg.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def write_unknown_certificate(dir, reason)
      text = +lean_module_source
      text << "\n-- exploration stopped without a proof: #{reason}\n"
      File.binwrite(File.join(dir, "outbox_wfg.lean"), text)
    end

    def certificate_lean(result)
      body =
        case @kind
        when "wfg_ordered" then wfg_ordered_certificate(result)
        when "wfg_cyclic" then wfg_cyclic_certificate(result)
        when "no_outbox_crash" then no_outbox_crash_certificate(result)
        when "outbox_inbox_effectively_once" then outbox_inbox_certificate(result)
        else raise ArgumentError, "invalid kind"
        end
      "#{lean_module_source}\nopen GenOutboxWfg\n\n#{body}"
    end

    def rank_function_source(resources)
      clauses = resources.each_with_index.map { |resource, rank| "  | #{resource} => #{rank}" }
      "def witnessRank : Nat → Nat\n#{clauses.join("\n")}\n  | _ => 0\n"
    end

    def pairs_literal(pairs)
      "[#{pairs.map { |from, to| "(#{from}, #{to})" }.join(', ')}]"
    end

    def wfg_ordered_certificate(result)
      resources = result.fetch("__resources")
      edges = result.fetch("__edges")
      <<~LEAN
        #{rank_function_source(resources)}
        def witnessGraph : WaitForGraph :=
          { resources := [#{resources.join(', ')}],
            rank := witnessRank,
            edges := #{pairs_literal(edges)} }

        theorem witnessOrderedB : WellOrderedB witnessGraph = true := by decide +kernel

        theorem witnessOrdered : WellOrdered witnessGraph :=
          wellOrdered_of_bool witnessGraph witnessOrderedB

        theorem witnessResourcesNonempty : witnessGraph.resources ≠ [] := by decide +kernel

        theorem witnessStrictOrderSafe :
            (∀ r : Nat, ¬ WfgPath witnessGraph.edges r r) ∧
              ∃ r ∈ witnessGraph.resources, Unblocked witnessGraph r :=
          strict_order_acyclic_no_deadlock witnessGraph witnessResourcesNonempty witnessOrdered

        theorem witnessUnblocked :
            ∃ r ∈ witnessGraph.resources, Unblocked witnessGraph r :=
          witnessStrictOrderSafe.2
      LEAN
    end

    def wfg_cyclic_certificate(result)
      resources = result.fetch("__resources")
      k = resources.length
      <<~LEAN
        def witnessK : Nat := #{k}
        theorem witnessPositive : 0 < witnessK := by decide +kernel
        theorem witnessCycleDeadlock :
            (∀ i < witnessK, ¬ cycleEnabled witnessK i) ∧
              (∀ i < witnessK, cycleRequest witnessK i ∈ cycleHeld witnessK) :=
          wfg_cycle_implies_deadlock witnessK witnessPositive
        theorem witnessCycleResources : cycleHeld witnessK = [#{resources.join(', ')}] := by
          decide +kernel
      LEAN
    end

    def no_outbox_crash_certificate(result)
      id = result.fetch("__message_id")
      <<~LEAN
        theorem witnessNoOutboxCrash :
            let s1 := commitNoOutbox #{id} noOutboxInitial
            let s2 := crashProcess s1
            let s3 := publishBroker #{id} s2
            #{id} ∈ s3.committed ∧ #{id} ∉ s3.outbox ∧
              #{id} ∉ s3.published ∧ s3.crashed = true :=
          no_outbox_crash_loses_any_message #{id}
      LEAN
    end

    def outbox_inbox_certificate(result)
      orders = result.fetch("__orders")
      deliveries = result.fetch("__deliveries")
      first = orders.first
      code = +""
      code << <<~LEAN
        theorem witnessOutboxBase : OutboxBacked emptyTxState := outboxBacked_empty

        def witnessOrderId : Nat := #{first}
        def witnessOrderData : Nat := #{(first * 10) + 1}

        theorem witnessTransactionalOutbox :
            OutboxBacked (crashTx (atomicOutboxTx witnessOrderId witnessOrderData emptyTxState)) :=
          transactional_outbox_preserves_delivery emptyTxState outboxBacked_empty
            witnessOrderId witnessOrderData
      LEAN
      orders.each_with_index do |id, index|
        count = deliveries.count(id)
        code << <<~LEAN
          def witnessInboxState#{index} : InboxState := { inbox := [], effects := 0 }

          theorem witnessInboxNotMem#{index} :
              #{id} ∉ witnessInboxState#{index}.inbox := by decide +kernel

          theorem witnessInboxEffectivelyOnce#{index} :
              (inboxReceive #{id} witnessInboxState#{index}).effects =
                  witnessInboxState#{index}.effects + 1 ∧
                #{id} ∈ (inboxReceive #{id} witnessInboxState#{index}).inbox ∧
                (∀ n : Nat, relayRepeat #{id} n (inboxReceive #{id} witnessInboxState#{index}) =
                  inboxReceive #{id} witnessInboxState#{index}) ∧
                (∀ n : Nat, (relayRepeat #{id} n witnessInboxState#{index}).effects ≤
                  witnessInboxState#{index}.effects + 1) :=
            outbox_plus_persistent_inbox_effectively_once #{id}
              witnessInboxState#{index} witnessInboxNotMem#{index}

          theorem witnessDedupCount#{index} :
              (relayRepeat #{id} #{count} witnessInboxState#{index}).effects = 1 ∧
                (relayRepeat #{id} #{count} witnessInboxState#{index}).inbox = [#{id}] := by
            decide +kernel
        LEAN
      end
      code << <<~LEAN
        theorem witnessEviction :
            (inboxReceive 1 (evictKey 1 (inboxReceive 1 { inbox := [], effects := 0 }))).effects = 2 := by
          decide +kernel
      LEAN
      code
    end
  end
end
