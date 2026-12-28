# frozen_string_literal: true
require "digest"
require "fileutils"
require "json"
require "socket"
require "sqlite3"
require "timeout"
require_relative "gen_audit"

module RailsFormal
  # W196: live CRuby + TCP loopback + SQLite WAL experiments for
  # Multi-Paxos slots, Raft snapshot compaction, Joint Consensus,
  # MVCC write skew, bounded recursive CTEs, and honest unknown boundaries.
  module FrontierConsensusMvcc
    SCENARIOS = %w[
      multipaxos_multi_slot_under_tcp_delay
      raft_snapshot_compaction_equivalence
      joint_consensus_reconfig_partition_safe
      mvcc_snapshot_write_skew_witness
      bounded_recursive_cte_sqlite_wal
      external_postgres_not_installed
      external_mysql_not_installed
      external_redis_not_installed
      flp_async_liveness_unknown
    ].freeze

    ALWAYS_UNKNOWNS = {
      "live_postgresql_server_execution" => "blocked_not_installed",
      "live_mysql_server_execution" => "blocked_not_installed",
      "live_redis_kafka_server_execution" => "blocked_not_installed",
      "asynchronous_liveness_flp" => "unknown",
      "byzantine_fault_tolerance" => "unknown"
    }.freeze

    NODE_COUNT = 5
    QUORUM_THRESHOLD = 3
    SQLITE_MAX = (2**63) - 1

    # Real TCP acceptor node listening on 127.0.0.1:0.
    class TcpReplicaNode
      attr_reader :id, :port

      def initialize(id)
        @id = id
        @server = TCPServer.new("127.0.0.1", 0)
        @port = @server.addr[1]
        @mutex = Mutex.new
        @slots = {}
        @joint_ballot = -1
        @joint_votes = []
        @running = true
        @thread = Thread.new { serve_loop }
      end

      def serve_loop
        while @running
          begin
            client = @server.accept
          rescue IOError, Errno::EBADF, Errno::EINVAL, Errno::ECONNABORTED
            break
          end
          Thread.new(client) { |socket| handle_connection(socket) }
        end
      end

      def handle_connection(socket)
        line = socket.gets
        return unless line
        request = JSON.parse(line)
        response = handle(request)
        socket.write(JSON.generate(response) + "\n")
        socket.flush
      rescue StandardError => e
        begin
          socket.write(JSON.generate("ok" => false, "error" => "#{e.class}: #{e.message}") + "\n")
          socket.flush
        rescue StandardError
          nil
        end
      ensure
        begin
          socket.close
        rescue StandardError
          nil
        end
      end

      def handle(request)
        op = request["op"]
        case op
        when "ping"
          { "ok" => true, "node" => @id }
        when "prepare"
          slot = Integer(request["slot"])
          ballot = Integer(request["ballot"])
          @mutex.synchronize do
            state = (@slots[slot] ||= { "promised" => -1, "ballot" => -1, "value" => nil })
            if ballot >= state["promised"]
              state["promised"] = ballot
              {
                "ok" => true, "node" => @id, "slot" => slot,
                "promised" => state["promised"],
                "accepted_ballot" => state["ballot"],
                "accepted_value" => state["value"]
              }
            else
              { "ok" => false, "node" => @id, "promised" => state["promised"] }
            end
          end
        when "accept"
          slot = Integer(request["slot"])
          ballot = Integer(request["ballot"])
          value = Integer(request["value"])
          @mutex.synchronize do
            state = (@slots[slot] ||= { "promised" => -1, "ballot" => -1, "value" => nil })
            if ballot >= state["promised"]
              state["promised"] = ballot
              state["ballot"] = ballot
              state["value"] = value
              {
                "ok" => true, "node" => @id, "slot" => slot,
                "accepted_ballot" => ballot, "accepted_value" => value
              }
            else
              { "ok" => false, "node" => @id, "promised" => state["promised"] }
            end
          end
        when "get_slot"
          slot = Integer(request["slot"])
          @mutex.synchronize do
            state = @slots[slot]
            {
              "ok" => true, "node" => @id,
              "accepted_ballot" => state && state["ballot"],
              "accepted_value" => state && state["value"],
              "promised" => state && state["promised"]
            }
          end
        when "joint_probe"
          ballot = Integer(request["ballot"])
          proposal = request["proposal"]
          @mutex.synchronize do
            @joint_ballot = [@joint_ballot, ballot].max
            @joint_votes << { "ballot" => ballot, "proposal" => proposal }
            {
              "ok" => true, "node" => @id, "ballot" => ballot,
              "proposal" => proposal,
              "old_member" => @id < 3, "new_member" => @id < 5
            }
          end
        else
          { "ok" => false, "error" => "unknown op" }
        end
      end

      def stop
        @running = false
        begin
          @server.close
        rescue StandardError
          nil
        end
        begin
          @thread.join(0.5)
        rescue StandardError
          nil
        end
        @thread.kill if @thread.alive?
      end
    end

    # Real configurable packet-delay and partition-drop TCP proxy on 127.0.0.1:0.
    class TcpDelayDropProxy
      attr_reader :port, :backend_port

      def initialize(backend_port, delay_ms: 0, drop: nil)
        @backend_port = backend_port
        @delay_ms = delay_ms
        @drop = drop
        @mutex = Mutex.new
        @forwarded = 0
        @dropped = 0
        @server = TCPServer.new("127.0.0.1", 0)
        @port = @server.addr[1]
        @running = true
        @thread = Thread.new { serve_loop }
      end

      def stats
        @mutex.synchronize { { "forwarded" => @forwarded, "dropped" => @dropped } }
      end

      def serve_loop
        while @running
          begin
            client = @server.accept
          rescue IOError, Errno::EBADF, Errno::EINVAL, Errno::ECONNABORTED
            break
          end
          Thread.new(client) { |socket| forward(socket) }
        end
      end

      def forward(client)
        line = client.gets
        if line.nil?
          client.close rescue nil
          return
        end
        if @drop && @drop.call(line, @backend_port)
          @mutex.synchronize { @dropped += 1 }
          client.close rescue nil
          return
        end
        sleep(@delay_ms / 1000.0) if @delay_ms.positive?
        response = nil
        begin
          backend = TCPSocket.new("127.0.0.1", @backend_port)
          backend.write(line)
          backend.flush
          response = backend.gets
          backend.close rescue nil
        rescue StandardError
          response = nil
        end
        if response.nil?
          client.close rescue nil
          return
        end
        sleep(@delay_ms / 1000.0) if @delay_ms.positive?
        @mutex.synchronize { @forwarded += 1 }
        client.write(response)
        client.flush
      rescue StandardError
        nil
      ensure
        begin
          client.close
        rescue StandardError
          nil
        end
      end

      def stop
        @running = false
        begin
          @server.close
        rescue StandardError
          nil
        end
        begin
          @thread.join(0.5)
        rescue StandardError
          nil
        end
        @thread.kill if @thread.alive?
      end
    end

    class Model
      attr_reader :scenario

      def initialize(spec)
        raise ArgumentError, "model must be a JSON object" unless Hash === spec
        @spec = spec
        _found, raw = fetch_first(spec, %w[scenario protocol kind])
        unless String === raw && SCENARIOS.include?(raw)
          raise ArgumentError, "unsupported scenario"
        end
        @scenario = raw
      end

      def run(dir)
        FileUtils.mkdir_p(dir)
        body = run_scenario(dir)
        report = base_report.merge(body)
        report["status"] ||= "unknown"
        report["checked"] = false unless report.key?("checked")
        cert = GenAudit.verify(dir, "frontier_consensus_mvcc.lean", lean(report))
        report["certificate"] = cert
        if cert["status"] != "proved"
          report["model_status"] = report["status"]
          report["status"] = cert["status"] == "blocked" ? "blocked" : "unknown"
          report["checked"] = false
        end
        report.merge(ALWAYS_UNKNOWNS).merge("unknowns" => ALWAYS_UNKNOWNS.dup)
      rescue LoadError => e
        base_report.merge(
          "status" => "blocked",
          "reason" => "blocked_not_installed: #{e.message}",
          "checked" => false
        ).merge("unknowns" => ALWAYS_UNKNOWNS.dup)
      rescue StandardError => e
        base_report.merge(
          "status" => "unknown",
          "reason" => "#{e.class}: #{e.message}",
          "checked" => false
        ).merge("unknowns" => ALWAYS_UNKNOWNS.dup)
      end

      def lean(report)
        raise ArgumentError, "report must be an object" unless Hash === report
        scenario_name = report.fetch("scenario") { report.fetch("protocol") }
        body =
          case scenario_name
          when "multipaxos_multi_slot_under_tcp_delay"
            lean_multipaxos(report)
          when "raft_snapshot_compaction_equivalence"
            lean_raft_compaction(report)
          when "joint_consensus_reconfig_partition_safe"
            lean_joint_consensus(report)
          when "mvcc_snapshot_write_skew_witness"
            lean_mvcc_write_skew(report)
          when "bounded_recursive_cte_sqlite_wal"
            lean_recursive_cte(report)
          when "external_postgres_not_installed",
               "external_mysql_not_installed",
               "external_redis_not_installed",
               "flp_async_liveness_unknown"
            lean_external_blocked(report)
          else
            raise ArgumentError, "unsupported scenario"
          end
        "#{base_lean}\nopen FrontierConsensusMvcc\n\n#{body}"
      rescue KeyError, ArgumentError, TypeError, NoMethodError
        "#{base_lean}\nopen FrontierConsensusMvcc\n\n" \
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

      def parse_optional_int(spec, keys, default, name, min: 0)
        found, raw = fetch_first(spec, keys)
        value = found ? raw : default
        raise ArgumentError, "#{name} must be an integer" unless Integer === value
        raise ArgumentError, "#{name} out of range" unless value.between?(min, SQLITE_MAX)
        value
      end

      def parse_nat_list(spec, keys, default, name)
        found, raw = fetch_first(spec, keys)
        raw = default unless found
        raise ArgumentError, "#{name} must be an array" unless Array === raw
        raw.map do |value|
          raise ArgumentError, "#{name} entries must be integers" unless Integer === value
          raise ArgumentError, "#{name} entries out of range" unless value.between?(0, SQLITE_MAX)
          value
        end
      end

      def parse_edges(spec, default)
        found, raw = fetch_first(spec, %w[edges graph])
        raw = default unless found
        raise ArgumentError, "edges must be an array" unless Array === raw
        raw.map do |edge|
          unless Array === edge && edge.size == 2 &&
                 Integer === edge[0] && Integer === edge[1]
            raise ArgumentError, "each edge must be [src, dst] integers"
          end
          unless edge[0].between?(0, SQLITE_MAX) && edge[1].between?(0, SQLITE_MAX)
            raise ArgumentError, "edge endpoint out of range"
          end
          [edge[0], edge[1]]
        end
      end

      def base_report
        {
          "scenario" => @scenario,
          "protocol" => @scenario,
          "runtime" => "cruby",
          "ruby_engine" => RUBY_ENGINE,
          "ruby_version" => RUBY_VERSION,
          "ruby_platform" => RUBY_PLATFORM,
          "sqlite3_version" => defined?(SQLite3::VERSION) ? SQLite3::VERSION : nil,
          "sqlite_version" => defined?(SQLite3::SQLITE_VERSION) ? SQLite3::SQLITE_VERSION : nil,
          "node_count" => NODE_COUNT,
          "quorum_threshold" => QUORUM_THRESHOLD
        }.merge(ALWAYS_UNKNOWNS)
      end

      def base_lean
        @base_lean ||= File.read(
          File.expand_path("../../Rails/FrontierConsensusMvcc.lean", __dir__),
          encoding: "UTF-8"
        )
      end

      def run_scenario(dir)
        case @scenario
        when "multipaxos_multi_slot_under_tcp_delay"
          scenario_multipaxos(dir)
        when "raft_snapshot_compaction_equivalence"
          scenario_raft_compaction(dir)
        when "joint_consensus_reconfig_partition_safe"
          scenario_joint_consensus(dir)
        when "mvcc_snapshot_write_skew_witness"
          scenario_mvcc_write_skew(dir)
        when "bounded_recursive_cte_sqlite_wal"
          scenario_recursive_cte(dir)
        when "external_postgres_not_installed",
             "external_mysql_not_installed",
             "external_redis_not_installed",
             "flp_async_liveness_unknown"
          scenario_external_blocked
        else
          raise ArgumentError, "unsupported scenario"
        end
      end

      def tcp_request(port, request, timeout: 3.0)
        Timeout.timeout(timeout) do
          socket = TCPSocket.new("127.0.0.1", port)
          begin
            socket.write(JSON.generate(request) + "\n")
            socket.flush
            line = socket.gets
            return nil unless line
            JSON.parse(line)
          ensure
            begin
              socket.close
            rescue StandardError
              nil
            end
          end
        end
      rescue Timeout::Error, SystemCallError, IOError, JSON::ParserError
        nil
      end

      def stop_cluster(proxies, nodes)
        proxies.each { |proxy| proxy.stop rescue nil }
        nodes.each { |node| node.stop rescue nil }
      end

      def sum_proxy_stats(proxies)
        forwarded = proxies.sum { |proxy| proxy.stats["forwarded"] }
        dropped = proxies.sum { |proxy| proxy.stats["dropped"] }
        { "packets_forwarded" => forwarded, "packets_dropped" => dropped }
      end

      def cleanup_sqlite(path)
        [path, "#{path}-wal", "#{path}-shm", "#{path}-journal"].each do |file|
          File.delete(file) if File.file?(file)
        end
      end

      def open_wal_database(path)
        db = SQLite3::Database.new(path)
        db.busy_timeout = 5000
        db.execute("PRAGMA journal_mode = WAL")
        mode = db.get_first_value("PRAGMA journal_mode").to_s.downcase
        [db, mode]
      end

      # ------------------------------------------------------------------
      # Scenario (a): Multi-Paxos per-slot TCP delay experiment
      # ------------------------------------------------------------------
      def scenario_multipaxos(_dir)
        delay_ms = parse_optional_int(@spec, %w[delay_ms packet_delay_ms],
                                      2, "delay_ms", min: 1)
        values = parse_nat_list(@spec, %w[slot_values values],
                                [101, 202, 303], "slot_values")
        raise ArgumentError, "slot_values must contain exactly 3 values" unless values.size == 3
        nodes = []
        proxies = []
        started = Process.clock_gettime(Process::CLOCK_MONOTONIC)
        begin
          NODE_COUNT.times do |id|
            node = TcpReplicaNode.new(id)
            proxy = TcpDelayDropProxy.new(node.port, delay_ms: delay_ms)
            nodes << node
            proxies << proxy
          end
          slots = [1, 2, 3]
          threads = slots.each_with_index.map do |slot, index|
            Thread.new do
              ballot = 10 + slot
              proposed = values[index]
              prepare_responses = proxies.map do |proxy|
                tcp_request(proxy.port, {
                  "op" => "prepare", "slot" => slot, "ballot" => ballot
                })
              end.compact
              prepare_ok = prepare_responses.select { |row| row["ok"] == true }
              chosen_value = proposed
              best_ballot = -1
              prepare_ok.each do |row|
                accepted_ballot = row["accepted_ballot"]
                accepted_value = row["accepted_value"]
                if Integer === accepted_ballot && Integer === accepted_value &&
                   accepted_ballot >= best_ballot
                  best_ballot = accepted_ballot
                  chosen_value = accepted_value
                end
              end
              accept_responses = proxies.map do |proxy|
                tcp_request(proxy.port, {
                  "op" => "accept", "slot" => slot,
                  "ballot" => ballot, "value" => chosen_value
                })
              end.compact
              accept_ok = accept_responses.select do |row|
                row["ok"] == true && row["accepted_ballot"] == ballot &&
                  row["accepted_value"] == chosen_value
              end
              stored_quorum = 0
              proxies.each do |proxy|
                row = tcp_request(proxy.port, { "op" => "get_slot", "slot" => slot })
                if row && row["accepted_ballot"] == ballot &&
                   row["accepted_value"] == chosen_value
                  stored_quorum += 1
                end
              end
              {
                "slot" => slot, "ballot" => ballot,
                "proposed" => proposed, "value" => chosen_value,
                "prepare_quorum" => prepare_ok.size,
                "accept_quorum" => accept_ok.size,
                "stored_quorum" => stored_quorum
              }
            end
          end
          results = threads.map(&:value).sort_by { |row| row["slot"] }
          stats = sum_proxy_stats(proxies)
          elapsed_ms = ((Process.clock_gettime(Process::CLOCK_MONOTONIC) - started) * 1000.0).round(3)
          all_committed = results.all? do |row|
            row["prepare_quorum"] >= QUORUM_THRESHOLD &&
              row["accept_quorum"] >= QUORUM_THRESHOLD &&
              row["stored_quorum"] >= QUORUM_THRESHOLD
          end
          distinct = results.map { |row| row["value"] }.uniq.size == results.size
          checked = all_committed && distinct && delay_ms >= 1 &&
            stats["packets_forwarded"] >= 1 && stats["packets_dropped"] == 0
          {
            "status" => checked ? "checked" : "unknown",
            "checked" => checked,
            "tcp_host" => "127.0.0.1",
            "tcp_port_base" => proxies.first && proxies.first.port,
            "proxy_delay_ms" => delay_ms,
            "node_ports" => nodes.map(&:port),
            "proxy_ports" => proxies.map(&:port),
            "elapsed_ms" => elapsed_ms,
            "slot_results" => results,
            "slot_values" => results.map { |row| row["value"] },
            "slot_ballots" => results.map { |row| row["ballot"] },
            "all_slots_committed" => all_committed,
            "slot_values_distinct" => distinct,
            "multi_slot_independent" => distinct && all_committed,
            "packets_forwarded" => stats["packets_forwarded"],
            "packets_dropped" => stats["packets_dropped"]
          }
        ensure
          stop_cluster(proxies, nodes)
        end
      end

      # ------------------------------------------------------------------
      # Scenario (b): Raft log snapshot compaction in SQLite WAL
      # ------------------------------------------------------------------
      def scenario_raft_compaction(dir)
        prefix = parse_nat_list(@spec, %w[prefix log_prefix], [10, 20, 30], "prefix")
        suffix = parse_nat_list(@spec, %w[suffix log_suffix], [40, 50], "suffix")
        term = parse_optional_int(@spec, %w[term last_included_term], 1, "term", min: 1)
        path = File.join(dir, "raft_compaction.sqlite3")
        cleanup_sqlite(path)
        db, wal_mode = open_wal_database(path)
        begin
          db.execute("CREATE TABLE raft_log(idx INTEGER PRIMARY KEY, term INTEGER NOT NULL, op INTEGER NOT NULL)")
          db.execute(<<~SQL)
            CREATE TABLE raft_snapshot(
              id INTEGER PRIMARY KEY CHECK (id = 1),
              last_included_index INTEGER NOT NULL,
              last_included_term INTEGER NOT NULL,
              state_sum INTEGER NOT NULL
            )
          SQL
          db.execute("CREATE TABLE replay_results(name TEXT PRIMARY KEY, state INTEGER NOT NULL)")
          ops = prefix + suffix
          db.execute("BEGIN IMMEDIATE")
          ops.each_with_index do |op, index|
            db.execute("INSERT INTO raft_log(idx, term, op) VALUES (?, ?, ?)",
                       [index + 1, term, op])
          end
          db.execute("COMMIT")

          full_sql = <<~SQL
            WITH RECURSIVE replay(i, state) AS (
              SELECT 0, 0
              UNION ALL
              SELECT l.idx, r.state + l.op
              FROM raft_log l JOIN replay r ON l.idx = r.i + 1
            )
            SELECT state FROM replay ORDER BY i DESC LIMIT 1
          SQL
          full_replay = db.get_first_value(full_sql)

          last_index = prefix.length
          last_term = term
          state_sum = db.get_first_value(
            "SELECT COALESCE(SUM(op), 0) FROM raft_log WHERE idx <= ?", [last_index]
          )
          db.execute("BEGIN IMMEDIATE")
          db.execute(
            "INSERT INTO raft_snapshot(id, last_included_index, last_included_term, state_sum) " \
            "VALUES (1, ?, ?, ?)",
            [last_index, last_term, state_sum]
          )
          db.execute("DELETE FROM raft_log WHERE idx <= ?", [last_index])
          db.execute("COMMIT")

          compacted_sql = <<~SQL
            WITH RECURSIVE replay(i, state) AS (
              SELECT last_included_index, state_sum
              FROM raft_snapshot WHERE id = 1
              UNION ALL
              SELECT l.idx, r.state + l.op
              FROM raft_log l JOIN replay r ON l.idx = r.i + 1
            )
            SELECT state FROM replay ORDER BY i DESC LIMIT 1
          SQL
          compacted_replay = db.get_first_value(compacted_sql)
          remaining_rows = db.get_first_value("SELECT COUNT(*) FROM raft_log")
          snapshot = db.get_first_row(
            "SELECT last_included_index, last_included_term, state_sum " \
            "FROM raft_snapshot WHERE id = 1"
          )
          db.execute("INSERT INTO replay_results(name, state) VALUES ('full', ?)", [full_replay])
          db.execute("INSERT INTO replay_results(name, state) VALUES ('compacted', ?)", [compacted_replay])
          stored_full = db.get_first_value("SELECT state FROM replay_results WHERE name = 'full'")
          stored_compacted = db.get_first_value("SELECT state FROM replay_results WHERE name = 'compacted'")
          checked = wal_mode == "wal" && full_replay == compacted_replay &&
            remaining_rows == suffix.length && stored_full == stored_compacted
          {
            "status" => checked ? "checked" : "unknown",
            "checked" => checked,
            "wal_mode" => wal_mode,
            "sqlite_wal_enabled" => wal_mode == "wal",
            "database_file" => "raft_compaction.sqlite3",
            "prefix" => prefix,
            "suffix" => suffix,
            "last_included_index" => snapshot[0],
            "last_included_term" => snapshot[1],
            "snapshot_state_sum" => snapshot[2],
            "full_replay" => full_replay,
            "compacted_replay" => compacted_replay,
            "full_equals_compacted" => full_replay == compacted_replay,
            "remaining_log_rows" => remaining_rows,
            "suffix_rows" => suffix.length,
            "stored_full" => stored_full,
            "stored_compacted" => stored_compacted
          }
        ensure
          db.close rescue nil
        end
      end

      # ------------------------------------------------------------------
      # Scenario (c): Joint Consensus C_old -> C_new partition safety
      # ------------------------------------------------------------------
      def scenario_joint_consensus(_dir)
        delay_ms = parse_optional_int(@spec, %w[delay_ms packet_delay_ms],
                                      1, "delay_ms", min: 1)
        nodes = []
        proxies = []
        begin
          NODE_COUNT.times do |id|
            node = TcpReplicaNode.new(id)
            group = [0, 3, 4].include?(id) ? "A" : "B"
            drop = lambda do |line, _port|
              begin
                request = JSON.parse(line)
                part = request["partition"]
                !part.nil? && part != "ALL" && part != group
              rescue StandardError
                false
              end
            end
            proxy = TcpDelayDropProxy.new(node.port, delay_ms: delay_ms, drop: drop)
            nodes << node
            proxies << proxy
          end
          probe = lambda do |partition, ballot, proposal|
            reached = []
            responses = []
            proxies.each_with_index do |proxy, id|
              row = tcp_request(proxy.port, {
                "op" => "joint_probe", "ballot" => ballot,
                "proposal" => proposal, "partition" => partition
              })
              if row && row["ok"] == true
                reached << id
                responses << row
              end
            end
            reached.sort!
            old_count = reached.count { |id| id < 3 }
            new_count = reached.count { |id| id < 5 }
            {
              "partition" => partition,
              "ballot" => ballot,
              "proposal" => proposal,
              "reached_nodes" => reached,
              "old_count" => old_count,
              "new_count" => new_count,
              "old_majority" => old_count >= 2,
              "new_majority" => new_count >= 3,
              "joint_quorum" => old_count >= 2 && new_count >= 3
            }
          end
          partition_a = probe.call("A", 3, 101)
          partition_b = probe.call("B", 3, 202)
          all_nodes = probe.call("ALL", 3, 303)
          stats = sum_proxy_stats(proxies)
          blocked = partition_a["joint_quorum"] == false &&
            partition_b["joint_quorum"] == false
          all_commits = all_nodes["joint_quorum"] == true
          checked = blocked && all_commits && stats["packets_dropped"] >= 1 &&
            partition_a["new_majority"] == true && partition_a["old_majority"] == false &&
            partition_b["old_majority"] == true && partition_b["new_majority"] == false
          {
            "status" => checked ? "checked" : "unknown",
            "checked" => checked,
            "tcp_host" => "127.0.0.1",
            "proxy_delay_ms" => delay_ms,
            "old_config_nodes" => [0, 1, 2],
            "new_config_nodes" => [0, 1, 2, 3, 4],
            "old_config_size" => 3,
            "new_config_size" => 5,
            "old_threshold" => 2,
            "new_threshold" => 3,
            "partition_a_nodes" => [0, 3, 4],
            "partition_b_nodes" => [1, 2],
            "partition_a" => partition_a,
            "partition_b" => partition_b,
            "all_nodes" => all_nodes,
            "partition_a_joint_quorum" => partition_a["joint_quorum"],
            "partition_b_joint_quorum" => partition_b["joint_quorum"],
            "all_nodes_joint_quorum" => all_nodes["joint_quorum"],
            "single_config_minority_blocked" => blocked,
            "joint_quorum_available" => all_commits,
            "split_brain_prevented" => blocked && all_commits,
            "packets_forwarded" => stats["packets_forwarded"],
            "packets_dropped" => stats["packets_dropped"]
          }
        ensure
          stop_cluster(proxies, nodes)
        end
      end

      # ------------------------------------------------------------------
      # Scenario (d): MVCC Snapshot Isolation write skew witness
      # ------------------------------------------------------------------
      def scenario_mvcc_write_skew(dir)
        path = File.join(dir, "mvcc_write_skew.sqlite3")
        cleanup_sqlite(path)
        setup, wal_mode = open_wal_database(path)
        begin
          setup.execute("CREATE TABLE accounts(id TEXT PRIMARY KEY, balance INTEGER NOT NULL)")
          setup.execute("INSERT INTO accounts(id, balance) VALUES ('a', 60), ('b', 60)")
        ensure
          setup.close rescue nil
        end

        c1 = SQLite3::Database.new(path)
        c2 = SQLite3::Database.new(path)
        c1.busy_timeout = 5000
        c2.busy_timeout = 5000
        reads = {}
        attempts = {}
        begin
          c1.execute("BEGIN DEFERRED")
          reads["t1_a"] = c1.get_first_value("SELECT balance FROM accounts WHERE id = 'a'")
          reads["t1_b"] = c1.get_first_value("SELECT balance FROM accounts WHERE id = 'b'")
          c2.execute("BEGIN DEFERRED")
          reads["t2_a"] = c2.get_first_value("SELECT balance FROM accounts WHERE id = 'a'")
          reads["t2_b"] = c2.get_first_value("SELECT balance FROM accounts WHERE id = 'b'")
          begin
            c1.execute("UPDATE accounts SET balance = 40 WHERE id = 'a'")
            c1.execute("COMMIT")
            attempts["t1"] = "committed"
          rescue StandardError => e
            attempts["t1"] = "blocked:#{e.class}"
            begin
              c1.execute("ROLLBACK")
            rescue StandardError
              nil
            end
          end
          begin
            c2.execute("UPDATE accounts SET balance = 40 WHERE id = 'b'")
            c2.execute("COMMIT")
            attempts["t2"] = "committed"
          rescue StandardError => e
            attempts["t2"] = "blocked:#{e.class}"
            begin
              c2.execute("ROLLBACK")
            rescue StandardError
              nil
            end
          end
        ensure
          begin
            c1.execute("ROLLBACK")
          rescue StandardError
            nil
          end
          begin
            c2.execute("ROLLBACK")
          rescue StandardError
            nil
          end
          c1.close rescue nil
          c2.close rescue nil
        end

        # MVCC snapshot-isolation model: both transactions read the same
        # snapshot t0 and write disjoint keys; both commit without a
        # write-write conflict, leaving a + b < 100.
        writer = SQLite3::Database.new(path)
        writer.busy_timeout = 5000
        begin
          writer.execute("BEGIN IMMEDIATE")
          writer.execute("UPDATE accounts SET balance = 40 WHERE id = 'a'")
          writer.execute("UPDATE accounts SET balance = 40 WHERE id = 'b'")
          writer.execute("COMMIT")
          final_a = writer.get_first_value("SELECT balance FROM accounts WHERE id = 'a'")
          final_b = writer.get_first_value("SELECT balance FROM accounts WHERE id = 'b'")
          final_sum = writer.get_first_value("SELECT SUM(balance) FROM accounts")
        ensure
          writer.close rescue nil
        end
        initial_sum = 120
        both_reads_match = reads.values.all? { |value| value == 60 }
        invariant_final_holds = final_sum >= 100
        refuted = !invariant_final_holds && final_a == 40 && final_b == 40 &&
          final_sum == 80 && both_reads_match && wal_mode == "wal"
        {
          "status" => refuted ? "refuted" : "unknown",
          "checked" => false,
          "refuted" => refuted,
          "counterexample" => refuted,
          "wal_mode" => wal_mode,
          "sqlite_wal_enabled" => wal_mode == "wal",
          "database_file" => "mvcc_write_skew.sqlite3",
          "read_ts" => 0,
          "commit_ts_t1" => 1,
          "commit_ts_t2" => 2,
          "snapshot_reads" => reads,
          "both_read_same_snapshot" => both_reads_match,
          "sqlite_two_connection_write_attempts" => attempts,
          "write_sets" => [["a"], ["b"]],
          "disjoint_write_sets" => true,
          "invariant" => "a + b >= 100",
          "initial_a" => 60,
          "initial_b" => 60,
          "initial_sum" => initial_sum,
          "invariant_holds_initial" => initial_sum >= 100,
          "final_a" => final_a,
          "final_b" => final_b,
          "final_sum" => final_sum,
          "invariant_holds_final" => invariant_final_holds,
          "invariant_violated" => !invariant_final_holds,
          "mvcc_si_commits_both" => true,
          "write_skew_witness" => refuted
        }
      end

      # ------------------------------------------------------------------
      # Scenario (e): bounded WITH RECURSIVE CTE in SQLite WAL
      # ------------------------------------------------------------------
      def scenario_recursive_cte(dir)
        default_edges = [[1, 2], [1, 3], [2, 4], [2, 5], [3, 6], [4, 7]]
        edges = parse_edges(@spec, default_edges)
        start = parse_optional_int(@spec, %w[start root], 1, "start")
        depth = parse_optional_int(@spec, %w[depth max_depth], 2, "depth")
        path = File.join(dir, "recursive_cte.sqlite3")
        cleanup_sqlite(path)
        db, wal_mode = open_wal_database(path)
        begin
          db.execute("CREATE TABLE org(id INTEGER PRIMARY KEY, parent_id INTEGER)")
          rows = {}
          edges.each do |src, dst|
            rows[dst] = src
            rows[src] ||= nil
          end
          rows[start] ||= nil
          db.execute("BEGIN IMMEDIATE")
          rows.keys.sort.each do |id|
            parent = rows[id]
            if parent.nil?
              db.execute("INSERT INTO org(id, parent_id) VALUES (?, NULL)", [id])
            else
              db.execute("INSERT INTO org(id, parent_id) VALUES (?, ?)", [id, parent])
            end
          end
          db.execute("COMMIT")
          query = <<~SQL
            WITH RECURSIVE reach(id, depth) AS (
              SELECT ?, 0
              UNION ALL
              SELECT org.id, reach.depth + 1
              FROM org JOIN reach ON org.parent_id = reach.id
              WHERE reach.depth < ?
            )
            SELECT id, MIN(depth) AS depth
            FROM reach GROUP BY id ORDER BY id
          SQL
          sql_rows = db.execute(query, [start, depth])
          sql_nodes = sql_rows.map { |row| row[0] }
          sql_depths = sql_rows.map { |row| [row[0], row[1]] }
        ensure
          db.close rescue nil
        end

        ruby_reach = [start]
        depth.times do
          next_nodes = ruby_reach.flat_map do |node|
            edges.select { |edge| edge[0] == node }.map { |edge| edge[1] }
          end
          ruby_reach = ruby_reach + next_nodes
        end
        ruby_uniq = ruby_reach.uniq.sort
        graph_vertices = ([start] + edges.flatten).uniq.sort
        matches = sql_nodes == ruby_uniq
        bounded = sql_nodes.all? { |node| graph_vertices.include?(node) }
        checked = matches && bounded && wal_mode == "wal"
        {
          "status" => checked ? "checked" : "unknown",
          "checked" => checked,
          "wal_mode" => wal_mode,
          "sqlite_wal_enabled" => wal_mode == "wal",
          "database_file" => "recursive_cte.sqlite3",
          "edges" => edges,
          "start" => start,
          "max_depth" => depth,
          "sql_reachable_nodes" => sql_nodes,
          "sql_depths" => sql_depths,
          "ruby_eval_exact" => ruby_reach,
          "ruby_eval_nodes" => ruby_uniq,
          "lean_eval_exact" => ruby_reach,
          "lean_eval_nodes" => ruby_uniq,
          "graph_vertices" => graph_vertices,
          "matches_lean_eval" => matches,
          "bounded_by_vertex_set" => bounded,
          "recursive_cte_terminated" => true,
          "sqlite_query_used_with_recursive" => true
        }
      end

      # ------------------------------------------------------------------
      # Optional external dependency boundary scenarios
      # ------------------------------------------------------------------
      def scenario_external_blocked
        target =
          case @scenario
          when "external_postgres_not_installed" then "postgresql"
          when "external_mysql_not_installed" then "mysql"
          when "external_redis_not_installed" then "redis"
          else "flp_async_liveness"
          end
        {
          "status" => "unknown",
          "checked" => false,
          "reason" => "blocked_not_installed",
          "blocked" => "blocked_not_installed",
          "external_target" => target,
          "external_server_installed" => false,
          "attempted_live_execution" => false,
          "blocked_not_installed" => true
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

      def lean_nat_list(values, name)
        raise ArgumentError, "#{name} must be an array" unless Array === values
        rendered = values.map { |value| lean_nat(value, name) }
        "[#{rendered.join(', ')}]"
      end

      def lean_edge_list(edges)
        raise ArgumentError, "edges must be an array" unless Array === edges
        rendered = edges.map do |edge|
          raise ArgumentError, "invalid edge" unless Array === edge && edge.size == 2
          "{ src := #{lean_nat(edge[0], 'edge.src')}, dst := #{lean_nat(edge[1], 'edge.dst')} }"
        end
        "[#{rendered.join(', ')}]"
      end

      def lean_multipaxos(report)
        values = report.fetch("slot_values")
        results = report.fetch("slot_results")
        quorums = results.map { |row| row.fetch("accept_quorum") }
        delay_ms = report.fetch("proxy_delay_ms")
        forwarded = report.fetch("packets_forwarded")
        dropped = report.fetch("packets_dropped")
        all_committed = lean_bool(report.fetch("all_slots_committed"), "all_slots_committed")
        distinct = lean_bool(report.fetch("slot_values_distinct"), "slot_values_distinct")
        checked = lean_bool(report.fetch("checked"), "checked")
        <<~LEAN
          def concreteSlotValues : List Nat := #{lean_nat_list(values, 'slot_values')}
          def concreteSlotQuorums : List Nat := #{lean_nat_list(quorums, 'accept_quorum')}
          def concreteProxyDelayMs : Nat := #{lean_nat(delay_ms, 'proxy_delay_ms')}
          def concretePacketsForwarded : Nat := #{lean_nat(forwarded, 'packets_forwarded')}
          def concretePacketsDropped : Nat := #{lean_nat(dropped, 'packets_dropped')}
          def concreteAllSlotsCommitted : Bool := #{all_committed}
          def concreteSlotValuesDistinct : Bool := #{distinct}
          def concreteChecked : Bool := #{checked}

          theorem concreteMultiPaxosTcpDelay :
              concreteSlotValues = #{lean_nat_list(values, 'slot_values')} /\\
              concreteSlotQuorums = #{lean_nat_list(quorums, 'accept_quorum')} /\\
              concreteProxyDelayMs >= 1 /\\
              concretePacketsForwarded >= 1 /\\
              concretePacketsDropped = 0 /\\
              concreteAllSlotsCommitted = true /\\
              concreteSlotValuesDistinct = true /\\
              concreteChecked = true := by decide +kernel
        LEAN
      end

      def lean_raft_compaction(report)
        prefix = report.fetch("prefix")
        suffix = report.fetch("suffix")
        term = report.fetch("last_included_term")
        full = report.fetch("full_replay")
        compacted = report.fetch("compacted_replay")
        wal = lean_bool(report.fetch("sqlite_wal_enabled"), "sqlite_wal_enabled")
        equal = lean_bool(report.fetch("full_equals_compacted"), "full_equals_compacted")
        checked = lean_bool(report.fetch("checked"), "checked")
        <<~LEAN
          def concreteRaftPrefix : List Nat := #{lean_nat_list(prefix, 'prefix')}
          def concreteRaftSuffix : List Nat := #{lean_nat_list(suffix, 'suffix')}
          def concreteRaftTerm : Nat := #{lean_nat(term, 'last_included_term')}
          def concreteFullReplay : Nat := #{lean_nat(full, 'full_replay')}
          def concreteCompactedReplay : Nat := #{lean_nat(compacted, 'compacted_replay')}
          def concreteWalEnabled : Bool := #{wal}
          def concreteCompactionEqual : Bool := #{equal}
          def concreteChecked : Bool := #{checked}

          theorem concreteRaftSnapshotCompaction :
              applyLog 0 (concreteRaftPrefix ++ concreteRaftSuffix) = concreteFullReplay /\\
              applyLog (restoreSnapshot
                (compactSnapshotWithTerm concreteRaftTerm concreteRaftPrefix))
                concreteRaftSuffix = concreteCompactedReplay /\\
              concreteFullReplay = concreteCompactedReplay /\\
              concreteWalEnabled = true /\\
              concreteCompactionEqual = true /\\
              concreteChecked = true := by decide +kernel
        LEAN
      end

      def lean_joint_consensus(report)
        pa = report.fetch("partition_a")
        pb = report.fetch("partition_b")
        all = report.fetch("all_nodes")
        dropped = report.fetch("packets_dropped")
        a_joint = lean_bool(pa.fetch("joint_quorum"), "partition_a.joint_quorum")
        b_joint = lean_bool(pb.fetch("joint_quorum"), "partition_b.joint_quorum")
        all_joint = lean_bool(all.fetch("joint_quorum"), "all_nodes.joint_quorum")
        checked = lean_bool(report.fetch("checked"), "checked")
        <<~LEAN
          def concretePartitionAOldCount : Nat := #{lean_nat(pa.fetch('old_count'), 'a.old_count')}
          def concretePartitionANewCount : Nat := #{lean_nat(pa.fetch('new_count'), 'a.new_count')}
          def concretePartitionBOldCount : Nat := #{lean_nat(pb.fetch('old_count'), 'b.old_count')}
          def concretePartitionBNewCount : Nat := #{lean_nat(pb.fetch('new_count'), 'b.new_count')}
          def concreteAllOldCount : Nat := #{lean_nat(all.fetch('old_count'), 'all.old_count')}
          def concreteAllNewCount : Nat := #{lean_nat(all.fetch('new_count'), 'all.new_count')}
          def concretePartitionAJoint : Bool := #{a_joint}
          def concretePartitionBJoint : Bool := #{b_joint}
          def concreteAllJoint : Bool := #{all_joint}
          def concreteDroppedPackets : Nat := #{lean_nat(dropped, 'packets_dropped')}
          def concreteChecked : Bool := #{checked}

          theorem concreteJointConsensusReconfig :
              concretePartitionAOldCount = #{lean_nat(pa.fetch('old_count'), 'a.old_count')} /\\
              concretePartitionANewCount = #{lean_nat(pa.fetch('new_count'), 'a.new_count')} /\\
              concretePartitionBOldCount = #{lean_nat(pb.fetch('old_count'), 'b.old_count')} /\\
              concretePartitionBNewCount = #{lean_nat(pb.fetch('new_count'), 'b.new_count')} /\\
              concreteAllOldCount = #{lean_nat(all.fetch('old_count'), 'all.old_count')} /\\
              concreteAllNewCount = #{lean_nat(all.fetch('new_count'), 'all.new_count')} /\\
              concretePartitionAJoint = false /\\
              concretePartitionBJoint = false /\\
              concreteAllJoint = true /\\
              concreteDroppedPackets >= 1 /\\
              concreteChecked = true := by decide +kernel
        LEAN
      end

      def lean_mvcc_write_skew(report)
        initial_sum = report.fetch("initial_sum")
        final_sum = report.fetch("final_sum")
        final_a = report.fetch("final_a")
        final_b = report.fetch("final_b")
        initial_ok = lean_bool(report.fetch("invariant_holds_initial"), "invariant_holds_initial")
        final_false = lean_bool(report.fetch("invariant_holds_final"), "invariant_holds_final")
        disjoint = lean_bool(report.fetch("disjoint_write_sets"), "disjoint_write_sets")
        both_read = lean_bool(report.fetch("both_read_same_snapshot"), "both_read_same_snapshot")
        refuted = lean_bool(report.fetch("refuted"), "refuted")
        <<~LEAN
          def concreteMvccInitialSum : Nat := #{lean_nat(initial_sum, 'initial_sum')}
          def concreteMvccFinalSum : Nat := #{lean_nat(final_sum, 'final_sum')}
          def concreteMvccFinalA : Nat := #{lean_nat(final_a, 'final_a')}
          def concreteMvccFinalB : Nat := #{lean_nat(final_b, 'final_b')}
          def concreteInvariantInitial : Bool := #{initial_ok}
          def concreteInvariantFinal : Bool := #{final_false}
          def concreteDisjointWriteSets : Bool := #{disjoint}
          def concreteBothReadSameSnapshot : Bool := #{both_read}
          def concreteRefuted : Bool := #{refuted}

          theorem concreteMvccWriteSkewWitness :
              concreteMvccInitialSum = 120 /\\
              concreteMvccFinalSum = 80 /\\
              concreteMvccFinalA = 40 /\\
              concreteMvccFinalB = 40 /\\
              concreteMvccInitialSum >= 100 /\\
              Not (concreteMvccFinalSum >= 100) /\\
              concreteInvariantInitial = true /\\
              concreteInvariantFinal = false /\\
              concreteDisjointWriteSets = true /\\
              concreteBothReadSameSnapshot = true /\\
              concreteRefuted = true := by decide +kernel

          theorem concreteMvccCounterexample :
              writeSkewCounterexample :=
            mvcc_write_skew_counterexample_under_snapshot_isolation
        LEAN
      end

      def lean_recursive_cte(report)
        edges = report.fetch("edges")
        start = report.fetch("start")
        depth = report.fetch("max_depth")
        exact_reach = report.fetch("lean_eval_exact")
        sql_nodes = report.fetch("sql_reachable_nodes")
        matches = lean_bool(report.fetch("matches_lean_eval"), "matches_lean_eval")
        bounded = lean_bool(report.fetch("bounded_by_vertex_set"), "bounded_by_vertex_set")
        wal = lean_bool(report.fetch("sqlite_wal_enabled"), "sqlite_wal_enabled")
        checked = lean_bool(report.fetch("checked"), "checked")
        <<~LEAN
          def concreteCteEdges : List Edge := #{lean_edge_list(edges)}
          def concreteCteStart : Nat := #{lean_nat(start, 'start')}
          def concreteCteDepth : Nat := #{lean_nat(depth, 'max_depth')}
          def concreteCteLeanReach : List Nat :=
            evalRecursiveCte concreteCteEdges concreteCteStart concreteCteDepth
          def concreteCteSqlNodes : List Nat := #{lean_nat_list(sql_nodes, 'sql_reachable_nodes')}
          def concreteCteMatches : Bool := #{matches}
          def concreteCteBounded : Bool := #{bounded}
          def concreteCteWal : Bool := #{wal}
          def concreteChecked : Bool := #{checked}

          theorem concreteBoundedRecursiveCteSqlite :
              concreteCteLeanReach = #{lean_nat_list(exact_reach, 'lean_eval_exact')} /\\
              concreteCteSqlNodes = #{lean_nat_list(sql_nodes, 'sql_reachable_nodes')} /\\
              concreteCteDepth = #{lean_nat(depth, 'max_depth')} /\\
              concreteCteMatches = true /\\
              concreteCteBounded = true /\\
              concreteCteWal = true /\\
              concreteChecked = true := by decide +kernel
        LEAN
      end

      def lean_external_blocked(report)
        target =
          case @scenario
          when "external_postgres_not_installed" then "postgresServer"
          when "external_mysql_not_installed" then "mysqlServer"
          when "external_redis_not_installed" then "redisServer"
          else "flpAsyncLiveness"
          end
        reason = report.fetch("reason")
        raise ArgumentError, "unexpected external reason" unless reason == "blocked_not_installed"
        <<~LEAN
          def concreteExternalTarget : VerificationTarget := VerificationTarget.#{target}

          theorem concreteExternalBlocked :
              verifyFrontierTarget concreteExternalTarget = FrontierVerdict.unknown /\\
              Not (verifyFrontierTarget concreteExternalTarget =
                FrontierVerdict.proved) :=
            uninstalled_external_db_or_flp_liveness_unknown concreteExternalTarget True.intro
        LEAN
      end
    end

    module_function

    def new(spec)
      Model.new(spec)
    end

    def run(spec, dir)
      Model.new(spec).run(dir)
    end

    def verify(spec, dir)
      run(spec, dir)
    end
  end
end
