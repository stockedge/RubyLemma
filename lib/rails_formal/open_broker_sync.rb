# frozen_string_literal: true

require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "socket"
require "timeout"
require_relative "gen_audit"

module RailsFormal
  # W183: real TCP loopback durable broker backed by SQLite WAL plus
  # independent Ruby publisher/consumer OS child processes.
  module OpenBrokerSync
    CERT_FILENAME = "open_broker_sync.lean"
    BROKER_DB_NAME = "broker_queue.sqlite3"

    SCENARIOS = %w[
      broker_crash_redelivery_effectively_once
      broker_dlq_poison_routing
      broker_durable_restart_recovery
      volatile_broker_crash_loss
    ].freeze

    UNKNOWNS = {
      "third_party_broker_internals" => "unknown",
      "unbounded_network_partitions" => "unknown",
      "os_scheduler_fairness" => "unknown"
    }.freeze

    WIRE_COMMANDS = %w[PUBLISH FETCH ACK NACK EXPIRE_LEASES STATS SHUTDOWN].freeze

    BROKER_DURABLE_SCRIPT = <<~'RUBY'
      require "socket"
      require "json"
      require "sqlite3"

      $stdout.sync = true
      $stderr.sync = true

      mode = ARGV.fetch(0)
      db_path = ARGV.fetch(1)
      port_file = ARGV.fetch(2)
      max_retries = Integer(ARGV[3] || 2)

      def now_ms
        (Process.clock_gettime(Process::CLOCK_MONOTONIC) * 1000).to_i
      end

      def read_max_retries(db)
        Integer(db.get_first_value("SELECT value FROM meta WHERE key='max_retries'") || 2)
      end

      def stats_reply(db, port)
        counts = { "ready" => 0, "in_flight" => 0, "acked" => 0, "dlq" => 0 }
        db.execute("SELECT state, COUNT(*) FROM messages GROUP BY state").each do |state, count|
          counts[state] = count.to_i
        end
        dlq_ids = db.execute("SELECT id FROM messages WHERE state='dlq' ORDER BY id").flatten
        {
          "ok" => true,
          "ready" => counts["ready"],
          "in_flight" => counts["in_flight"],
          "acked" => counts["acked"],
          "dlq" => counts["dlq"],
          "counts" => counts,
          "total_published" => counts.values.sum,
          "max_retries" => read_max_retries(db),
          "journal_mode" => db.get_first_value("PRAGMA journal_mode").to_s.downcase,
          "dlq_ids" => dlq_ids,
          "port" => port,
          "durable" => true
        }
      end

      def handle(db, port, req)
        cmd = req["cmd"].to_s.upcase
        case cmd
        when "PUBLISH"
          id = Integer(req.fetch("id"))
          payload = req["payload"].to_s
          result = nil
          db.transaction(:immediate) do
            if db.get_first_value("SELECT 1 FROM messages WHERE id = ?", [id])
              result = { "ok" => false, "error" => "duplicate_id", "id" => id }
            else
              db.execute("INSERT INTO messages(id,payload,attempts,state,lease_until) VALUES(?,?,0,'ready',0)", [id, payload])
              result = { "ok" => true, "id" => id, "state" => "ready" }
            end
          end
          result
        when "FETCH"
          lease_ms = Integer(req.fetch("lease_ms", 100))
          now = req.key?("now") ? Integer(req["now"]) : now_ms
          msg = nil
          db.transaction(:immediate) do
            row = db.get_first_row("SELECT id,payload,attempts FROM messages WHERE state='ready' ORDER BY id LIMIT 1")
            if row
              attempts = row[2].to_i + 1
              lease_until = now + lease_ms
              db.execute("UPDATE messages SET state='in_flight', attempts=?, lease_until=? WHERE id=?", [attempts, lease_until, row[0]])
              msg = { "id" => row[0], "payload" => row[1], "attempts" => attempts, "lease_until" => lease_until }
            end
          end
          { "ok" => true, "message" => msg }
        when "ACK"
          id = Integer(req.fetch("id"))
          reply = nil
          db.transaction(:immediate) do
            row = db.get_first_row("SELECT state FROM messages WHERE id = ?", [id])
            if row.nil?
              reply = { "ok" => false, "error" => "unknown_message", "id" => id }
            elsif row[0] == "acked"
              reply = { "ok" => true, "id" => id, "state" => "acked", "already_acked" => true }
            elsif row[0] == "in_flight"
              db.execute("UPDATE messages SET state='acked', lease_until=0 WHERE id=?", [id])
              reply = { "ok" => true, "id" => id, "state" => "acked", "already_acked" => false }
            else
              reply = { "ok" => false, "error" => "not_in_flight", "state" => row[0], "id" => id }
            end
          end
          reply
        when "NACK"
          id = Integer(req.fetch("id"))
          reply = nil
          db.transaction(:immediate) do
            row = db.get_first_row("SELECT state, attempts FROM messages WHERE id = ?", [id])
            if row.nil?
              reply = { "ok" => false, "error" => "unknown_message", "id" => id }
            elsif row[0] != "in_flight"
              reply = { "ok" => false, "error" => "not_in_flight", "state" => row[0], "id" => id }
            else
              attempts = row[1].to_i
              new_state = attempts >= read_max_retries(db) ? "dlq" : "ready"
              db.execute("UPDATE messages SET state=?, lease_until=0 WHERE id=?", [new_state, id])
              reply = { "ok" => true, "id" => id, "state" => new_state, "attempts" => attempts }
            end
          end
          reply
        when "EXPIRE_LEASES"
          now = req.key?("now") ? Integer(req["now"]) : now_ms
          expired = []
          db.transaction(:immediate) do
            rows = db.execute("SELECT id, attempts FROM messages WHERE state='in_flight' AND lease_until <= ? ORDER BY id", [now])
            rows.each do |id, attempts|
              attempts = attempts.to_i
              new_state = attempts >= read_max_retries(db) ? "dlq" : "ready"
              db.execute("UPDATE messages SET state=?, lease_until=0 WHERE id=? AND state='in_flight'", [new_state, id])
              expired << { "id" => id, "attempts" => attempts, "state" => new_state }
            end
          end
          { "ok" => true, "now" => now, "expired" => expired, "count" => expired.length }
        when "STATS"
          stats_reply(db, port)
        when "SHUTDOWN"
          { "ok" => true, "shutdown" => true, "port" => port }
        else
          { "ok" => false, "error" => "unknown_command", "cmd" => cmd }
        end
      end

      server = TCPServer.new("127.0.0.1", 0)
      port = server.addr[1]
      tmp_port = "#{port_file}.tmp"
      File.write(tmp_port, port.to_s)
      File.rename(tmp_port, port_file)

      db = SQLite3::Database.new(db_path)
      db.busy_timeout = 5000
      db.execute("PRAGMA journal_mode=WAL")
      db.execute("PRAGMA synchronous=FULL")
      db.execute(<<~SQL)
        CREATE TABLE IF NOT EXISTS messages(
          id INTEGER PRIMARY KEY,
          payload TEXT NOT NULL,
          attempts INTEGER NOT NULL DEFAULT 0,
          state TEXT NOT NULL,
          lease_until INTEGER NOT NULL DEFAULT 0
        )
      SQL
      db.execute("CREATE TABLE IF NOT EXISTS meta(key TEXT PRIMARY KEY, value TEXT NOT NULL)")
      db.execute("INSERT OR IGNORE INTO meta(key,value) VALUES('max_retries', ?)", [max_retries.to_s])

      shutdown = false
      until shutdown
        ready = IO.select([server], nil, nil, 0.05)
        next unless ready
        client = server.accept
        begin
          while (line = client.gets)
            line = line.strip
            next if line.empty?
            req = JSON.parse(line)
            reply = handle(db, port, req)
            client.write(JSON.generate(reply) + "\n")
            client.flush
            if req["cmd"].to_s.upcase == "SHUTDOWN"
              shutdown = true
              break
            end
          end
        rescue JSON::ParserError => e
          begin
            client.write(JSON.generate({ "ok" => false, "error" => "invalid_json", "message" => e.message }) + "\n")
            client.flush
          rescue StandardError
            nil
          end
        ensure
          begin
            client.close
          rescue StandardError
            nil
          end
        end
      end
      begin
        db.close
      rescue StandardError
        nil
      end
      begin
        server.close
      rescue StandardError
        nil
      end
      exit 0
    RUBY

    BROKER_VOLATILE_SCRIPT = <<~'RUBY'
      require "socket"
      require "json"

      $stdout.sync = true
      $stderr.sync = true

      mode = ARGV.fetch(0)
      port_file = ARGV.fetch(1)
      max_retries = Integer(ARGV[2] || 2)
      trigger_file = ARGV[3]

      def now_ms
        (Process.clock_gettime(Process::CLOCK_MONOTONIC) * 1000).to_i
      end

      server = TCPServer.new("127.0.0.1", 0)
      port = server.addr[1]
      tmp_port = "#{port_file}.tmp"
      File.write(tmp_port, port.to_s)
      File.rename(tmp_port, port_file)

      messages = {}

      def stats_reply(messages, port, max_retries)
        counts = { "ready" => 0, "in_flight" => 0, "acked" => 0, "dlq" => 0 }
        messages.each_value { |m| counts[m["state"]] += 1 }
        dlq_ids = messages.values.select { |m| m["state"] == "dlq" }.map { |m| m["id"] }.sort
        {
          "ok" => true,
          "ready" => counts["ready"],
          "in_flight" => counts["in_flight"],
          "acked" => counts["acked"],
          "dlq" => counts["dlq"],
          "counts" => counts,
          "total_published" => messages.size,
          "max_retries" => max_retries,
          "journal_mode" => "none",
          "dlq_ids" => dlq_ids,
          "port" => port,
          "durable" => false
        }
      end

      def handle(messages, port, max_retries, req)
        cmd = req["cmd"].to_s.upcase
        case cmd
        when "PUBLISH"
          id = Integer(req.fetch("id"))
          if messages.key?(id)
            { "ok" => false, "error" => "duplicate_id", "id" => id }
          else
            messages[id] = {
              "id" => id, "payload" => req["payload"].to_s, "attempts" => 0,
              "state" => "ready", "lease_until" => 0
            }
            { "ok" => true, "id" => id, "state" => "ready" }
          end
        when "FETCH"
          lease_ms = Integer(req.fetch("lease_ms", 100))
          now = req.key?("now") ? Integer(req["now"]) : now_ms
          ready = messages.values.select { |m| m["state"] == "ready" }.sort_by { |m| m["id"] }.first
          if ready
            ready["attempts"] += 1
            ready["state"] = "in_flight"
            ready["lease_until"] = now + lease_ms
            msg = {
              "id" => ready["id"], "payload" => ready["payload"],
              "attempts" => ready["attempts"], "lease_until" => ready["lease_until"]
            }
          else
            msg = nil
          end
          { "ok" => true, "message" => msg }
        when "ACK"
          id = Integer(req.fetch("id"))
          m = messages[id]
          if m.nil?
            { "ok" => false, "error" => "unknown_message", "id" => id }
          elsif m["state"] == "acked"
            { "ok" => true, "id" => id, "state" => "acked", "already_acked" => true }
          elsif m["state"] == "in_flight"
            m["state"] = "acked"
            m["lease_until"] = 0
            { "ok" => true, "id" => id, "state" => "acked", "already_acked" => false }
          else
            { "ok" => false, "error" => "not_in_flight", "state" => m["state"], "id" => id }
          end
        when "NACK"
          id = Integer(req.fetch("id"))
          m = messages[id]
          if m.nil?
            { "ok" => false, "error" => "unknown_message", "id" => id }
          elsif m["state"] != "in_flight"
            { "ok" => false, "error" => "not_in_flight", "state" => m["state"], "id" => id }
          else
            new_state = m["attempts"] >= max_retries ? "dlq" : "ready"
            m["state"] = new_state
            m["lease_until"] = 0
            { "ok" => true, "id" => id, "state" => new_state, "attempts" => m["attempts"] }
          end
        when "EXPIRE_LEASES"
          now = req.key?("now") ? Integer(req["now"]) : now_ms
          expired = []
          messages.values.sort_by { |m| m["id"] }.each do |m|
            next unless m["state"] == "in_flight" && m["lease_until"] <= now
            new_state = m["attempts"] >= max_retries ? "dlq" : "ready"
            m["state"] = new_state
            m["lease_until"] = 0
            expired << { "id" => m["id"], "attempts" => m["attempts"], "state" => new_state }
          end
          { "ok" => true, "now" => now, "expired" => expired, "count" => expired.length }
        when "STATS"
          stats_reply(messages, port, max_retries)
        when "SHUTDOWN"
          { "ok" => true, "shutdown" => true, "port" => port }
        else
          { "ok" => false, "error" => "unknown_command", "cmd" => cmd }
        end
      end

      shutdown = false
      until shutdown
        if trigger_file && !trigger_file.empty? && File.file?(trigger_file)
          exit! 86
        end
        ready = IO.select([server], nil, nil, 0.05)
        next unless ready
        client = server.accept
        begin
          while (line = client.gets)
            line = line.strip
            next if line.empty?
            req = JSON.parse(line)
            reply = handle(messages, port, max_retries, req)
            client.write(JSON.generate(reply) + "\n")
            client.flush
            if req["cmd"].to_s.upcase == "SHUTDOWN"
              shutdown = true
              break
            end
          end
        rescue JSON::ParserError => e
          begin
            client.write(JSON.generate({ "ok" => false, "error" => "invalid_json", "message" => e.message }) + "\n")
            client.flush
          rescue StandardError
            nil
          end
        ensure
          begin
            client.close
          rescue StandardError
            nil
          end
        end
      end
      begin
        server.close
      rescue StandardError
        nil
      end
      exit 0
    RUBY

    PUBLISHER_SCRIPT = <<~'RUBY'
      require "socket"
      require "json"

      $stdout.sync = true
      $stderr.sync = true

      port = Integer(ARGV.fetch(0))
      id = Integer(ARGV.fetch(1))
      payload = ARGV.fetch(2)
      result_path = ARGV.fetch(3)

      sock = TCPSocket.new("127.0.0.1", port)
      sock.write(JSON.generate({ "cmd" => "PUBLISH", "id" => id, "payload" => payload }) + "\n")
      sock.flush
      line = sock.gets
      sock.close
      raise "empty broker response" unless line
      response = JSON.parse(line)
      info = {
        "pid" => Process.pid,
        "command" => "PUBLISH",
        "id" => id,
        "payload" => payload,
        "response" => response
      }
      File.write(result_path, JSON.generate(info))
      puts JSON.generate(info)
      exit(response["ok"] ? 0 : 3)
    RUBY

    CONSUMER_SCRIPT = <<~'RUBY'
      require "socket"
      require "json"
      require "sqlite3"

      $stdout.sync = true
      $stderr.sync = true

      def rpc(port, payload)
        sock = TCPSocket.new("127.0.0.1", port)
        sock.write(JSON.generate(payload) + "\n")
        sock.flush
        line = sock.gets
        sock.close
        raise "empty broker response" unless line
        JSON.parse(line)
      end

      port = Integer(ARGV.fetch(0))
      db_path = ARGV.fetch(1)
      mode = ARGV.fetch(2)
      lease_ms = Integer(ARGV.fetch(3))
      result_path = ARGV.fetch(4)

      info = { "pid" => Process.pid, "mode" => mode }
      fetch = rpc(port, { "cmd" => "FETCH", "lease_ms" => lease_ms })
      info["fetch"] = fetch
      message = fetch["message"]
      if message.nil?
        info["no_message"] = true
        File.write(result_path, JSON.generate(info.merge("ok" => true)))
        puts JSON.generate(info)
        exit 0
      end
      id = message.fetch("id")
      attempts = message.fetch("attempts")
      info["message_id"] = id
      info["attempts"] = attempts

      if mode == "nack"
        response = rpc(port, { "cmd" => "NACK", "id" => id })
        info["nack"] = response
        info["ok"] = response["ok"] == true
        File.write(result_path, JSON.generate(info))
        puts JSON.generate(info)
        exit(response["ok"] ? 0 : 4)
      end

      db = SQLite3::Database.new(db_path)
      db.busy_timeout = 5000
      db.execute("PRAGMA journal_mode=WAL")
      db.execute("CREATE TABLE IF NOT EXISTS inbox(id INTEGER PRIMARY KEY)")
      db.execute("CREATE TABLE IF NOT EXISTS orders(id INTEGER PRIMARY KEY, payload TEXT NOT NULL, attempt INTEGER NOT NULL)")
      applied = false
      db.transaction(:immediate) do
        db.execute("INSERT OR IGNORE INTO inbox(id) VALUES(?)", [id])
        if db.changes == 1
          db.execute("INSERT INTO orders(id,payload,attempt) VALUES(?,?,?)", [id, message["payload"].to_s, attempts])
          applied = true
        end
      end
      info["applied"] = applied
      info["duplicate_skipped"] = !applied
      info["db_committed"] = true

      if mode == "crash_before_ack"
        info["crashed_before_ack"] = true
        info["ok"] = false
        File.write(result_path, JSON.generate(info))
        puts JSON.generate(info)
        $stdout.flush
        exit! 85
      end

      begin
        db.close
      rescue StandardError
        nil
      end
      ack = rpc(port, { "cmd" => "ACK", "id" => id })
      info["ack"] = ack
      info["ok"] = ack["ok"] == true
      File.write(result_path, JSON.generate(info))
      puts JSON.generate(info)
      exit(ack["ok"] ? 0 : 5)
    RUBY

    class Runner
      attr_reader :scenario, :message_id, :max_retries, :lease_ms, :payload

      def initialize(spec)
        raise ArgumentError, "scenario spec must be a JSON object" unless Hash === spec
        key = %w[scenario protocol kind].find { |name| spec.key?(name) }
        raise ArgumentError, "missing scenario" unless key
        @spec = spec
        @scenario = spec.fetch(key).to_s
        raise ArgumentError, "unsupported scenario: #{@scenario}" unless SCENARIOS.include?(@scenario)

        @message_id = read_integer(spec, %w[message_id id], 1, min: 0)
        @max_retries = read_integer(spec, %w[max_retries maxRetries], 2, min: 1, max: 64)
        @lease_ms = read_integer(spec, %w[lease_ms leaseMs], 120, min: 1, max: 60_000)
        if @scenario == "broker_crash_redelivery_effectively_once" && @max_retries < 2
          raise ArgumentError, "max_retries must be at least 2 for redelivery scenario"
        end
        @payload = spec.key?("payload") ? spec.fetch("payload").to_s : "order-#{@message_id}"
        @brokers = []
        @script_seq = 0
      end

      def run(dir)
        FileUtils.mkdir_p(dir)
        require "sqlite3"
        cleanup(dir)
        body =
          case @scenario
          when "broker_crash_redelivery_effectively_once" then run_effectively_once(dir)
          when "broker_dlq_poison_routing" then run_dlq_poison(dir)
          when "broker_durable_restart_recovery" then run_durable_restart(dir)
          when "volatile_broker_crash_loss" then run_volatile_crash(dir)
          else raise ArgumentError, "unsupported scenario: #{@scenario}"
          end
        report = base_report.merge(body).merge(UNKNOWNS).merge("unknowns" => UNKNOWNS.dup)
        proof = GenAudit.verify(dir, CERT_FILENAME, lean(report))
        report["certificate"] = proof
        if proof["status"] != "proved"
          report["model_status"] = report["status"]
          report["status"] = proof["status"] == "blocked" ? "blocked" : "unknown"
          report["checked"] = false if report.key?("checked")
          report["refuted"] = false if report.key?("refuted")
          report["counterexample"] = false if report.key?("counterexample")
        end
        report.merge(UNKNOWNS).merge("unknowns" => UNKNOWNS.dup)
      rescue LoadError => e
        base_report.merge("status" => "blocked", "reason" => e.message)
      rescue StandardError => e
        base_report.merge("status" => "unknown", "reason" => "#{e.class}: #{e.message}")
      ensure
        cleanup_processes
      end

      def lean(report)
        raise ArgumentError, "report must be an object" unless Hash === report
        body =
          case @scenario
          when "broker_crash_redelivery_effectively_once" then lean_effectively_once(report)
          when "broker_dlq_poison_routing" then lean_dlq_poison(report)
          when "broker_durable_restart_recovery" then lean_durable_restart(report)
          when "volatile_broker_crash_loss" then lean_volatile_crash(report)
          else raise ArgumentError, "unsupported scenario: #{@scenario}"
          end
        "#{base_lean}\n\nopen OpenBrokerSync\n\n#{body}"
      end

      private

      def read_integer(spec, keys, default, min: nil, max: nil)
        key = keys.find { |name| spec.key?(name) }
        value = key ? spec.fetch(key) : default
        raise ArgumentError, "#{keys.first} must be an integer" unless Integer === value
        raise ArgumentError, "#{keys.first} out of range" if min && value < min
        raise ArgumentError, "#{keys.first} out of range" if max && value > max
        value
      end

      def base_report
        {
          "scenario" => @scenario,
          "protocol" => @scenario,
          "kind" => @scenario,
          "message_id" => @message_id,
          "max_retries" => @max_retries,
          "lease_ms" => @lease_ms,
          "wire_commands" => WIRE_COMMANDS,
          "certificate_file" => CERT_FILENAME,
          "broker_db" => BROKER_DB_NAME
        }.merge(UNKNOWNS).merge("unknowns" => UNKNOWNS.dup)
      end

      def base_lean
        @base_lean ||= File.read(
          File.expand_path("../../Rails/OpenBrokerSync.lean", __dir__),
          encoding: "UTF-8"
        )
      end

      def cleanup(dir)
        prefixes = %w[
          broker_queue.sqlite3 broker_durable_server.rb broker_volatile_server.rb
          publisher_child.rb consumer_child.rb consumer_inbox.sqlite3
          port_ broker_ result_ crash_trigger
        ]
        Dir.glob(File.join(dir, "*")).each do |path|
          next unless File.file?(path)
          base = File.basename(path)
          next unless prefixes.any? { |prefix| base.start_with?(prefix) }
          File.delete(path)
        rescue StandardError
          nil
        end
      end

      def cleanup_processes
        @brokers.each do |broker|
          next if broker[:reaped]
          begin
            Process.kill("KILL", broker[:pid])
          rescue StandardError
            nil
          end
          begin
            Process.waitpid(broker[:pid])
          rescue StandardError
            nil
          end
          broker[:reaped] = true
        end
      rescue StandardError
        nil
      end

      def monotonic
        Process.clock_gettime(Process::CLOCK_MONOTONIC)
      end

      def write_scripts(dir)
        durable = File.join(dir, "broker_durable_server.rb")
        volatile = File.join(dir, "broker_volatile_server.rb")
        publisher = File.join(dir, "publisher_child.rb")
        consumer = File.join(dir, "consumer_child.rb")
        File.binwrite(durable, BROKER_DURABLE_SCRIPT)
        File.binwrite(volatile, BROKER_VOLATILE_SCRIPT)
        File.binwrite(publisher, PUBLISHER_SCRIPT)
        File.binwrite(consumer, CONSUMER_SCRIPT)
        {
          durable: durable, volatile: volatile,
          publisher: publisher, consumer: consumer
        }
      end

      def next_seq
        @script_seq += 1
        @script_seq
      end

      def start_broker(dir, kind, trigger_file = nil)
        scripts = @scripts ||= write_scripts(dir)
        seq = next_seq
        port_file = File.join(dir, "port_#{kind}_#{seq}.txt")
        File.delete(port_file) if File.file?(port_file)
        log_path = File.join(dir, "broker_#{kind}_#{seq}.log")
        db_path = File.join(dir, BROKER_DB_NAME)
        if kind == "durable"
          script = scripts.fetch(:durable)
          args = [kind, db_path, port_file, @max_retries.to_s]
        else
          script = scripts.fetch(:volatile)
          args = [kind, port_file, @max_retries.to_s]
          args << trigger_file.to_s if trigger_file
        end
        log = File.open(log_path, "w")
        pid = Process.spawn(RbConfig.ruby, script, *args, out: log, err: log)
        log.close
        broker = {
          pid: pid, kind: kind, db_path: db_path, port_file: port_file,
          log_path: log_path, script: script, reaped: false, exit_code: nil
        }
        @brokers << broker
        broker[:port] = wait_for_port(port_file, log_path)
        broker
      end

      def wait_for_port(port_file, log_path)
        deadline = monotonic + 8.0
        until monotonic > deadline
          if File.file?(port_file)
            text = File.read(port_file).strip
            return Integer(text) if text.match?(/\A\d+\z/)
          end
          sleep 0.02
        end
        log = File.file?(log_path) ? File.read(log_path) : ""
        raise "broker failed to publish TCP port: #{log}"
      end

      def wait_pid(pid, timeout = 5.0)
        deadline = monotonic + timeout
        until monotonic > deadline
          result = Process.waitpid2(pid, Process::WNOHANG)
          return result[1] if result
          sleep 0.01
        end
        nil
      rescue Errno::ECHILD
        nil
      end

      def stop_broker(broker)
        return broker[:exit_code] if broker[:reaped]
        begin
          rpc(broker.fetch(:port), "SHUTDOWN", {})
        rescue StandardError
          nil
        end
        status = wait_pid(broker.fetch(:pid), 5.0)
        if status.nil?
          begin
            Process.kill("KILL", broker.fetch(:pid))
          rescue StandardError
            nil
          end
          status = wait_pid(broker.fetch(:pid), 2.0)
        end
        broker[:reaped] = true
        broker[:exit_code] = status ? status.exitstatus : nil
      end

      def rpc(port, command, fields = {})
        request = { "cmd" => command }.merge(fields)
        Timeout.timeout(5.0) do
          sock = TCPSocket.new("127.0.0.1", Integer(port))
          begin
            sock.write(JSON.generate(request) + "\n")
            sock.flush
            line = sock.gets
            raise "empty broker response for #{command}" unless line
            JSON.parse(line)
          ensure
            sock.close
          end
        end
      end

      def run_script(script, args)
        out_r, out_w = IO.pipe
        err_r, err_w = IO.pipe
        pid = Process.spawn(RbConfig.ruby, script, *args, out: out_w, err: err_w)
        out_w.close
        err_w.close
        out_thread = Thread.new { out_r.read }
        err_thread = Thread.new { err_r.read }
        _, status = Process.wait2(pid)
        {
          pid: pid,
          exit_code: status.exitstatus || -1,
          stdout: out_thread.value,
          stderr: err_thread.value
        }
      ensure
        [out_r, err_r].each do |io|
          begin
            io&.close
          rescue StandardError
            nil
          end
        end
        [out_w, err_w].each do |io|
          begin
            io&.close unless io&.closed?
          rescue StandardError
            nil
          end
        end
      end

      def read_json(path)
        return nil unless path && File.file?(path)
        JSON.parse(File.read(path))
      rescue JSON::ParserError
        nil
      end

      def consumer_db_summary(path)
        return { "journal_mode" => "missing", "orders" => 0, "inbox" => 0 } unless File.file?(path)
        db = SQLite3::Database.new(path)
        db.busy_timeout = 5000
        {
          "journal_mode" => db.get_first_value("PRAGMA journal_mode").to_s.downcase,
          "orders" => db.get_first_value("SELECT COUNT(*) FROM orders").to_i,
          "inbox" => db.get_first_value("SELECT COUNT(*) FROM inbox").to_i
        }
      rescue SQLite3::Exception => e
        { "journal_mode" => "error", "orders" => 0, "inbox" => 0, "error" => e.message }
      ensure
        begin
          db&.close
        rescue StandardError
          nil
        end
      end

      def broker_conservation?(stats)
        counts = stats["counts"] || {}
        sum = %w[ready in_flight acked dlq].sum { |k| counts.fetch(k, 0).to_i }
        sum == stats["total_published"].to_i
      end

      def publish_message(dir, broker, result_name)
        scripts = @scripts ||= write_scripts(dir)
        result_path = File.join(dir, result_name)
        run = run_script(
          scripts.fetch(:publisher),
          [broker.fetch(:port).to_s, @message_id.to_s, @payload, result_path]
        )
        [run, read_json(result_path)]
      end

      def consume(dir, broker, mode, db_path, result_name)
        scripts = @scripts ||= write_scripts(dir)
        result_path = File.join(dir, result_name)
        run = run_script(
          scripts.fetch(:consumer),
          [broker.fetch(:port).to_s, db_path, mode, @lease_ms.to_s, result_path]
        )
        [run, read_json(result_path)]
      end

      def run_effectively_once(dir)
        broker = start_broker(dir, "durable")
        pub_run, pub_result = publish_message(dir, broker, "result_publisher.json")
        inbox_path = File.join(dir, "consumer_inbox.sqlite3")
        c1_run, c1_result = consume(dir, broker, "crash_before_ack", inbox_path, "result_consumer1.json")
        stats_after_crash = rpc(broker.fetch(:port), "STATS", {})
        expired = expire_until_lease_elapsed(broker.fetch(:port))
        c2_run, c2_result = consume(dir, broker, "normal", inbox_path, "result_consumer2.json")
        final_stats = rpc(broker.fetch(:port), "STATS", {})
        broker_exit = stop_broker(broker)
        db_summary = consumer_db_summary(inbox_path)

        first_attempt = c1_result.is_a?(Hash) ? c1_result.dig("fetch", "message", "attempts") : nil
        second_attempt = c2_result.is_a?(Hash) ? c2_result.dig("fetch", "message", "attempts") : nil
        order_count = db_summary.fetch("orders", 0)
        inbox_count = db_summary.fetch("inbox", 0)
        journal = db_summary.fetch("journal_mode", "unknown")
        total = final_stats["total_published"].to_i
        lost = [total - order_count, 0].max
        conservation = broker_conservation?(final_stats)
        valid =
          pub_run[:exit_code] == 0 && broker_exit == 0 &&
          c1_run[:exit_code] == 85 && c2_run[:exit_code] == 0 &&
          fresh_pid?(pub_run[:pid]) &&
          c1_result.is_a?(Hash) && c1_result["crashed_before_ack"] == true &&
          c1_result["applied"] == true && c1_result["attempts"] == 1 &&
          c2_result.is_a?(Hash) && c2_result["applied"] == false &&
          c2_result["duplicate_skipped"] == true && c2_result["attempts"] == 2 &&
          c2_result.dig("ack", "ok") == true &&
          expired["count"].to_i >= 1 &&
          final_stats["ready"].to_i == 0 && final_stats["in_flight"].to_i == 0 &&
          final_stats["acked"].to_i == 1 && final_stats["dlq"].to_i == 0 &&
          order_count == 1 && inbox_count == 1 && journal == "wal" &&
          conservation && lost.zero? &&
          final_stats["journal_mode"] == "wal"
        {
          "status" => valid ? "checked" : "unknown",
          "checked" => valid,
          "reason" => valid ? "effectively_once_redelivery" : "validation_failed",
          "broker_pid" => broker.fetch(:pid),
          "broker_port" => broker.fetch(:port),
          "tcp_host" => "127.0.0.1",
          "tcp_port" => broker.fetch(:port),
          "broker_exit_code" => broker_exit,
          "broker_durable" => true,
          "broker_sqlite_wal" => final_stats["journal_mode"] == "wal",
          "publisher_pid" => pub_run[:pid],
          "publisher_exit_code" => pub_run[:exit_code],
          "publisher_result" => pub_result,
          "consumer_pids" => [c1_run[:pid], c2_run[:pid]],
          "consumer_exit_codes" => [c1_run[:exit_code], c2_run[:exit_code]],
          "consumer1_pid" => c1_run[:pid],
          "consumer2_pid" => c2_run[:pid],
          "consumer1_exit_code" => c1_run[:exit_code],
          "consumer2_exit_code" => c2_run[:exit_code],
          "child_pids_distinct" => [pub_run[:pid], c1_run[:pid], c2_run[:pid], broker.fetch(:pid)].uniq.length == 4,
          "first_consumer_crashed_before_ack" => c1_run[:exit_code] == 85 && c1_result.is_a?(Hash) && c1_result["crashed_before_ack"] == true,
          "consumer1" => c1_result,
          "consumer2" => c2_result,
          "first_attempt" => first_attempt,
          "second_attempt" => second_attempt,
          "redelivered" => first_attempt == 1 && second_attempt == 2,
          "stats_after_consumer_crash" => stats_after_crash,
          "lease_expired_count" => expired["count"].to_i,
          "lease_expired" => expired["expired"],
          "effects_applied" => order_count,
          "orders_count" => order_count,
          "inbox_count" => inbox_count,
          "duplicate_skipped" => c2_result.is_a?(Hash) && c2_result["duplicate_skipped"] == true,
          "lost" => lost,
          "lost_count" => lost,
          "consumer_db" => "consumer_inbox.sqlite3",
          "consumer_db_journal_mode" => journal,
          "consumer_sqlite_wal" => journal == "wal",
          "broker_stats" => final_stats,
          "final_stats" => final_stats,
          "stats" => final_stats,
          "counts" => final_stats["counts"],
          "total_published" => total,
          "conservation" => conservation,
          "lean_theorem" => "broker_plus_inbox_effectively_once"
        }
      end

      def expire_until_lease_elapsed(port)
        deadline = monotonic + 4.0
        last = { "count" => 0, "expired" => [] }
        loop do
          last = rpc(port, "EXPIRE_LEASES", {})
          return last if last["count"].to_i.positive?
          return last if monotonic > deadline
          sleep 0.05
        end
      end

      def run_dlq_poison(dir)
        broker = start_broker(dir, "durable")
        pub_run, pub_result = publish_message(dir, broker, "result_publisher.json")
        inbox_path = File.join(dir, "consumer_inbox.sqlite3")
        nacks = []
        @max_retries.times do |index|
          run, result = consume(dir, broker, "nack", inbox_path, "result_nack_#{index + 1}.json")
          nacks << { run: run, result: result }
        end
        final_stats = rpc(broker.fetch(:port), "STATS", {})
        post_fetch = rpc(broker.fetch(:port), "FETCH", { "lease_ms" => @lease_ms })
        broker_exit = stop_broker(broker)
        attempts_seen = nacks.map { |row| row[:result].is_a?(Hash) ? row[:result]["attempts"] : nil }
        states_seen = nacks.map { |row| row[:result].is_a?(Hash) ? row[:result].dig("nack", "state") : nil }
        expected_states = Array.new(@max_retries - 1, "ready") + ["dlq"]
        conservation = broker_conservation?(final_stats)
        sum = final_stats["counts"].values.sum.to_i
        valid =
          pub_run[:exit_code] == 0 && broker_exit == 0 &&
          nacks.all? { |row| row[:run][:exit_code] == 0 } &&
          attempts_seen == (1..@max_retries).to_a &&
          states_seen == expected_states &&
          final_stats["ready"].to_i == 0 &&
          final_stats["in_flight"].to_i == 0 &&
          final_stats["acked"].to_i == 0 &&
          final_stats["dlq"].to_i == 1 &&
          final_stats["total_published"].to_i == 1 &&
          final_stats["dlq_ids"] == [@message_id] &&
          conservation && sum == 1 &&
          post_fetch["message"].nil? &&
          final_stats["journal_mode"] == "wal"
        {
          "status" => valid ? "checked" : "unknown",
          "checked" => valid,
          "reason" => valid ? "dlq_poison_routed" : "validation_failed",
          "broker_pid" => broker.fetch(:pid),
          "broker_port" => broker.fetch(:port),
          "tcp_host" => "127.0.0.1",
          "tcp_port" => broker.fetch(:port),
          "broker_exit_code" => broker_exit,
          "broker_durable" => true,
          "broker_sqlite_wal" => final_stats["journal_mode"] == "wal",
          "publisher_pid" => pub_run[:pid],
          "publisher_exit_code" => pub_run[:exit_code],
          "publisher_result" => pub_result,
          "consumer_pids" => nacks.map { |row| row[:run][:pid] },
          "consumer_exit_codes" => nacks.map { |row| row[:run][:exit_code] },
          "nack_results" => nacks.map { |row| row[:result] },
          "attempts" => @max_retries,
          "attempts_seen" => attempts_seen,
          "states_seen" => states_seen,
          "expected_states" => expected_states,
          "post_fetch_empty" => post_fetch["message"].nil?,
          "post_fetch" => post_fetch,
          "ready" => final_stats["ready"].to_i,
          "in_flight" => final_stats["in_flight"].to_i,
          "acked" => final_stats["acked"].to_i,
          "dlq" => final_stats["dlq"].to_i,
          "dlq_count" => final_stats["dlq"].to_i,
          "dlq_ids" => final_stats["dlq_ids"],
          "counts" => final_stats["counts"],
          "total_published" => final_stats["total_published"].to_i,
          "conservation_sum" => sum,
          "conservation" => conservation,
          "broker_stats" => final_stats,
          "final_stats" => final_stats,
          "stats" => final_stats,
          "lean_theorem" => "broker_max_retries_routes_to_dlq"
        }
      end

      def run_durable_restart(dir)
        broker1 = start_broker(dir, "durable")
        pub_run, pub_result = publish_message(dir, broker1, "result_publisher.json")
        pre_stats = rpc(broker1.fetch(:port), "STATS", {})
        db_path = broker1.fetch(:db_path)
        wal_present_before = File.file?("#{db_path}-wal")
        exit1 = stop_broker(broker1)
        direct_rows =
          if File.file?(db_path)
            db = SQLite3::Database.new(db_path)
            db.busy_timeout = 5000
            journal = db.get_first_value("PRAGMA journal_mode").to_s.downcase
            rows = db.get_first_value("SELECT COUNT(*) FROM messages WHERE state='ready'").to_i
            db.close
            { "journal_mode" => journal, "ready_rows" => rows }
          else
            { "journal_mode" => "missing", "ready_rows" => 0 }
          end

        broker2 = start_broker(dir, "durable")
        post_stats = rpc(broker2.fetch(:port), "STATS", {})
        inbox_path = File.join(dir, "consumer_inbox.sqlite3")
        consumer_run, consumer_result = consume(dir, broker2, "normal", inbox_path, "result_consumer.json")
        final_stats = rpc(broker2.fetch(:port), "STATS", {})
        exit2 = stop_broker(broker2)
        consumer_db = consumer_db_summary(inbox_path)
        conservation = broker_conservation?(final_stats)
        preserved =
          pre_stats["ready"].to_i == 1 && post_stats["ready"].to_i == 1 &&
          post_stats["total_published"].to_i == 1 &&
          pre_stats["total_published"].to_i == post_stats["total_published"].to_i
        consumed =
          consumer_run[:exit_code] == 0 &&
          consumer_result.is_a?(Hash) && consumer_result["applied"] == true &&
          consumer_result["attempts"] == 1 &&
          final_stats["acked"].to_i == 1 && final_stats["ready"].to_i == 0
        valid =
          pub_run[:exit_code] == 0 && exit1 == 0 && exit2 == 0 &&
          preserved && consumed &&
          direct_rows["journal_mode"] == "wal" && direct_rows["ready_rows"] == 1 &&
          pre_stats["journal_mode"] == "wal" && post_stats["journal_mode"] == "wal" &&
          final_stats["journal_mode"] == "wal" &&
          wal_present_before &&
          consumer_db["orders"] == 1 && consumer_db["inbox"] == 1 &&
          consumer_db["journal_mode"] == "wal" &&
          conservation
        {
          "status" => valid ? "checked" : "unknown",
          "checked" => valid,
          "reason" => valid ? "durable_restart_recovered" : "validation_failed",
          "broker_pids" => [broker1.fetch(:pid), broker2.fetch(:pid)],
          "broker_pid" => broker1.fetch(:pid),
          "restart_broker_pid" => broker2.fetch(:pid),
          "broker_ports" => [broker1.fetch(:port), broker2.fetch(:port)],
          "tcp_host" => "127.0.0.1",
          "tcp_port" => broker2.fetch(:port),
          "broker_exit_codes" => [exit1, exit2],
          "broker_durable" => true,
          "broker_db" => BROKER_DB_NAME,
          "broker_db_exists" => File.file?(db_path),
          "sqlite_wal" => wal_present_before && direct_rows["journal_mode"] == "wal",
          "wal_file_present" => wal_present_before,
          "direct_db_after_shutdown" => direct_rows,
          "publisher_pid" => pub_run[:pid],
          "publisher_exit_code" => pub_run[:exit_code],
          "publisher_result" => pub_result,
          "consumer_pid" => consumer_run[:pid],
          "consumer_exit_code" => consumer_run[:exit_code],
          "consumer_result" => consumer_result,
          "consumer_db" => "consumer_inbox.sqlite3",
          "consumer_orders_count" => consumer_db["orders"],
          "consumer_inbox_count" => consumer_db["inbox"],
          "consumer_sqlite_wal" => consumer_db["journal_mode"] == "wal",
          "pre_restart_stats" => pre_stats,
          "post_restart_stats" => post_stats,
          "final_stats" => final_stats,
          "stats" => final_stats,
          "queued_before_restart" => pre_stats["ready"].to_i,
          "queued_after_restart" => post_stats["ready"].to_i,
          "preserved" => preserved,
          "consumed_after_restart" => consumed,
          "total_published" => final_stats["total_published"].to_i,
          "conservation" => conservation,
          "lean_theorem" => "durable_crash_preserves"
        }
      end

      def run_volatile_crash(dir)
        trigger1 = File.join(dir, "crash_trigger_volatile.txt")
        File.delete(trigger1) if File.file?(trigger1)
        broker1 = start_broker(dir, "volatile", trigger1)
        pub_run, pub_result = publish_message(dir, broker1, "result_publisher.json")
        pre_stats = rpc(broker1.fetch(:port), "STATS", {})
        File.write(trigger1, "crash")
        crash_status = wait_pid(broker1.fetch(:pid), 5.0)
        if crash_status.nil?
          begin
            Process.kill("KILL", broker1.fetch(:pid))
          rescue StandardError
            nil
          end
          crash_status = wait_pid(broker1.fetch(:pid), 2.0)
        end
        broker1[:reaped] = true
        crash_code = crash_status ? crash_status.exitstatus : nil
        broker1[:exit_code] = crash_code

        trigger2 = File.join(dir, "crash_trigger_second.txt")
        File.delete(trigger2) if File.file?(trigger2)
        broker2 = start_broker(dir, "volatile", trigger2)
        post_stats = rpc(broker2.fetch(:port), "STATS", {})
        post_fetch = rpc(broker2.fetch(:port), "FETCH", { "lease_ms" => @lease_ms })
        exit2 = stop_broker(broker2)
        lost = pre_stats["total_published"].to_i - post_stats["total_published"].to_i
        valid =
          pub_run[:exit_code] == 0 &&
          crash_code == 86 &&
          exit2 == 0 &&
          pre_stats["durable"] == false &&
          pre_stats["ready"].to_i == 1 &&
          pre_stats["total_published"].to_i == 1 &&
          post_stats["ready"].to_i == 0 &&
          post_stats["total_published"].to_i == 0 &&
          post_fetch["message"].nil? &&
          lost == 1 &&
          !File.file?(File.join(dir, BROKER_DB_NAME))
        {
          "status" => valid ? "refuted" : "unknown",
          "checked" => false,
          "refuted" => valid,
          "counterexample" => valid,
          "reason" => valid ? "volatile_broker_crash_loses_message" : "validation_failed",
          "volatile_broker_pid" => broker1.fetch(:pid),
          "volatile_broker_exit_code" => crash_code,
          "broker_pid" => broker1.fetch(:pid),
          "new_broker_pid" => broker2.fetch(:pid),
          "restart_broker_pid" => broker2.fetch(:pid),
          "broker_ports" => [broker1.fetch(:port), broker2.fetch(:port)],
          "tcp_host" => "127.0.0.1",
          "tcp_port" => broker1.fetch(:port),
          "broker_exit_codes" => [crash_code, exit2],
          "volatile_broker_durable" => false,
          "broker_db_absent" => !File.file?(File.join(dir, BROKER_DB_NAME)),
          "sqlite_wal" => false,
          "publisher_pid" => pub_run[:pid],
          "publisher_exit_code" => pub_run[:exit_code],
          "publisher_result" => pub_result,
          "pre_crash_stats" => pre_stats,
          "post_crash_stats" => post_stats,
          "stats" => post_stats,
          "ready_before_crash" => pre_stats["ready"].to_i,
          "ready_after_crash" => post_stats["ready"].to_i,
          "total_before_crash" => pre_stats["total_published"].to_i,
          "total_after_crash" => post_stats["total_published"].to_i,
          "lost" => lost,
          "lost_count" => lost,
          "message_lost" => lost.positive?,
          "post_fetch" => post_fetch,
          "post_fetch_empty" => post_fetch["message"].nil?,
          "lean_theorem" => "broker_crash_without_wal_loses_any"
        }
      end

      def fresh_pid?(pid)
        Integer === pid && pid.positive? && pid != Process.pid
      end

      # ---------- Lean certificate generation ----------

      def lean_effectively_once(report)
        id = report.fetch("message_id")
        max_retries = report.fetch("max_retries")
        counts = report.fetch("stats").fetch("counts")
        effects = report.fetch("effects_applied")
        orders = report.fetch("orders_count")
        inbox = report.fetch("inbox_count")
        first_attempt = report.fetch("first_attempt")
        second_attempt = report.fetch("second_attempt")
        exit1, exit2 = report.fetch("consumer_exit_codes")
        total = report.fetch("total_published")
        <<~LEAN
          def obB0 : Broker := publish #{id} (Broker.empty #{max_retries} true)
          def obM0 : Message := { id := #{id}, attempts := 0 }
          def obF0 : InFlight := { id := #{id}, attempts := 1, lease := 100 }
          def obB1 : Broker := fetch obM0 100 obB0
          def obB2 : Broker := leaseExpire 200 obF0 obB1
          def obC0 : Consumer := { appliedIds := [], effects := 0 }
          def obC1 : Consumer := applyEffect #{id} obC0
          def obC2 : Consumer := applyEffect #{id} obC1
          def obF2 : InFlight := { id := #{id}, attempts := 2, lease := 300 }
          def obB3 : Broker := ack obF2 (fetch { id := #{id}, attempts := 1 } 300 obB2)

          theorem obRedeliveryReady :
              memberB { id := #{id}, attempts := 1 } obB2.ready = true /\\
                obB2.ready.length = 1 /\\ total obB2 = 1 := by decide +kernel

          theorem obRedeliveryGeneral :
              List.Mem { id := #{id}, attempts := 1 } obB2.ready /\\
                total obB2 = total obB0 /\\
                obC2 = obC1 /\\ obC2.effects = 1 /\\
                obC1.effects = 1 /\\
                List.Mem #{id} obC2.appliedIds := by
            have hRed := broker_crash_before_ack_redelivers obB0 obM0 100 200
              (by decide +kernel) (by decide +kernel) (by decide +kernel)
            have hEff := broker_plus_inbox_effectively_once obB0 obC0 obM0 100 200
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            exact ⟨hRed.1, hRed.2, hEff.2.1, hEff.2.2.1, hEff.2.2.2.1, hEff.2.2.2.2⟩

          theorem obAckGeneral :
              List.Mem { id := #{id}, attempts := 2 } obB3.acked /\\
                obB3.ready = [] /\\
                ack obF2 obB3 = obB3 /\\
                total obB3 = total obB2 := by
            exact broker_ack_idempotent_no_requeue
              (fetch { id := #{id}, attempts := 1 } 300 obB2) obF2
              (by decide +kernel) (by decide +kernel)

          theorem obEffectivelyOnceConcrete :
              obC1.effects = 1 /\\ obC2.effects = 1 /\\ obC2 = obC1 /\\
                obC2.appliedIds = [#{id}] /\\
                obB3.acked.length = 1 /\\ obB3.ready.length = 0 /\\
                obB3.dlq.length = 0 /\\ obB3.inFlight.length = 0 := by decide +kernel

          theorem obEffectivelyOnceReport :
              #{effects} = 1 /\\ #{orders} = 1 /\\ #{inbox} = 1 /\\
                #{first_attempt} = 1 /\\ #{second_attempt} = 2 /\\
                #{exit1} = 85 /\\ #{exit2} = 0 /\\
                #{counts.fetch("ready", 0)} = 0 /\\
                #{counts.fetch("in_flight", 0)} = 0 /\\
                #{counts.fetch("acked", 0)} = 1 /\\
                #{counts.fetch("dlq", 0)} = 0 /\\
                #{total} = 1 := by decide +kernel
        LEAN
      end

      def lean_dlq_poison(report)
        id = report.fetch("message_id")
        max_retries = report.fetch("max_retries")
        counts = report.fetch("stats").fetch("counts")
        total = report.fetch("total_published")
        definitions = []
        definitions << "def obD0 : Broker := Broker.empty #{max_retries} true"
        definitions << "def obD1 : Broker := publish #{id} obD0"
        prev = "obD1"
        (1..max_retries).each do |attempt|
          fetch = "fetch { id := #{id}, attempts := #{attempt - 1} } #{attempt * 100} #{prev}"
          if attempt == max_retries
            definitions << "def obDpre : Broker := #{fetch}"
            definitions << "def obDf : InFlight := { id := #{id}, attempts := #{attempt}, lease := #{attempt * 100} }"
            definitions << "def obDfinal : Broker := nack obDf obDpre"
            definitions << "def obDfinalExpired : Broker := leaseExpire #{attempt * 100} obDf obDpre"
          elsif attempt == 1
            definitions << "def obD2 : Broker := nack { id := #{id}, attempts := 1, lease := 100 } (#{fetch})"
            prev = "obD2"
          else
            name = "obD#{attempt + 2}"
            definitions << "def #{name} : Broker := nack { id := #{id}, attempts := #{attempt}, lease := #{attempt * 100} } (#{fetch})"
            prev = name
          end
        end
        steps = ["Step.publish #{id}"]
        (1..max_retries).each do |attempt|
          steps << "Step.fetch { id := #{id}, attempts := #{attempt - 1} } #{attempt * 100}"
          steps << "Step.nack { id := #{id}, attempts := #{attempt}, lease := #{attempt * 100} }"
        end
        <<~LEAN
          #{definitions.join("\n")}
          def obDSteps : List Step := [#{steps.join(", ")}]

          theorem obDlqGeneral :
              obDfinal.dlq.head? = some { id := #{id}, attempts := #{max_retries} } /\\
                obDfinalExpired.dlq.head? = some { id := #{id}, attempts := #{max_retries} } /\\
                obDfinal.ready = obDpre.ready /\\
                obDfinalExpired.ready = obDpre.ready /\\
                total obDfinal = total obDpre /\\
                total obDfinalExpired = total obDpre := by
            exact broker_max_retries_routes_to_dlq obDpre obDf #{max_retries * 100}
              (by decide +kernel) (by decide +kernel) (by decide +kernel)

          theorem obDlqConservation :
              let b := runSteps obDSteps (Broker.empty #{max_retries} true)
              b.ready.length + b.inFlight.length + b.acked.length + b.dlq.length =
                0 + publishedCount obDSteps := by
            exact broker_message_conservation (Broker.empty #{max_retries} true)
              obDSteps 0 (by decide +kernel)

          theorem obDlqConcrete :
              obDfinal.dlq = [{ id := #{id}, attempts := #{max_retries} }] /\\
                obDfinal.ready = [] /\\ obDfinal.inFlight = [] /\\
                obDfinal.acked = [] /\\
                obDfinal.ready.length + obDfinal.inFlight.length +
                  obDfinal.acked.length + obDfinal.dlq.length = 1 /\\
                publishedCount obDSteps = 1 /\\
                runSteps obDSteps (Broker.empty #{max_retries} true) = obDfinal := by
            decide +kernel

          theorem obDlqReport :
              #{counts.fetch("ready", 0)} = 0 /\\
                #{counts.fetch("in_flight", 0)} = 0 /\\
                #{counts.fetch("acked", 0)} = 0 /\\
                #{counts.fetch("dlq", 0)} = 1 /\\
                #{total} = 1 := by decide +kernel
        LEAN
      end

      def lean_durable_restart(report)
        id = report.fetch("message_id")
        max_retries = report.fetch("max_retries")
        before = report.fetch("queued_before_restart")
        after = report.fetch("queued_after_restart")
        final = report.fetch("final_stats")
        <<~LEAN
          def obRB0 : Broker := Broker.empty #{max_retries} true
          def obRB1 : Broker := publish #{id} obRB0
          def obRRecovered : Broker := crashBroker obRB1
          def obRFetched : Broker := fetch { id := #{id}, attempts := 0 } 100 obRRecovered
          def obRAcked : Broker := ack { id := #{id}, attempts := 1, lease := 100 } obRFetched

          theorem obRecoveryGeneral :
              obRRecovered = obRB1 /\\
                total obRRecovered = 1 /\\
                memberB { id := #{id}, attempts := 0 } obRRecovered.ready = true := by
            have h : obRRecovered = obRB1 := durable_crash_preserves obRB1 (by decide +kernel)
            rw [h]
            exact ⟨rfl, by decide +kernel, by decide +kernel⟩

          theorem obRecoveryConcrete :
              obRRecovered.ready = [{ id := #{id}, attempts := 0 }] /\\
                total obRRecovered = 1 /\\
                obRAcked.acked = [{ id := #{id}, attempts := 1 }] /\\
                obRAcked.ready = [] /\\
                obRAcked.inFlight = [] /\\
                total obRAcked = 1 := by decide +kernel

          theorem obRecoveryReport :
              #{before} = 1 /\\ #{after} = 1 /\\
                #{final.fetch("ready")} = 0 /\\
                #{final.fetch("acked")} = 1 /\\
                #{final.fetch("total_published")} = 1 := by decide +kernel
        LEAN
      end

      def lean_volatile_crash(report)
        id = report.fetch("message_id")
        before = report.fetch("ready_before_crash")
        after = report.fetch("ready_after_crash")
        total_before = report.fetch("total_before_crash")
        total_after = report.fetch("total_after_crash")
        crash_code = report.fetch("volatile_broker_exit_code")
        lost = report.fetch("lost_count")
        <<~LEAN
          def obV0 : Broker := volatileBroker
          def obV1 : Broker := publish #{id} obV0
          def obV2 : Broker := crashBroker obV1

          theorem obVolatileGeneral :
              obV0.walDurable = false /\\
                List.Mem { id := #{id}, attempts := 0 } obV1.ready /\\
                total obV1 = 1 /\\
                obV2.ready = [] /\\ total obV2 = 0 := by
            exact broker_crash_without_wal_loses_any #{id}

          theorem obVolatileConcrete :
              obV0.walDurable = false /\\
                obV1.ready.length = 1 /\\
                obV2.ready.length = 0 /\\
                total obV1 = 1 /\\ total obV2 = 0 /\\
                obV2.inFlight = [] /\\ obV2.acked = [] /\\ obV2.dlq = [] := by
            decide +kernel

          theorem obVolatileReport :
              #{before} = 1 /\\ #{after} = 0 /\\
                #{total_before} = 1 /\\ #{total_after} = 0 /\\
                #{crash_code} = 86 /\\ #{lost} = 1 := by decide +kernel
        LEAN
      end
    end

    def self.new(spec)
      Runner.new(spec)
    end

    def self.run(spec, dir)
      Runner.new(spec).run(dir)
    end
  end
end
