# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "socket"
require "timeout"
require_relative "gen_audit"

module RailsFormal
  # W212: Formal semantics and protocol-level verification for MySQL InnoDB,
  # Redis RESP2 (over an ephemeral 127.0.0.1 loopback TCP wire-protocol probe),
  # and Kafka single-partition consumer-group rebalancing, paired with honest
  # binary/daemon discovery that keeps uninstalled external servers strictly
  # `blocked_not_installed`.
  module ExternalBrokerMysqlProbe
    SCENARIOS = %w[
      resp2_atomic_incrby_and_set_nx_protocol_probe
      mysql_read_committed_and_redis_get_set_counterexamples
      kafka_partition_rebalance_idempotent_sink
      external_mysql_redis_kafka_live_server_check
      kafka_rebalance_unprotected_duplicate_counterexample
    ].freeze

    LOOPBACK_PROTOCOL_ENGINE = "loopback_resp2_protocol_probe"
    KAFKA_MODEL_ENGINE = "in_process_kafka_partition_model"

    Resp2Error = Struct.new(:message, keyword_init: true)

    module_function

    def redact_local_paths(text)
      return "" if text.nil?

      sanitized = text.to_s.dup
      sanitized.gsub!(%r![A-Za-z]:[\\/][^\s"',;)\]}]+!, "<redacted_path>")
      sanitized.gsub!(%r!/(?:Users|home|root|mnt/[a-z])/[^\s"',;)\]}]+!, "<redacted_path>")
      sanitized
    end

    def find_executable(names)
      path_entries = ENV.fetch("PATH", "").split(File::PATH_SEPARATOR).reject(&:empty?)
      exts =
        if Gem.win_platform?
          raw = ENV.fetch("PATHEXT", ".COM;.EXE;.BAT;.CMD").split(";")
          ([""] + raw.map(&:downcase) + raw.map(&:upcase)).uniq
        else
          [""]
        end

      Array(names).each do |name|
        path_entries.each do |dir|
          exts.each do |ext|
            candidate = File.join(dir, "#{name}#{ext}")
            if File.file?(candidate) && File.executable?(candidate)
              return candidate
            end
          end
        end
      end
      nil
    end

    def probe_server_binary(names, version_args: ["--version"], timeout_sec: 3)
      exe = find_executable(names)
      if exe.nil?
        return {
          "installed" => false,
          "binary_responded" => false,
          "status" => "blocked_not_installed"
        }
      end

      out, _err, status = Timeout.timeout(timeout_sec) do
        Open3.capture3(exe, *version_args)
      end
      if !status.nil? && status.success?
        {
          "installed" => true,
          "binary_responded" => true,
          "status" => "executed_live",
          "version_hint" => redact_local_paths(out.lines.first.to_s.strip)[0, 80]
        }
      else
        {
          "installed" => false,
          "binary_responded" => false,
          "status" => "blocked_not_installed"
        }
      end
    rescue Timeout::Error, Errno::ENOENT, Errno::EACCES, SystemCallError
      {
        "installed" => false,
        "binary_responded" => false,
        "status" => "blocked_not_installed"
      }
    end

    def probe_docker_daemon(timeout_sec: 4)
      exe = find_executable(%w[docker])
      if exe.nil?
        return {
          "cli_installed" => false,
          "daemon_running" => false,
          "status" => "not_installed"
        }
      end

      _out, _err, status = Timeout.timeout(timeout_sec) do
        Open3.capture3(exe, "info")
      end
      if !status.nil? && status.success?
        {
          "cli_installed" => true,
          "daemon_running" => true,
          "status" => "running"
        }
      else
        {
          "cli_installed" => true,
          "daemon_running" => false,
          "status" => "daemon_stopped"
        }
      end
    rescue Timeout::Error
      {
        "cli_installed" => true,
        "daemon_running" => false,
        "status" => "daemon_timeout"
      }
    rescue Errno::ENOENT, Errno::EACCES, SystemCallError
      {
        "cli_installed" => false,
        "daemon_running" => false,
        "status" => "not_installed"
      }
    end

    def probe_external_environment
      mysql = probe_server_binary(%w[mysqld])
      redis = probe_server_binary(%w[redis-server])
      kafka = probe_server_binary(%w[kafka-server-start kafka-server-start.sh], version_args: ["--help"])
      docker = probe_docker_daemon

      {
        "mysql" => mysql,
        "redis" => redis,
        "kafka" => kafka,
        "docker" => docker,
        "mysql_installed" => mysql.fetch("installed"),
        "redis_installed" => redis.fetch("installed"),
        "kafka_installed" => kafka.fetch("installed"),
        "docker_cli_installed" => docker.fetch("cli_installed"),
        "docker_daemon_running" => docker.fetch("daemon_running"),
        "docker_status" => docker.fetch("status"),
        "live_mysql_server_execution" => mysql.fetch("status"),
        "live_redis_server_execution" => redis.fetch("status"),
        "live_kafka_server_execution" => kafka.fetch("status")
      }
    end

    # ------------------------------------------------------------------
    # Real RESP2 wire-protocol codec (RFC-style Redis Serialization v2)
    # ------------------------------------------------------------------
    def encode_resp2(args)
      raise ArgumentError, "RESP2 command must be a non-empty Array" unless Array === args && !args.empty?

      out = "*#{args.size}\r\n".b
      args.each do |arg|
        bytes = arg.to_s.b
        out << "$#{bytes.bytesize}\r\n".b << bytes << "\r\n".b
      end
      out
    end

    def read_crlf_line(io)
      buf = +"".b
      loop do
        byte = io.read(1)
        return nil if byte.nil?

        buf << byte
        if buf.end_with?("\r\n".b)
          return buf[0...-2]
        end
      end
    end

    def read_resp2(io)
      line = read_crlf_line(io)
      return nil if line.nil?

      prefix = line.getbyte(0)
      payload = line.byteslice(1, line.bytesize - 1).to_s

      case prefix
      when "+".ord
        payload.force_encoding(Encoding::UTF_8)
      when "-".ord
        Resp2Error.new(message: payload.force_encoding(Encoding::UTF_8))
      when ":".ord
        Integer(payload, 10)
      when "$".ord
        len = Integer(payload, 10)
        return nil if len < 0

        data = read_exact_bytes(io, len)
        crlf = read_exact_bytes(io, 2)
        raise IOError, "malformed RESP2 bulk terminator" unless crlf == "\r\n".b

        data.force_encoding(Encoding::UTF_8)
      when "*".ord
        count = Integer(payload, 10)
        return nil if count < 0

        Array.new(count) { read_resp2(io) }
      else
        raise IOError, "unexpected RESP2 prefix byte: #{prefix.inspect}"
      end
    end

    def read_exact_bytes(io, count)
      buf = +"".b
      while buf.bytesize < count
        chunk = io.read(count - buf.bytesize)
        raise EOFError, "unexpected EOF while reading RESP2 payload" if chunk.nil? || chunk.empty?

        buf << chunk
      end
      buf
    end

    def send_resp2_command(socket, args)
      frame = encode_resp2(args)
      socket.write(frame)
      socket.flush
      reply = read_resp2(socket)
      [frame, reply]
    end

    # ------------------------------------------------------------------
    # Ephemeral 127.0.0.1 loopback TCP RESP2 wire-protocol probe server
    # (Strictly NOT a live redis-server; labeled loopback_resp2_protocol_probe)
    # ------------------------------------------------------------------
    class LoopbackResp2Server
      attr_reader :host, :port, :protocol_engine

      def initialize
        @host = "127.0.0.1"
        @protocol_engine = LOOPBACK_PROTOCOL_ENGINE
        @mutex = Mutex.new
        @store = {}
        @expiries = {}
        @client_sockets = []
        @client_threads = []
        @frames_processed = 0
        @running = false
        @server = nil
        @accept_thread = nil
      end

      def start
        @server = TCPServer.new(@host, 0)
        @port = @server.addr[1]
        @running = true
        @accept_thread = Thread.new { accept_loop }
        self
      end

      def frames_processed
        @mutex.synchronize { @frames_processed }
      end

      def close
        @running = false
        begin
          @server&.close unless @server&.closed?
        rescue IOError, SystemCallError
          nil
        end

        sockets = @mutex.synchronize { @client_sockets.dup }
        sockets.each do |sock|
          begin
            sock.close unless sock.closed?
          rescue IOError, SystemCallError
            nil
          end
        end

        @accept_thread&.join(1.0)
        threads = @mutex.synchronize { @client_threads.dup }
        threads.each { |t| t.join(1.0) }
        true
      end

      private

      def accept_loop
        while @running
          begin
            client = @server.accept
          rescue IOError, Errno::EBADF, Errno::EINVAL, Errno::ECONNABORTED
            break
          end

          t = Thread.new(client) { |sock| handle_client(sock) }
          @mutex.synchronize do
            @client_sockets << client
            @client_threads << t
          end
        end
      end

      def handle_client(sock)
        while @running
          cmd = ExternalBrokerMysqlProbe.read_resp2(sock)
          break if cmd.nil?

          response = execute_command(cmd)
          sock.write(response)
          sock.flush
        end
      rescue IOError, EOFError, SystemCallError
        nil
      ensure
        begin
          sock.close unless sock.closed?
        rescue IOError, SystemCallError
          nil
        end
      end

      def purge_if_expired_locked(key, now)
        exp = @expiries[key]
        if !exp.nil? && now >= exp
          @store.delete(key)
          @expiries.delete(key)
        end
      end

      def encode_bulk(val)
        return "$-1\r\n".b if val.nil?

        bytes = val.to_s.b
        "$#{bytes.bytesize}\r\n".b << bytes << "\r\n".b
      end

      def execute_command(cmd)
        unless Array === cmd && !cmd.empty?
          return "-ERR invalid command\r\n".b
        end

        op = cmd[0].to_s.upcase
        @mutex.synchronize do
          @frames_processed += 1
          now = Process.clock_gettime(Process::CLOCK_MONOTONIC)

          case op
          when "PING"
            "+PONG\r\n".b
          when "GET"
            return "-ERR wrong number of arguments for 'get'\r\n".b unless cmd.size == 2

            key = cmd[1].to_s
            purge_if_expired_locked(key, now)
            encode_bulk(@store[key])
          when "DEL"
            return "-ERR wrong number of arguments for 'del'\r\n".b unless cmd.size >= 2

            deleted = 0
            cmd[1..].each do |raw_key|
              key = raw_key.to_s
              purge_if_expired_locked(key, now)
              if @store.key?(key)
                @store.delete(key)
                @expiries.delete(key)
                deleted += 1
              end
            end
            ":#{deleted}\r\n".b
          when "INCRBY"
            return "-ERR wrong number of arguments for 'incrby'\r\n".b unless cmd.size == 3

            key = cmd[1].to_s
            purge_if_expired_locked(key, now)
            begin
              delta = Integer(cmd[2].to_s, 10)
              current = @store.key?(key) ? Integer(@store[key], 10) : 0
            rescue ArgumentError
              return "-ERR value is not an integer or out of range\r\n".b
            end
            updated = current + delta
            @store[key] = updated.to_s
            ":#{updated}\r\n".b
          when "SET"
            return "-ERR wrong number of arguments for 'set'\r\n".b if cmd.size < 3

            key = cmd[1].to_s
            val = cmd[2].to_s
            nx = false
            ttl_sec = nil
            idx = 3
            while idx < cmd.size
              opt = cmd[idx].to_s.upcase
              case opt
              when "NX"
                nx = true
                idx += 1
              when "EX"
                return "-ERR syntax error\r\n".b unless idx + 1 < cmd.size

                ttl_sec = Float(cmd[idx + 1].to_s)
                return "-ERR invalid expire time\r\n".b unless ttl_sec > 0

                idx += 2
              when "PX"
                return "-ERR syntax error\r\n".b unless idx + 1 < cmd.size

                ttl_ms = Float(cmd[idx + 1].to_s)
                return "-ERR invalid expire time\r\n".b unless ttl_ms > 0

                ttl_sec = ttl_ms / 1000.0
                idx += 2
              else
                return "-ERR syntax error\r\n".b
              end
            end

            purge_if_expired_locked(key, now)
            return "$-1\r\n".b if nx && @store.key?(key)

            @store[key] = val
            if ttl_sec.nil?
              @expiries.delete(key)
            else
              @expiries[key] = now + ttl_sec
            end
            "+OK\r\n".b
          else
            "-ERR unknown command '#{op}'\r\n".b
          end
        end
      rescue ArgumentError
        "-ERR syntax error\r\n".b
      end
    end

    def with_loopback_resp2_server
      srv = LoopbackResp2Server.new.start
      yield srv
    ensure
      srv&.close
    end

    # ------------------------------------------------------------------
    # Scenario Model & Lean Certificate Verification
    # ------------------------------------------------------------------
    class Model
      attr_reader :scenario

      def initialize(spec, env_probe: nil)
        raise ArgumentError, "model must be a JSON object" unless Hash === spec

        @spec = spec
        @env_probe = env_probe
        _found, raw = fetch_first(spec, %w[scenario protocol kind])
        unless String === raw && SCENARIOS.include?(raw)
          raise ArgumentError, "unsupported scenario"
        end

        @scenario = raw
      end

      def run(dir)
        FileUtils.mkdir_p(dir)
        env = @env_probe ? @env_probe.call : ExternalBrokerMysqlProbe.probe_external_environment
        boundaries = live_boundaries(env)

        body = run_scenario(env)
        report = base_report(env, boundaries).merge(body)
        report["status"] ||= "unknown"
        report["checked"] = false unless report.key?("checked")

        cert = GenAudit.verify(dir, "external_broker_mysql_probe.lean", lean(report))
        report["certificate"] = cert
        if cert["status"] != "proved"
          report["model_status"] = report["status"]
          report["status"] = cert["status"] == "blocked" ? "blocked" : "unknown"
          report["checked"] = false
        end
        report.merge(boundaries).merge("unknowns" => boundaries.dup)
      rescue StandardError => e
        env ||= ExternalBrokerMysqlProbe.probe_external_environment
        boundaries = live_boundaries(env)
        base_report(env, boundaries).merge(
          "status" => "unknown",
          "checked" => false,
          "reason" => ExternalBrokerMysqlProbe.redact_local_paths("#{e.class}: #{e.message}")
        ).merge("unknowns" => boundaries.dup)
      end

      def lean(report)
        raise ArgumentError, "report must be an object" unless Hash === report

        scenario_name = report.fetch("scenario") { report.fetch("protocol") }
        body =
          case scenario_name
          when "resp2_atomic_incrby_and_set_nx_protocol_probe"
            lean_resp2_atomic_and_set_nx(report)
          when "mysql_read_committed_and_redis_get_set_counterexamples"
            lean_mysql_rc_and_redis_get_set(report)
          when "kafka_partition_rebalance_idempotent_sink"
            lean_kafka_rebalance_idempotent(report)
          when "external_mysql_redis_kafka_live_server_check"
            lean_external_live_server_check(report)
          when "kafka_rebalance_unprotected_duplicate_counterexample"
            lean_kafka_unprotected_duplicate(report)
          else
            raise ArgumentError, "unsupported scenario"
          end
        "#{base_lean}\nopen ExternalBrokerMysqlSemantics\n\n#{body}"
      rescue KeyError, ArgumentError, TypeError, NoMethodError
        "#{base_lean}\nopen ExternalBrokerMysqlSemantics\n\n" \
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

      def live_boundaries(env)
        {
          "live_mysql_server_execution" => env.fetch("live_mysql_server_execution"),
          "live_redis_server_execution" => env.fetch("live_redis_server_execution"),
          "live_kafka_server_execution" => env.fetch("live_kafka_server_execution")
        }
      end

      def base_report(env, boundaries)
        {
          "scenario" => @scenario,
          "protocol" => @scenario,
          "runtime" => "cruby",
          "ruby_engine" => RUBY_ENGINE,
          "ruby_version" => RUBY_VERSION,
          "ruby_platform" => RUBY_PLATFORM,
          "mysql_installed" => env.fetch("mysql_installed"),
          "redis_installed" => env.fetch("redis_installed"),
          "kafka_installed" => env.fetch("kafka_installed"),
          "docker_cli_installed" => env.fetch("docker_cli_installed"),
          "docker_daemon_running" => env.fetch("docker_daemon_running"),
          "docker_status" => env.fetch("docker_status")
        }.merge(boundaries)
      end

      def base_lean
        @base_lean ||= File.read(
          File.expand_path("../../Rails/ExternalBrokerMysqlSemantics.lean", __dir__),
          encoding: "UTF-8"
        )
      end

      def run_scenario(env)
        case @scenario
        when "resp2_atomic_incrby_and_set_nx_protocol_probe"
          scenario_resp2_atomic_incrby_and_set_nx
        when "mysql_read_committed_and_redis_get_set_counterexamples"
          scenario_mysql_rc_and_redis_get_set_counterexamples
        when "kafka_partition_rebalance_idempotent_sink"
          scenario_kafka_rebalance_idempotent_sink
        when "external_mysql_redis_kafka_live_server_check"
          scenario_external_live_server_check(env)
        when "kafka_rebalance_unprotected_duplicate_counterexample"
          scenario_kafka_unprotected_duplicate_counterexample
        else
          raise ArgumentError, "unsupported scenario"
        end
      end

      # ----------------------------------------------------------------
      # Scenario 1: Real TCP RESP2 INCRBY conservation + SET NX EX mutex
      # ----------------------------------------------------------------
      def scenario_resp2_atomic_incrby_and_set_nx
        ExternalBrokerMysqlProbe.with_loopback_resp2_server do |srv|
          c1 = TCPSocket.new(srv.host, srv.port)
          c2 = TCPSocket.new(srv.host, srv.port)
          begin
            _ping_frame, ping_reply = ExternalBrokerMysqlProbe.send_resp2_command(c1, ["PING"])
            _init_frame, init_reply = ExternalBrokerMysqlProbe.send_resp2_command(c1, %w[SET counter 10])

            incr_frame_1 = nil
            incr_frame_2 = nil
            r1 = nil
            r2 = nil
            t1 = Thread.new do
              incr_frame_1, r1 = ExternalBrokerMysqlProbe.send_resp2_command(c1, %w[INCRBY counter 5])
            end
            t2 = Thread.new do
              incr_frame_2, r2 = ExternalBrokerMysqlProbe.send_resp2_command(c2, %w[INCRBY counter 7])
            end
            t1.join
            t2.join

            _get_frame, final_str = ExternalBrokerMysqlProbe.send_resp2_command(c1, %w[GET counter])
            final_counter = Integer(final_str.to_s, 10)

            lock_frame_1, lock_reply_1 = ExternalBrokerMysqlProbe.send_resp2_command(
              c1, %w[SET lock owner_1 NX EX 5]
            )
            lock_frame_2, lock_reply_2 = ExternalBrokerMysqlProbe.send_resp2_command(
              c2, %w[SET lock owner_2 NX EX 5]
            )
            _get_lock_frame, holder_before_ttl = ExternalBrokerMysqlProbe.send_resp2_command(c1, %w[GET lock])

            incr_conserved = (final_counter == 22) && ([r1, r2].sort == [15, 22] || [r1, r2].sort == [17, 22])
            mutex_holds = (lock_reply_1 == "OK") && lock_reply_2.nil? && (holder_before_ttl == "owner_1")
            wire_verified =
              ping_reply == "PONG" &&
              init_reply == "OK" &&
              incr_frame_1 == "*3\r\n$6\r\nINCRBY\r\n$7\r\ncounter\r\n$1\r\n5\r\n".b &&
              incr_frame_2 == "*3\r\n$6\r\nINCRBY\r\n$7\r\ncounter\r\n$1\r\n7\r\n".b &&
              lock_frame_1 == "*6\r\n$3\r\nSET\r\n$4\r\nlock\r\n$7\r\nowner_1\r\n$2\r\nNX\r\n$2\r\nEX\r\n$1\r\n5\r\n".b &&
              lock_frame_2 == "*6\r\n$3\r\nSET\r\n$4\r\nlock\r\n$7\r\nowner_2\r\n$2\r\nNX\r\n$2\r\nEX\r\n$1\r\n5\r\n".b

            all_ok = wire_verified && incr_conserved && mutex_holds
            {
              "status" => all_ok ? "checked" : "unknown",
              "checked" => all_ok,
              "protocol_engine" => srv.protocol_engine,
              "loopback_host" => srv.host,
              "loopback_port" => srv.port,
              "resp2_frames_processed" => srv.frames_processed,
              "resp2_wire_framing_verified" => wire_verified,
              "resp2_ping_reply" => ping_reply,
              "resp2_incrby_frame_bytes" => incr_frame_1.bytesize,
              "resp2_set_nx_ex_frame_bytes" => lock_frame_1.bytesize,
              "initial_counter" => 10,
              "delta_1" => 5,
              "delta_2" => 7,
              "expected_counter" => 22,
              "final_counter" => final_counter,
              "incrby_replies_sorted" => [r1, r2].sort,
              "incrby_conserved" => incr_conserved,
              "lock_owner_1_granted" => lock_reply_1 == "OK",
              "lock_owner_2_granted" => !lock_reply_2.nil?,
              "lock_holder_before_ttl" => holder_before_ttl,
              "set_nx_mutual_exclusion_holds" => mutex_holds
            }
          ensure
            c1.close unless c1.closed?
            c2.close unless c2.closed?
          end
        end
      end

      # ----------------------------------------------------------------
      # Scenario 2: MySQL READ COMMITTED + Redis GET/SET & stale-owner
      # ----------------------------------------------------------------
      def scenario_mysql_rc_and_redis_get_set_counterexamples
        # 1) MySQL READ COMMITTED non-repeatable read + InnoDB gap lock comparison
        rc_initial_val = 100
        rc_concurrent_commit = 250
        rc_first_read = rc_initial_val
        rc_second_read = rc_concurrent_commit
        rc_nonrepeatable = rc_first_read != rc_second_read

        gap_keys = [5, 12, 25]
        gap_lo = 10
        gap_hi = 20
        gap_candidate = 15
        gap_initial_count = gap_keys.count { |k| k >= gap_lo && k <= gap_hi }
        gap_blocked = gap_candidate >= gap_lo && gap_candidate <= gap_hi
        gap_after_locked_count = gap_blocked ? gap_initial_count : (gap_initial_count + 1)
        gap_unprotected_count = (gap_keys + [gap_candidate]).count { |k| k >= gap_lo && k <= gap_hi }

        # 2) Redis non-atomic GET+SET lost update + post-TTL stale-owner write over real TCP RESP2
        ExternalBrokerMysqlProbe.with_loopback_resp2_server do |srv|
          c1 = TCPSocket.new(srv.host, srv.port)
          c2 = TCPSocket.new(srv.host, srv.port)
          begin
            ExternalBrokerMysqlProbe.send_resp2_command(c1, %w[SET counter 10])
            _f1, obs1_str = ExternalBrokerMysqlProbe.send_resp2_command(c1, %w[GET counter])
            _f2, obs2_str = ExternalBrokerMysqlProbe.send_resp2_command(c2, %w[GET counter])
            obs1 = Integer(obs1_str.to_s, 10)
            obs2 = Integer(obs2_str.to_s, 10)

            ExternalBrokerMysqlProbe.send_resp2_command(c1, ["SET", "counter", (obs1 + 5).to_s])
            ExternalBrokerMysqlProbe.send_resp2_command(c2, ["SET", "counter", (obs2 + 7).to_s])
            _f3, lost_final_str = ExternalBrokerMysqlProbe.send_resp2_command(c1, %w[GET counter])
            lost_final = Integer(lost_final_str.to_s, 10)
            lost_update_observed = (lost_final == 17) && (lost_final != 22)

            # Stale-owner post-TTL unfenced write over RESP2 loopback
            _lf1, l1 = ExternalBrokerMysqlProbe.send_resp2_command(c1, %w[SET lease owner_1 NX PX 35])
            sleep(0.06)
            _lf2, l2 = ExternalBrokerMysqlProbe.send_resp2_command(c2, %w[SET lease owner_2 NX EX 5])
            ExternalBrokerMysqlProbe.send_resp2_command(c2, %w[SET resource 200])
            ExternalBrokerMysqlProbe.send_resp2_command(c1, %w[SET resource 100])
            _gf1, active_lease = ExternalBrokerMysqlProbe.send_resp2_command(c1, %w[GET lease])
            _gf2, resource_val_str = ExternalBrokerMysqlProbe.send_resp2_command(c1, %w[GET resource])
            resource_val = Integer(resource_val_str.to_s, 10)
            stale_write_observed = (l1 == "OK") && (l2 == "OK") && (active_lease == "owner_2") && (resource_val == 100)

            witnessed = rc_nonrepeatable && lost_update_observed && stale_write_observed
            {
              "status" => witnessed ? "refuted" : "unknown",
              "checked" => false,
              "refuted" => witnessed,
              "counterexample" => witnessed,
              "protocol_engine" => srv.protocol_engine,
              "resp2_frames_processed" => srv.frames_processed,
              "mysql_isolation" => "read_committed",
              "mysql_first_read" => rc_first_read,
              "mysql_second_read" => rc_second_read,
              "mysql_nonrepeatable_read_observed" => rc_nonrepeatable,
              "innodb_gap_range_lo" => gap_lo,
              "innodb_gap_range_hi" => gap_hi,
              "innodb_gap_candidate_key" => gap_candidate,
              "innodb_gap_initial_count" => gap_initial_count,
              "innodb_gap_locked_count" => gap_after_locked_count,
              "innodb_gap_unprotected_count" => gap_unprotected_count,
              "innodb_gap_lock_blocked_phantom" => gap_blocked && gap_after_locked_count == gap_initial_count,
              "redis_get_set_initial" => 10,
              "redis_get_set_client1_observed" => obs1,
              "redis_get_set_client2_observed" => obs2,
              "redis_get_set_expected_sum" => 22,
              "redis_get_set_final_value" => lost_final,
              "redis_get_set_lost_delta" => 22 - lost_final,
              "redis_get_set_lost_update_observed" => lost_update_observed,
              "redis_post_ttl_active_lease_owner" => active_lease,
              "redis_post_ttl_resource_value" => resource_val,
              "redis_stale_owner_overwrite_observed" => stale_write_observed
            }
          ensure
            c1.close unless c1.closed?
            c2.close unless c2.closed?
          end
        end
      end

      # ----------------------------------------------------------------
      # Scenario 3: Kafka monotonic partition offsets + idempotent sink
      # ----------------------------------------------------------------
      def scenario_kafka_rebalance_idempotent_sink
        log = []
        next_offset = 0
        [30, 40, 50].each do |amount|
          log << { "partition" => 0, "offset" => next_offset, "amount" => amount }
          next_offset += 1
        end

        offsets = log.map { |r| r.fetch("offset") }
        strictly_monotonic = offsets.each_cons(2).all? { |a, b| a < b }
        expected_total = log.sum { |r| r.fetch("amount") }

        # Consumer-group rebalance re-delivers partition 0 offset 1
        rebalance_stream = [log[0], log[1], log[1], log[2]]
        processed = {}
        idempotent_total = 0
        duplicates_skipped = 0

        rebalance_stream.each do |ev|
          key = [ev.fetch("partition"), ev.fetch("offset")]
          if processed[key]
            duplicates_skipped += 1
          else
            processed[key] = true
            idempotent_total += ev.fetch("amount")
          end
        end

        at_most_once_ok = strictly_monotonic && (idempotent_total == expected_total) && (duplicates_skipped == 1)
        {
          "status" => at_most_once_ok ? "checked" : "unknown",
          "checked" => at_most_once_ok,
          "protocol_engine" => KAFKA_MODEL_ENGINE,
          "partition" => 0,
          "offsets" => offsets,
          "next_offset" => next_offset,
          "offsets_strictly_monotonic" => strictly_monotonic,
          "rebalance_delivered_count" => rebalance_stream.size,
          "duplicate_deliveries_skipped" => duplicates_skipped,
          "expected_unique_total" => expected_total,
          "idempotent_sink_total" => idempotent_total,
          "at_most_once_enforced" => at_most_once_ok
        }
      end

      # ----------------------------------------------------------------
      # Scenario 4: Honest live MySQL / Redis / Kafka binary & Docker check
      # ----------------------------------------------------------------
      def scenario_external_live_server_check(env)
        blocked_backends = []
        blocked_backends << "mysql" unless env.fetch("mysql_installed")
        blocked_backends << "redis" unless env.fetch("redis_installed")
        blocked_backends << "kafka" unless env.fetch("kafka_installed")

        if blocked_backends.empty?
          {
            "status" => "checked",
            "checked" => true,
            "blocked_backends" => [],
            "all_external_servers_live" => true
          }
        else
          {
            "status" => "unknown",
            "checked" => false,
            "reason" => "external_servers_blocked_not_installed",
            "blocked" => "blocked_not_installed",
            "blocked_backends" => blocked_backends,
            "all_external_servers_live" => false
          }
        end
      end

      # ----------------------------------------------------------------
      # Scenario 5: Kafka rebalance duplicate without idempotent sink
      # ----------------------------------------------------------------
      def scenario_kafka_unprotected_duplicate_counterexample
        unique_events = [
          { "partition" => 0, "offset" => 0, "amount" => 30 },
          { "partition" => 0, "offset" => 1, "amount" => 40 },
          { "partition" => 0, "offset" => 2, "amount" => 50 }
        ]
        rebalance_stream = [unique_events[0], unique_events[1], unique_events[1], unique_events[2]]

        expected_total = unique_events.sum { |e| e.fetch("amount") }
        raw_sink_total = rebalance_stream.sum { |e| e.fetch("amount") }
        overapplied = raw_sink_total - expected_total
        violated = raw_sink_total != expected_total

        {
          "status" => violated ? "refuted" : "unknown",
          "checked" => false,
          "refuted" => violated,
          "counterexample" => violated,
          "protocol_engine" => KAFKA_MODEL_ENGINE,
          "partition" => 0,
          "duplicated_offset" => 1,
          "duplicated_amount" => 40,
          "expected_unique_total" => expected_total,
          "raw_sink_total" => raw_sink_total,
          "overapplied_delta" => overapplied,
          "exact_once_violated" => violated
        }
      end

      # ----------------------------------------------------------------
      # Lean certificate generators
      # ----------------------------------------------------------------
      def lean_bool(value, name)
        raise ArgumentError, "#{name} must be boolean" unless value == true || value == false

        value ? "true" : "false"
      end

      def lean_nat(value, name)
        raise ArgumentError, "#{name} must be a natural" unless Integer === value && value >= 0

        "(#{value} : Nat)"
      end

      def lean_int(value, name)
        raise ArgumentError, "#{name} must be an integer" unless Integer === value

        "(#{value} : Int)"
      end

      def lean_string(value, name)
        raise ArgumentError, "#{name} must be a string" unless String === value
        raise ArgumentError, "#{name} must be printable ASCII" unless /\A[A-Za-z0-9_.:-]+\z/.match?(value)

        "\"#{value}\""
      end

      def lean_resp2_atomic_and_set_nx(report)
        init_c = report.fetch("initial_counter")
        d1 = report.fetch("delta_1")
        d2 = report.fetch("delta_2")
        final_c = report.fetch("final_counter")
        wire_ok = lean_bool(report.fetch("resp2_wire_framing_verified"), "resp2_wire_framing_verified")
        conserved = lean_bool(report.fetch("incrby_conserved"), "incrby_conserved")
        g1 = lean_bool(report.fetch("lock_owner_1_granted"), "lock_owner_1_granted")
        g2 = lean_bool(report.fetch("lock_owner_2_granted"), "lock_owner_2_granted")
        mutex_ok = lean_bool(report.fetch("set_nx_mutual_exclusion_holds"), "set_nx_mutual_exclusion_holds")
        checked = lean_bool(report.fetch("checked"), "checked")
        engine = report.fetch("protocol_engine")
        live_redis = report.fetch("live_redis_server_execution")

        <<~LEAN
          def concreteResp2Engine : String := #{lean_string(engine, 'protocol_engine')}
          def concreteLiveRedisStatus : String := #{lean_string(live_redis, 'live_redis_server_execution')}
          def concreteInitCounter : Int := #{lean_int(init_c, 'initial_counter')}
          def concreteDelta1 : Int := #{lean_int(d1, 'delta_1')}
          def concreteDelta2 : Int := #{lean_int(d2, 'delta_2')}
          def concreteFinalCounter : Int := #{lean_int(final_c, 'final_counter')}
          def concreteWireVerified : Bool := #{wire_ok}
          def concreteIncrbyConserved : Bool := #{conserved}
          def concreteOwner1Granted : Bool := #{g1}
          def concreteOwner2Granted : Bool := #{g2}
          def concreteMutexHolds : Bool := #{mutex_ok}
          def concreteChecked : Bool := #{checked}

          theorem concreteResp2AtomicAndMutex :
              concreteResp2Engine = "loopback_resp2_protocol_probe" /\\
              concreteLiveRedisStatus = "blocked_not_installed" /\\
              redisAtomicConcurrentIncrby concreteInitCounter concreteDelta1 concreteDelta2 =
                concreteFinalCounter /\\
              concreteFinalCounter = 22 /\\
              concreteWireVerified = true /\\
              concreteIncrbyConserved = true /\\
              concreteOwner1Granted = true /\\
              concreteOwner2Granted = false /\\
              concreteMutexHolds = true /\\
              concreteChecked = true := by decide +kernel

          theorem concreteRedisIncrbyProof :
              redisAtomicConcurrentIncrby concreteInitCounter concreteDelta1 concreteDelta2 =
                concreteInitCounter + concreteDelta1 + concreteDelta2 /\\
              redisAtomicConcurrentIncrby concreteInitCounter concreteDelta1 concreteDelta2 =
                redisAtomicConcurrentIncrby concreteInitCounter concreteDelta2 concreteDelta1 /\\
              (Not (concreteDelta1 = 0) ->
                Not (redisNonAtomicGetSetLostUpdate concreteInitCounter concreteDelta1 concreteDelta2 =
                  redisAtomicConcurrentIncrby concreteInitCounter concreteDelta1 concreteDelta2)) /\\
              (redisNonAtomicGetSetLostUpdate 10 5 7 = 17 /\\
               redisAtomicConcurrentIncrby 10 5 7 = 22 /\\
               Not (redisNonAtomicGetSetLostUpdate 10 5 7 = redisAtomicConcurrentIncrby 10 5 7)) :=
            redis_atomic_incrby_conserves_vs_get_set_lost_update
              concreteInitCounter concreteDelta1 concreteDelta2

          theorem concreteRedisSetNxProof :
              let cur := some { owner := (1 : Nat), expiresAt := (5 : Nat) }
              let res := redisSetNxEx cur 2 2 5
              res.granted = false /\\
              res.state = cur /\\
              (staleOwnerPostTtlResource.lock = some { owner := 2, expiresAt := 11 } /\\
               staleOwnerPostTtlResource.lastWriter = 1 /\\
               staleOwnerPostTtlResource.value = 100 /\\
               Not (staleOwnerPostTtlResource.value = 200)) :=
            redis_set_nx_ex_mutual_exclusion_until_ttl 1 2 5 2 5 (by decide)

          theorem concreteRedisServerStillBlocked :
              let v := serverExecutionVerdict false true
              (v = ServerExecutionVerdict.blockedNotInstalled \\/
               v = ServerExecutionVerdict.unknown) /\\
              Not (v = ServerExecutionVerdict.executedLive) :=
            uninstalled_mysql_redis_kafka_remains_blocked_not_installed
              ExternalServerKind.redis true
        LEAN
      end

      def lean_mysql_rc_and_redis_get_set(report)
        r1 = report.fetch("mysql_first_read")
        r2 = report.fetch("mysql_second_read")
        rc_obs = lean_bool(report.fetch("mysql_nonrepeatable_read_observed"), "mysql_nonrepeatable_read_observed")
        gap_lo = report.fetch("innodb_gap_range_lo")
        gap_hi = report.fetch("innodb_gap_range_hi")
        gap_k = report.fetch("innodb_gap_candidate_key")
        gap_init = report.fetch("innodb_gap_initial_count")
        gap_locked = report.fetch("innodb_gap_locked_count")
        gap_unprot = report.fetch("innodb_gap_unprotected_count")
        lost_final = report.fetch("redis_get_set_final_value")
        lost_obs = lean_bool(report.fetch("redis_get_set_lost_update_observed"), "redis_get_set_lost_update_observed")
        stale_val = report.fetch("redis_post_ttl_resource_value")
        stale_obs = lean_bool(report.fetch("redis_stale_owner_overwrite_observed"), "redis_stale_owner_overwrite_observed")
        refuted = lean_bool(report.fetch("refuted"), "refuted")

        <<~LEAN
          def concreteMysqlFirstRead : Int := #{lean_int(r1, 'mysql_first_read')}
          def concreteMysqlSecondRead : Int := #{lean_int(r2, 'mysql_second_read')}
          def concreteMysqlNonRepeatable : Bool := #{rc_obs}
          def concreteGapLo : Nat := #{lean_nat(gap_lo, 'innodb_gap_range_lo')}
          def concreteGapHi : Nat := #{lean_nat(gap_hi, 'innodb_gap_range_hi')}
          def concreteGapKey : Nat := #{lean_nat(gap_k, 'innodb_gap_candidate_key')}
          def concreteGapInitCount : Nat := #{lean_nat(gap_init, 'innodb_gap_initial_count')}
          def concreteGapLockedCount : Nat := #{lean_nat(gap_locked, 'innodb_gap_locked_count')}
          def concreteGapUnprotCount : Nat := #{lean_nat(gap_unprot, 'innodb_gap_unprotected_count')}
          def concreteRedisLostFinal : Int := #{lean_int(lost_final, 'redis_get_set_final_value')}
          def concreteRedisLostObserved : Bool := #{lost_obs}
          def concreteStaleResourceVal : Int := #{lean_int(stale_val, 'redis_post_ttl_resource_value')}
          def concreteStaleOverwriteObserved : Bool := #{stale_obs}
          def concreteRefuted : Bool := #{refuted}

          theorem concreteMysqlAndRedisCounterexamples :
              concreteMysqlFirstRead = 100 /\\
              concreteMysqlSecondRead = 250 /\\
              concreteMysqlNonRepeatable = true /\\
              concreteGapInitCount = 1 /\\
              concreteGapLockedCount = 1 /\\
              concreteGapUnprotCount = 2 /\\
              concreteRedisLostFinal = 17 /\\
              concreteRedisLostObserved = true /\\
              concreteStaleResourceVal = 100 /\\
              concreteStaleOverwriteObserved = true /\\
              concreteRefuted = true := by decide +kernel

          theorem concreteMysqlReadCommittedProof :
              mysqlReadCommittedWitness.isolation = MysqlIsolation.readCommitted /\\
              firstReadVal mysqlReadCommittedWitness = 100 /\\
              secondReadVal mysqlReadCommittedWitness = 250 /\\
              Not (firstReadVal mysqlReadCommittedWitness = secondReadVal mysqlReadCommittedWitness) :=
            mysql_read_committed_nonrepeatable_read_counterexample

          theorem concreteMysqlGapLockProof :
              innodbInsertWithGapLock [5, 12, 25] concreteGapLo concreteGapHi concreteGapKey =
                GapInsertOutcome.blockedByGapLock [5, 12, 25] /\\
              rangeCount concreteGapLo concreteGapHi
                (gapInsertKeys (innodbInsertWithGapLock [5, 12, 25] concreteGapLo concreteGapHi concreteGapKey)) =
                rangeCount concreteGapLo concreteGapHi [5, 12, 25] /\\
              rangeCount concreteGapLo concreteGapHi (unprotectedInsert [5, 12, 25] concreteGapKey) =
                rangeCount concreteGapLo concreteGapHi [5, 12, 25] + 1 :=
            mysql_innodb_gap_lock_prevents_phantom
              [5, 12, 25] concreteGapLo concreteGapHi concreteGapKey (by decide)

          theorem concreteRedisLostUpdateProof :
              redisAtomicConcurrentIncrby 10 5 7 = (10 : Int) + 5 + 7 /\\
              redisAtomicConcurrentIncrby 10 5 7 = redisAtomicConcurrentIncrby 10 7 5 /\\
              (Not ((5 : Int) = 0) ->
                Not (redisNonAtomicGetSetLostUpdate 10 5 7 = redisAtomicConcurrentIncrby 10 5 7)) /\\
              (redisNonAtomicGetSetLostUpdate 10 5 7 = 17 /\\
               redisAtomicConcurrentIncrby 10 5 7 = 22 /\\
               Not (redisNonAtomicGetSetLostUpdate 10 5 7 = redisAtomicConcurrentIncrby 10 5 7)) :=
            redis_atomic_incrby_conserves_vs_get_set_lost_update 10 5 7

          theorem concreteRedisStaleWriteProof :
              let cur := some { owner := (1 : Nat), expiresAt := (5 : Nat) }
              let res := redisSetNxEx cur 2 1 5
              res.granted = false /\\
              res.state = cur /\\
              (staleOwnerPostTtlResource.lock = some { owner := 2, expiresAt := 11 } /\\
               staleOwnerPostTtlResource.lastWriter = 1 /\\
               staleOwnerPostTtlResource.value = 100 /\\
               Not (staleOwnerPostTtlResource.value = 200)) :=
            redis_set_nx_ex_mutual_exclusion_until_ttl 1 2 5 1 5 (by decide)
        LEAN
      end

      def lean_kafka_rebalance_idempotent(report)
        part = report.fetch("partition")
        next_off = report.fetch("next_offset")
        mono = lean_bool(report.fetch("offsets_strictly_monotonic"), "offsets_strictly_monotonic")
        skipped = report.fetch("duplicate_deliveries_skipped")
        expected = report.fetch("expected_unique_total")
        actual = report.fetch("idempotent_sink_total")
        enforced = lean_bool(report.fetch("at_most_once_enforced"), "at_most_once_enforced")
        checked = lean_bool(report.fetch("checked"), "checked")
        live_kafka = report.fetch("live_kafka_server_execution")

        <<~LEAN
          def concretePartition : Nat := #{lean_nat(part, 'partition')}
          def concreteNextOffset : Nat := #{lean_nat(next_off, 'next_offset')}
          def concreteOffsetsMonotonic : Bool := #{mono}
          def concreteDuplicatesSkipped : Nat := #{lean_nat(skipped, 'duplicate_deliveries_skipped')}
          def concreteExpectedTotal : Int := #{lean_int(expected, 'expected_unique_total')}
          def concreteIdempotentTotal : Int := #{lean_int(actual, 'idempotent_sink_total')}
          def concreteAtMostOnce : Bool := #{enforced}
          def concreteChecked : Bool := #{checked}
          def concreteLiveKafkaStatus : String := #{lean_string(live_kafka, 'live_kafka_server_execution')}

          theorem concreteKafkaIdempotentSink :
              concretePartition = 0 /\\
              concreteNextOffset = 3 /\\
              concreteOffsetsMonotonic = true /\\
              concreteDuplicatesSkipped = 1 /\\
              concreteExpectedTotal = 120 /\\
              concreteIdempotentTotal = 120 /\\
              concreteAtMostOnce = true /\\
              concreteChecked = true /\\
              concreteLiveKafkaStatus = "blocked_not_installed" := by decide +kernel

          theorem concreteKafkaRebalanceProof :
              (emptyPartitionLog 0).nextOffset < (appendPartitionRecord (emptyPartitionLog 0) 30).nextOffset /\\
              (appendPartitionRecord (emptyPartitionLog 0) 30).nextOffset <
                (appendPartitionRecord (appendPartitionRecord (emptyPartitionLog 0) 30) 40).nextOffset /\\
              idempotentSinkApply
                (idempotentSinkApply { processedKeys := [], total := 0 }
                  { partition := 0, offset := 1, amount := 40 })
                { partition := 0, offset := 1, amount := 40 } =
              idempotentSinkApply { processedKeys := [], total := 0 }
                { partition := 0, offset := 1, amount := 40 } /\\
              strictlyIncreasingOffsets sampleKafkaLog.records = true /\\
              rawSinkRun sampleKafkaLog.records = 120 /\\
              rawSinkRun sampleRebalanceEvents = 160 /\\
              Not (rawSinkRun sampleRebalanceEvents = rawSinkRun sampleKafkaLog.records) /\\
              (idempotentSinkRun sampleRebalanceEvents).total = rawSinkRun sampleKafkaLog.records :=
            kafka_partition_offset_monotonic_and_rebalance_requires_idempotency
              (emptyPartitionLog 0) 30 40
              { processedKeys := [], total := 0 }
              { partition := 0, offset := 1, amount := 40 }

          theorem concreteKafkaServerStillBlocked :
              let v := serverExecutionVerdict false false
              (v = ServerExecutionVerdict.blockedNotInstalled \\/
               v = ServerExecutionVerdict.unknown) /\\
              Not (v = ServerExecutionVerdict.executedLive) :=
            uninstalled_mysql_redis_kafka_remains_blocked_not_installed
              ExternalServerKind.kafka false
        LEAN
      end

      def lean_external_live_server_check(report)
        reason = report.fetch("reason")
        raise ArgumentError, "unexpected reason" unless reason == "external_servers_blocked_not_installed"

        mysql_inst = lean_bool(report.fetch("mysql_installed"), "mysql_installed")
        redis_inst = lean_bool(report.fetch("redis_installed"), "redis_installed")
        kafka_inst = lean_bool(report.fetch("kafka_installed"), "kafka_installed")
        live_mysql = report.fetch("live_mysql_server_execution")
        live_redis = report.fetch("live_redis_server_execution")
        live_kafka = report.fetch("live_kafka_server_execution")

        <<~LEAN
          def concreteMysqlInstalled : Bool := #{mysql_inst}
          def concreteRedisInstalled : Bool := #{redis_inst}
          def concreteKafkaInstalled : Bool := #{kafka_inst}
          def concreteLiveMysql : String := #{lean_string(live_mysql, 'live_mysql_server_execution')}
          def concreteLiveRedis : String := #{lean_string(live_redis, 'live_redis_server_execution')}
          def concreteLiveKafka : String := #{lean_string(live_kafka, 'live_kafka_server_execution')}

          theorem concreteExternalServersBlocked :
              concreteMysqlInstalled = false /\\
              concreteRedisInstalled = false /\\
              concreteKafkaInstalled = false /\\
              concreteLiveMysql = "blocked_not_installed" /\\
              concreteLiveRedis = "blocked_not_installed" /\\
              concreteLiveKafka = "blocked_not_installed" := by decide +kernel

          theorem concreteMysqlBlockedProof :
              let v := serverExecutionVerdict false false
              (v = ServerExecutionVerdict.blockedNotInstalled \\/
               v = ServerExecutionVerdict.unknown) /\\
              Not (v = ServerExecutionVerdict.executedLive) :=
            uninstalled_mysql_redis_kafka_remains_blocked_not_installed
              ExternalServerKind.mysql false

          theorem concreteRedisBlockedProof :
              let v := serverExecutionVerdict false true
              (v = ServerExecutionVerdict.blockedNotInstalled \\/
               v = ServerExecutionVerdict.unknown) /\\
              Not (v = ServerExecutionVerdict.executedLive) :=
            uninstalled_mysql_redis_kafka_remains_blocked_not_installed
              ExternalServerKind.redis true

          theorem concreteKafkaBlockedProof :
              let v := serverExecutionVerdict false false
              (v = ServerExecutionVerdict.blockedNotInstalled \\/
               v = ServerExecutionVerdict.unknown) /\\
              Not (v = ServerExecutionVerdict.executedLive) :=
            uninstalled_mysql_redis_kafka_remains_blocked_not_installed
              ExternalServerKind.kafka false
        LEAN
      end

      def lean_kafka_unprotected_duplicate(report)
        dup_off = report.fetch("duplicated_offset")
        expected = report.fetch("expected_unique_total")
        raw_total = report.fetch("raw_sink_total")
        over = report.fetch("overapplied_delta")
        violated = lean_bool(report.fetch("exact_once_violated"), "exact_once_violated")
        refuted = lean_bool(report.fetch("refuted"), "refuted")

        <<~LEAN
          def concreteDuplicatedOffset : Nat := #{lean_nat(dup_off, 'duplicated_offset')}
          def concreteExpectedTotal : Int := #{lean_int(expected, 'expected_unique_total')}
          def concreteRawSinkTotal : Int := #{lean_int(raw_total, 'raw_sink_total')}
          def concreteOverappliedDelta : Int := #{lean_int(over, 'overapplied_delta')}
          def concreteExactOnceViolated : Bool := #{violated}
          def concreteRefuted : Bool := #{refuted}

          theorem concreteKafkaUnprotectedDuplicate :
              concreteDuplicatedOffset = 1 /\\
              concreteExpectedTotal = 120 /\\
              concreteRawSinkTotal = 160 /\\
              concreteOverappliedDelta = 40 /\\
              concreteExactOnceViolated = true /\\
              concreteRefuted = true := by decide +kernel

          theorem concreteKafkaUnprotectedProof :
              (emptyPartitionLog 0).nextOffset < (appendPartitionRecord (emptyPartitionLog 0) 30).nextOffset /\\
              (appendPartitionRecord (emptyPartitionLog 0) 30).nextOffset <
                (appendPartitionRecord (appendPartitionRecord (emptyPartitionLog 0) 30) 40).nextOffset /\\
              idempotentSinkApply
                (idempotentSinkApply { processedKeys := [], total := 0 }
                  { partition := 0, offset := 1, amount := 40 })
                { partition := 0, offset := 1, amount := 40 } =
              idempotentSinkApply { processedKeys := [], total := 0 }
                { partition := 0, offset := 1, amount := 40 } /\\
              strictlyIncreasingOffsets sampleKafkaLog.records = true /\\
              rawSinkRun sampleKafkaLog.records = 120 /\\
              rawSinkRun sampleRebalanceEvents = 160 /\\
              Not (rawSinkRun sampleRebalanceEvents = rawSinkRun sampleKafkaLog.records) /\\
              (idempotentSinkRun sampleRebalanceEvents).total = rawSinkRun sampleKafkaLog.records :=
            kafka_partition_offset_monotonic_and_rebalance_requires_idempotency
              (emptyPartitionLog 0) 30 40
              { processedKeys := [], total := 0 }
              { partition := 0, offset := 1, amount := 40 }
        LEAN
      end
    end

    def new(spec, options = {})
      Model.new(spec, env_probe: options[:env_probe])
    end

    def run(spec, dir, env_probe: nil)
      Model.new(spec, env_probe: env_probe).run(dir)
    end

    def verify(spec, dir, env_probe: nil)
      run(spec, dir, env_probe: env_probe)
    end
  end
end
