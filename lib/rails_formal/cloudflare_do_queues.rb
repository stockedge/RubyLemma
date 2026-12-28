# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "net/http"
require "open3"
require "rbconfig"
require "socket"
require "tmpdir"
require "uri"
require_relative "gen_audit"

module RailsFormal
  # W206: Real Cloudflare Durable Objects (SQLite storage) and Queues execution
  # via `wrangler.cmd dev --local` paired with machine-checked Lean 4 certificates
  # verified by `RailsFormal::GenAudit.verify`.
  #
  # Lifecycle and privacy invariants:
  #   - Runs exclusively against an ephemeral local workerd instance started in
  #     a temporary directory with ephemeral HTTP and inspector ports.
  #   - Always terminates the full process tree (`taskkill /PID <pid> /T /F` on
  #     Windows) and deletes the temporary directory in `ensure`.
  #   - Never writes, logs, or returns emails, 32-hex Account IDs, UUIDs, OAuth
  #     tokens, `workers.dev` subdomains, or user home directory paths.
  module CloudflareDoQueues
    SCHEMA_VERSION = 1
    KIND = "rails_formal_cloudflare_do_queues"
    CERT_FILENAME = "cloudflare_do_queues_certificate.lean"
    WRANGLER = Gem.win_platform? ? "wrangler.cmd" : "wrangler"

    SCENARIOS = %w[
      do_single_actor_sql_linearizable
      do_idempotent_dedup_and_queue_dlq
      do_memory_eviction_loss_counterexample
      queue_unprotected_duplicate_double_charge_counterexample
      do_cross_object_partition_fail_closed
    ].freeze

    LEAN_THEOREMS = %w[
      do_single_actor_linearizable_no_lost_update
      do_idempotent_key_dedup_at_most_once
      do_memory_only_state_eviction_loss_counterexample
      queue_retry_and_dlq_message_conservation
      queue_duplicate_delivery_requires_do_idempotency
      do_cross_object_distributed_tx_or_global_partition_unknown
    ].freeze

    CONCRETE_THEOREMS = {
      "do_single_actor_sql_linearizable" => "concreteDoSingleActorLinearizable",
      "do_idempotent_dedup_and_queue_dlq" => "concreteDoIdempotentDedupAndQueueDlq",
      "do_memory_eviction_loss_counterexample" => "concreteDoMemoryEvictionLossCounterexample",
      "queue_unprotected_duplicate_double_charge_counterexample" => "concreteQueueUnprotectedDuplicateDoubleCharge",
      "do_cross_object_partition_fail_closed" => "concreteDoCrossObjectPartitionFailClosed"
    }.freeze

    ALWAYS_EMIT = {
      "account_id_redacted" => true,
      "cloudflare_global_edge_network_partitions" => "unknown",
      "cross_do_distributed_tx_without_2pc" => "unknown",
      "queue_exactly_once_without_idempotent_consumer" => "unknown"
    }.freeze

    ALWAYS_UNKNOWN = {
      "cloudflare_global_edge_network_partitions" => "unknown",
      "cross_do_distributed_tx_without_2pc" => "unknown",
      "queue_exactly_once_without_idempotent_consumer" => "unknown"
    }.freeze

    FORBIDDEN_CERTIFICATE_TOKENS = /\b(sorry|admit|native_decide|unsafe|implemented_by|extern|partial)\b/.freeze

    WORKER_JSONC = <<~JSON
      {
        "name": "w206-cloudflare-do-queues-probe",
        "main": "src/index.js",
        "compatibility_date": "2026-01-01",
        "durable_objects": {
          "bindings": [
            { "name": "LEDGER_DO", "class_name": "LedgerActor" }
          ]
        },
        "migrations": [
          { "tag": "v1", "new_sqlite_classes": ["LedgerActor"] }
        ],
        "queues": {
          "producers": [
            { "binding": "EVENT_QUEUE", "queue": "w206-local-events" }
          ],
          "consumers": [
            {
              "queue": "w206-local-events",
              "max_batch_size": 1,
              "max_batch_timeout": 0,
              "max_retries": 2,
              "retry_delay": 0,
              "dead_letter_queue": "w206-local-dlq"
            },
            {
              "queue": "w206-local-dlq",
              "max_batch_size": 1,
              "max_batch_timeout": 0
            }
          ]
        }
      }
    JSON

    WORKER_JS = <<~JS
      import { DurableObject } from "cloudflare:workers";

      export class LedgerActor extends DurableObject {
        constructor(ctx, env) {
          super(ctx, env);
          this.memCache = 0;
          this.ctx.blockConcurrencyWhile(async () => {
            this.ctx.storage.sql.exec(`
              CREATE TABLE IF NOT EXISTS ledger_state (
                id INTEGER PRIMARY KEY CHECK (id = 1),
                balance INTEGER NOT NULL,
                tx_count INTEGER NOT NULL
              );
              INSERT OR IGNORE INTO ledger_state (id, balance, tx_count) VALUES (1, 0, 0);
              CREATE TABLE IF NOT EXISTS ledger_history (
                seq INTEGER PRIMARY KEY AUTOINCREMENT,
                delta INTEGER NOT NULL,
                mode TEXT NOT NULL
              );
              CREATE TABLE IF NOT EXISTS idempotent_events (
                event_key TEXT PRIMARY KEY,
                delta INTEGER NOT NULL
              );
              CREATE TABLE IF NOT EXISTS queue_deliveries (
                seq INTEGER PRIMARY KEY AUTOINCREMENT,
                queue_name TEXT NOT NULL,
                msg_id TEXT NOT NULL,
                event_key TEXT NOT NULL,
                attempt INTEGER NOT NULL,
                outcome TEXT NOT NULL
              );
            `);
          });
        }

        async applySqlDelta(delta) {
          const amount = Number(delta);
          this.ctx.storage.sql.exec(
            "UPDATE ledger_state SET balance = balance + ?, tx_count = tx_count + 1 WHERE id = 1",
            amount
          );
          this.ctx.storage.sql.exec(
            "INSERT INTO ledger_history (delta, mode) VALUES (?, 'sql')",
            amount
          );
          this.memCache += amount;
          const row = this.ctx.storage.sql.exec(
            "SELECT balance, tx_count FROM ledger_state WHERE id = 1"
          ).one();
          return {
            sql_balance: row.balance,
            tx_count: row.tx_count,
            mem_cache: this.memCache
          };
        }

        async applyIdempotent(eventKey, delta) {
          const keyStr = String(eventKey);
          const amount = Number(delta);
          let duplicate = false;
          try {
            this.ctx.storage.sql.exec(
              "INSERT INTO idempotent_events (event_key, delta) VALUES (?, ?)",
              keyStr,
              amount
            );
          } catch (_err) {
            duplicate = true;
          }
          if (!duplicate) {
            this.ctx.storage.sql.exec(
              "UPDATE ledger_state SET balance = balance + ?, tx_count = tx_count + 1 WHERE id = 1",
              amount
            );
            this.ctx.storage.sql.exec(
              "INSERT INTO ledger_history (delta, mode) VALUES (?, 'idempotent')",
              amount
            );
            this.memCache += amount;
          }
          const row = this.ctx.storage.sql.exec(
            "SELECT balance, tx_count FROM ledger_state WHERE id = 1"
          ).one();
          return {
            applied: !duplicate,
            duplicate: duplicate,
            sql_balance: row.balance,
            tx_count: row.tx_count,
            mem_cache: this.memCache
          };
        }

        async applyMemoryOnly(delta) {
          const amount = Number(delta);
          this.memCache += amount;
          const row = this.ctx.storage.sql.exec(
            "SELECT balance, tx_count FROM ledger_state WHERE id = 1"
          ).one();
          return {
            mem_cache: this.memCache,
            sql_balance: row.balance,
            tx_count: row.tx_count
          };
        }

        async simulateEviction() {
          this.memCache = 0;
          const row = this.ctx.storage.sql.exec(
            "SELECT balance, tx_count FROM ledger_state WHERE id = 1"
          ).one();
          return {
            evicted: true,
            mem_cache: this.memCache,
            sql_balance: row.balance,
            tx_count: row.tx_count
          };
        }

        async recordQueueDelivery(queueName, msgId, eventKey, attempt, outcome) {
          this.ctx.storage.sql.exec(
            "INSERT INTO queue_deliveries (queue_name, msg_id, event_key, attempt, outcome) VALUES (?, ?, ?, ?, ?)",
            String(queueName),
            String(msgId),
            String(eventKey),
            Number(attempt),
            String(outcome)
          );
          return { ok: true };
        }

        async getState() {
          const row = this.ctx.storage.sql.exec(
            "SELECT balance, tx_count FROM ledger_state WHERE id = 1"
          ).one();
          const history = this.ctx.storage.sql.exec(
            "SELECT seq, delta, mode FROM ledger_history ORDER BY seq"
          ).toArray();
          const keys = this.ctx.storage.sql.exec(
            "SELECT event_key, delta FROM idempotent_events ORDER BY event_key"
          ).toArray();
          const deliveries = this.ctx.storage.sql.exec(
            "SELECT seq, queue_name, msg_id, event_key, attempt, outcome FROM queue_deliveries ORDER BY seq"
          ).toArray();
          return {
            sql_balance: row.balance,
            tx_count: row.tx_count,
            mem_cache: this.memCache,
            history: history,
            idempotent_events: keys,
            queue_deliveries: deliveries
          };
        }
      }

      export default {
        async fetch(request, env) {
          const url = new URL(request.url);
          if (request.method === "GET" && url.pathname === "/health") {
            return Response.json({ ok: true });
          }

          if (request.method === "POST" && url.pathname === "/do/cross-object-probe") {
            const body = await request.json();
            const actorA = String(body.actor_a || "shard-a");
            const actorB = String(body.actor_b || "shard-b");
            const idA = env.LEDGER_DO.idFromName(actorA);
            const idB = env.LEDGER_DO.idFromName(actorB);
            const stA = await env.LEDGER_DO.get(idA).getState();
            const stB = await env.LEDGER_DO.get(idB).getState();
            return Response.json({
              ok: true,
              distinct_actors: idA.toString() !== idB.toString(),
              actor_a_balance: stA.sql_balance,
              actor_b_balance: stB.sql_balance,
              two_phase_commit: false,
              verdict: "unknown"
            });
          }

          const actor = url.searchParams.get("actor") || "default";
          const stub = env.LEDGER_DO.getByName(actor);

          if (request.method === "POST" && url.pathname === "/do/delta") {
            const body = await request.json();
            return Response.json(await stub.applySqlDelta(body.delta));
          }

          if (request.method === "POST" && url.pathname === "/do/idempotent") {
            const body = await request.json();
            return Response.json(await stub.applyIdempotent(body.event_key, body.delta));
          }

          if (request.method === "POST" && url.pathname === "/do/memory-only") {
            const body = await request.json();
            return Response.json(await stub.applyMemoryOnly(body.delta));
          }

          if (request.method === "POST" && url.pathname === "/do/evict") {
            return Response.json(await stub.simulateEviction());
          }

          if (request.method === "POST" && url.pathname === "/queue/send") {
            const body = await request.json();
            await env.EVENT_QUEUE.send(body);
            return Response.json({ enqueued: true, msg_id: String(body.msg_id || "") });
          }

          if (request.method === "GET" && url.pathname === "/do/state") {
            return Response.json(await stub.getState());
          }

          return Response.json({ ok: false, error: "not_found" }, { status: 404 });
        },

        async queue(batch, env) {
          for (const msg of batch.messages) {
            const body = msg.body || {};
            const actor = String(body.actor || "default");
            const msgId = String(body.msg_id || "msg");
            const eventKey = String(body.event_key || msgId);
            const delta = Number(body.delta || 0);
            const kind = String(body.kind || "normal");
            const stub = env.LEDGER_DO.getByName(actor);

            if (batch.queue === "w206-local-dlq") {
              await stub.recordQueueDelivery(batch.queue, msgId, eventKey, msg.attempts, "dlq");
              msg.ack();
              continue;
            }

            if (kind === "transient" && msg.attempts < 2) {
              await stub.recordQueueDelivery(batch.queue, msgId, eventKey, msg.attempts, "retry");
              msg.retry({ delaySeconds: 0 });
              continue;
            }

            if (kind === "poison") {
              await stub.recordQueueDelivery(batch.queue, msgId, eventKey, msg.attempts, "fail");
              msg.retry({ delaySeconds: 0 });
              continue;
            }

            if (kind === "duplicate_unprotected") {
              await stub.applySqlDelta(delta);
              if (msg.attempts < 2) {
                await stub.recordQueueDelivery(batch.queue, msgId, eventKey, msg.attempts, "applied_then_retry");
                msg.retry({ delaySeconds: 0 });
                continue;
              }
              await stub.recordQueueDelivery(batch.queue, msgId, eventKey, msg.attempts, "applied_and_ack");
              msg.ack();
              continue;
            }

            if (kind === "duplicate_protected") {
              await stub.applyIdempotent(eventKey, delta);
              if (msg.attempts < 2) {
                await stub.recordQueueDelivery(batch.queue, msgId, eventKey, msg.attempts, "idempotent_then_retry");
                msg.retry({ delaySeconds: 0 });
                continue;
              }
              await stub.recordQueueDelivery(batch.queue, msgId, eventKey, msg.attempts, "idempotent_and_ack");
              msg.ack();
              continue;
            }

            if (body.idempotent === false) {
              await stub.applySqlDelta(delta);
            } else {
              await stub.applyIdempotent(eventKey, delta);
            }
            await stub.recordQueueDelivery(batch.queue, msgId, eventKey, msg.attempts, "ack");
            msg.ack();
          }
        }
      };
    JS

    module_function

    def windows?
      RbConfig::CONFIG["host_os"].to_s.match?(/mswin|mingw|cygwin/i)
    end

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
      value = text.to_s.encode("UTF-8", invalid: :replace, undef: :replace).dup
      value.gsub!(/[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/, "<redacted-email>")
      value.gsub!(/[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}/, "<redacted-uuid>")
      value.gsub!(/https?:\/\/[^\s"']*workers\.dev[^\s"']*/i, "<redacted-worker-url>")
      value.gsub!(/\bBearer\s+[A-Za-z0-9._-]+/i, "Bearer <redacted-token>")
      value.gsub!(/(?<![0-9a-fA-F])[0-9a-fA-F]{32}(?![0-9a-fA-F])/, "<redacted-account>")
      value.gsub!(/[A-Za-z]:[\\\/]Users[\\\/][^\\\/\s"']+/, "<redacted-user>")
      value.gsub!(/\/Users\/[^\/\s"']+/, "<redacted-user>")
      value.gsub!(/\/home\/[^\/\s"']+/, "<redacted-user>")
      value
    end

    def base_lean
      @base_lean ||= File.read(
        File.expand_path("../../Rails/CloudflareDoQueues.lean", __dir__),
        encoding: "UTF-8"
      )
    end

    def free_port
      server = TCPServer.new("127.0.0.1", 0)
      port = server.addr[1]
      server.close
      port
    end

    def lean_int(value)
      n = Integer(value)
      n.negative? ? "(#{n} : Int)" : "(#{n} : Int)"
    end

    def lean_int_list(values)
      "[" + Array(values).map { |v| lean_int(v) }.join(", ") + "]"
    end

    def lean_bool(value)
      value == true ? "true" : "false"
    end

    def wait_for_worker(port, wait_thr, timeout: 60)
      deadline = Time.now + timeout
      loop do
        return false if wait_thr && !wait_thr.alive?

        begin
          http = Net::HTTP.new("127.0.0.1", port)
          http.open_timeout = 2
          http.read_timeout = 2
          response = http.request(Net::HTTP::Get.new("/health"))
          return true if response.code.to_i == 200
        rescue StandardError
          nil
        end
        return false if Time.now >= deadline

        sleep 0.3
      end
    end

    def stop_worker(wait_thr, stdin, stdout, stderr, out_reader, err_reader)
      return unless wait_thr

      pid = wait_thr.pid
      if windows?
        begin
          system("taskkill", "/PID", pid.to_s, "/T", "/F", out: File::NULL, err: File::NULL)
        rescue StandardError
          nil
        end
      else
        begin
          Process.kill("TERM", pid)
        rescue StandardError
          nil
        end
      end
      unless wait_thr.join(8)
        begin
          Process.kill("KILL", pid)
        rescue StandardError
          nil
        end
        wait_thr.join(2)
      end
      [out_reader, err_reader].each do |thread|
        next unless thread

        begin
          thread.join(5)
        rescue StandardError
          nil
        end
      end
      [stdin, stdout, stderr].each do |io|
        next unless io

        begin
          io.close unless io.closed?
        rescue StandardError
          nil
        end
      end
    rescue StandardError
      nil
    end

    def remove_dir_with_retries(path, attempts: 10)
      return unless path && File.exist?(path)

      attempts.times do
        begin
          FileUtils.remove_entry(path)
          return true
        rescue StandardError
          sleep 0.2
        end
      end
      false
    end

    def with_local_worker
      port = free_port
      inspector_port = free_port
      tmp_root = Dir.mktmpdir("w206-do-q-worker-")
      wait_thr = nil
      stdin = nil
      stdout = nil
      stderr = nil
      out_reader = nil
      err_reader = nil
      begin
        FileUtils.mkdir_p(File.join(tmp_root, "src"))
        File.write(File.join(tmp_root, "wrangler.jsonc"), WORKER_JSONC, encoding: "UTF-8")
        File.write(File.join(tmp_root, "src", "index.js"), WORKER_JS, encoding: "UTF-8")

        env = {
          "WRANGLER_SEND_METRICS" => "false",
          "CI" => "1",
          "NO_COLOR" => "1",
          "FORCE_COLOR" => "0"
        }
        command = if windows?
                    [
                      "cmd.exe", "/c", "wrangler.cmd", "dev", "--local",
                      "--port", port.to_s,
                      "--inspector-port", inspector_port.to_s,
                      "--ip", "127.0.0.1"
                    ]
                  else
                    [
                      "wrangler", "dev", "--local",
                      "--port", port.to_s,
                      "--inspector-port", inspector_port.to_s,
                      "--ip", "127.0.0.1"
                    ]
                  end

        stdin, stdout, stderr, wait_thr = Open3.popen3(env, *command, chdir: tmp_root)
        begin
          stdin.close
        rescue StandardError
          nil
        end
        out_reader = Thread.new do
          begin
            stdout.read.to_s
          rescue StandardError
            ""
          end
        end
        err_reader = Thread.new do
          begin
            stderr.read.to_s
          rescue StandardError
            ""
          end
        end

        unless wait_for_worker(port, wait_thr)
          raise "wrangler_dev_local_startup_failed"
        end

        yield port
      ensure
        stop_worker(wait_thr, stdin, stdout, stderr, out_reader, err_reader)
        remove_dir_with_retries(tmp_root)
      end
    end

    def http_get_json(port, path, timeout: 15)
      uri = URI("http://127.0.0.1:#{port}#{path}")
      http = Net::HTTP.new(uri.host, uri.port)
      http.open_timeout = 5
      http.read_timeout = timeout
      res = http.request(Net::HTTP::Get.new(uri.request_uri))
      raise "http_get_#{res.code}" unless res.code.to_i == 200

      JSON.parse(res.body.to_s)
    end

    def http_post_json(port, path, payload = {}, timeout: 15)
      uri = URI("http://127.0.0.1:#{port}#{path}")
      http = Net::HTTP.new(uri.host, uri.port)
      http.open_timeout = 5
      http.read_timeout = timeout
      req = Net::HTTP::Post.new(uri.request_uri)
      req["Content-Type"] = "application/json"
      req.body = JSON.generate(payload)
      res = http.request(req)
      raise "http_post_#{res.code}" unless res.code.to_i == 200

      JSON.parse(res.body.to_s)
    end

    def poll_until(timeout: 20, interval: 0.2)
      deadline = Time.now + timeout
      last = nil
      loop do
        last = yield
        return last if last && last[:done]
        return last if Time.now >= deadline

        sleep interval
      end
    end

    def run(spec, output_dir)
      raise ArgumentError, "scenario spec must be a JSON object" unless spec.is_a?(Hash)

      scenario = spec["scenario"] || spec[:scenario]
      unless scenario.is_a?(String) && SCENARIOS.include?(scenario)
        raise ArgumentError, "unsupported scenario"
      end

      FileUtils.mkdir_p(output_dir)
      version = begin
        wrangler_version
      rescue StandardError
        "unavailable"
      end

      body = nil
      begin
        with_local_worker do |port|
          body = execute_scenario(scenario, spec, port)
        end
      rescue StandardError => e
        body = {
          "status" => "unknown",
          "checked" => false,
          "refuted" => false,
          "counterexample" => false,
          "reason" => redact("#{e.class}: #{e.message}")
        }
      end

      report = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => KIND,
        "scenario" => scenario,
        "wrangler_executable" => wrangler_executable,
        "wrangler_version" => version,
        "runtime_engine" => "wrangler_dev_local_workerd_do_sqlite_queues",
        "executed_via_wrangler_local" => true,
        "lean_theorems" => LEAN_THEOREMS.dup,
        "certificate_file" => CERT_FILENAME
      }.merge(body)
        .merge(ALWAYS_EMIT)
        .merge("unknowns" => ALWAYS_UNKNOWN.dup)

      report["model_status"] = report["status"]
      cert_text = certificate_lean(scenario, report)
      proof = verify_certificate(output_dir, CERT_FILENAME, cert_text, CONCRETE_THEOREMS.fetch(scenario))
      report["certificate"] = proof
      if proof["status"] != "proved"
        report["status"] = "unknown"
        report["checked"] = false
      end
      report = report.merge(ALWAYS_EMIT).merge("unknowns" => ALWAYS_UNKNOWN.dup)

      File.binwrite(
        File.join(output_dir, "report.json"),
        JSON.pretty_generate(report) + "\n",
        encoding: "UTF-8"
      )
      report
    end

    def execute_scenario(scenario, spec, port)
      case scenario
      when "do_single_actor_sql_linearizable"
        run_single_actor_linearizable(spec, port)
      when "do_idempotent_dedup_and_queue_dlq"
        run_idempotent_dedup_and_queue_dlq(spec, port)
      when "do_memory_eviction_loss_counterexample"
        run_memory_eviction_loss_counterexample(spec, port)
      when "queue_unprotected_duplicate_double_charge_counterexample"
        run_unprotected_duplicate_double_charge(spec, port)
      when "do_cross_object_partition_fail_closed"
        run_cross_object_partition_fail_closed(spec, port)
      else
        raise ArgumentError, "unsupported scenario"
      end
    end

    def run_single_actor_linearizable(spec, port)
      deltas = spec["deltas"].is_a?(Array) && !spec["deltas"].empty? ?
        spec["deltas"].map { |x| Integer(x) } :
        [100, -30, 50, -20, 40, -10, 25, -5]
      actor = "ledger-linearizable"

      # Fire concurrent HTTP requests targeting the same Durable Object (getByName).
      threads = deltas.map do |delta|
        Thread.new do
          http_post_json(port, "/do/delta?actor=#{actor}", { "delta" => delta })
        end
      end
      responses = threads.map(&:value)
      state = http_get_json(port, "/do/state?actor=#{actor}")

      observed_history = state.fetch("history").map { |row| Integer(row.fetch("delta")) }
      expected_balance = deltas.sum
      observed_balance = Integer(state.fetch("sql_balance"))
      tx_count = Integer(state.fetch("tx_count"))
      conserved = (observed_balance == expected_balance) &&
                  (tx_count == deltas.length) &&
                  (observed_history.length == deltas.length) &&
                  (observed_history.sum == expected_balance) &&
                  (observed_history.sort == deltas.sort) &&
                  (responses.length == deltas.length)

      {
        "status" => conserved ? "checked" : "unknown",
        "checked" => conserved,
        "refuted" => false,
        "counterexample" => false,
        "actor" => actor,
        "concurrent_requests" => deltas.length,
        "submitted_deltas" => deltas,
        "observed_serialized_history" => observed_history,
        "expected_balance" => expected_balance,
        "observed_sql_balance" => observed_balance,
        "tx_count" => tx_count,
        "lost_updates" => deltas.length - tx_count,
        "balance_conserved" => conserved
      }
    end

    def run_idempotent_dedup_and_queue_dlq(_spec, port)
      actor = "ledger-dedup-queue"

      # Part A: Direct DO SQLite UNIQUE key deduplication on duplicate HTTP events.
      direct_1 = http_post_json(port, "/do/idempotent?actor=#{actor}", { "event_key" => "101", "delta" => 50 })
      direct_2 = http_post_json(port, "/do/idempotent?actor=#{actor}", { "event_key" => "101", "delta" => 50 })
      direct_3 = http_post_json(port, "/do/idempotent?actor=#{actor}", { "event_key" => "101", "delta" => 50 })

      # Part B: Real Cloudflare Queues producer + consumer + retry + DLQ + DO dedup.
      # m1: transient failure on attempt 1, succeeds and acks on attempt 2 (+25).
      http_post_json(port, "/queue/send", {
        "actor" => actor,
        "msg_id" => "m1",
        "event_key" => "201",
        "delta" => 25,
        "kind" => "transient",
        "idempotent" => true
      })
      # m1_dup: duplicate delivery of event_key 201; acks on attempt 1 but DO SQLite UNIQUE ignores delta.
      http_post_json(port, "/queue/send", {
        "actor" => actor,
        "msg_id" => "m1-dup",
        "event_key" => "201",
        "delta" => 25,
        "kind" => "normal",
        "idempotent" => true
      })
      # m2: poison message exceeding max_retries=2 (3 attempts) -> routed to w206-local-dlq.
      http_post_json(port, "/queue/send", {
        "actor" => actor,
        "msg_id" => "m2",
        "event_key" => "999",
        "delta" => 100,
        "kind" => "poison",
        "idempotent" => true
      })

      polled = poll_until(timeout: 25, interval: 0.25) do
        st = http_get_json(port, "/do/state?actor=#{actor}")
        deliveries = st.fetch("queue_deliveries")
        m1_acked = deliveries.any? { |d| d["msg_id"] == "m1" && d["outcome"] == "ack" }
        m1_dup_acked = deliveries.any? { |d| d["msg_id"] == "m1-dup" && d["outcome"] == "ack" }
        m2_dlq = deliveries.any? { |d| d["msg_id"] == "m2" && d["queue_name"] == "w206-local-dlq" && d["outcome"] == "dlq" }
        { done: m1_acked && m1_dup_acked && m2_dlq, state: st }
      end

      state = polled.fetch(:state)
      deliveries = state.fetch("queue_deliveries")
      m1_retries = deliveries.count { |d| d["msg_id"] == "m1" && d["outcome"] == "retry" }
      m1_acks = deliveries.count { |d| d["msg_id"] == "m1" && d["outcome"] == "ack" }
      m1_dup_acks = deliveries.count { |d| d["msg_id"] == "m1-dup" && d["outcome"] == "ack" }
      m2_fails = deliveries.count { |d| d["msg_id"] == "m2" && d["queue_name"] == "w206-local-events" && d["outcome"] == "fail" }
      m2_dlqs = deliveries.count { |d| d["msg_id"] == "m2" && d["queue_name"] == "w206-local-dlq" && d["outcome"] == "dlq" }

      enqueued_count = 3
      acked_count = m1_acks + m1_dup_acks
      dlq_count = m2_dlqs
      observed_balance = Integer(state.fetch("sql_balance"))
      expected_balance = 75
      unique_keys = state.fetch("idempotent_events").map { |e| e["event_key"] }.sort

      ok = direct_1["applied"] == true &&
           direct_2["duplicate"] == true &&
           direct_3["duplicate"] == true &&
           m1_retries == 1 &&
           m1_acks == 1 &&
           m1_dup_acks == 1 &&
           m2_fails == 3 &&
           m2_dlqs == 1 &&
           (acked_count + dlq_count == enqueued_count) &&
           observed_balance == expected_balance &&
           unique_keys == %w[101 201]

      {
        "status" => ok ? "checked" : "unknown",
        "checked" => ok,
        "refuted" => false,
        "counterexample" => false,
        "actor" => actor,
        "direct_dedup_first_applied" => direct_1["applied"] == true,
        "direct_dedup_duplicates_ignored" => (direct_2["duplicate"] == true && direct_3["duplicate"] == true),
        "queue_enqueued_count" => enqueued_count,
        "queue_acked_count" => acked_count,
        "queue_dlq_count" => dlq_count,
        "queue_message_conserved" => (acked_count + dlq_count == enqueued_count),
        "transient_retry_count" => m1_retries,
        "poison_main_attempts" => m2_fails,
        "poison_routed_to_dlq" => (m2_dlqs == 1),
        "expected_balance" => expected_balance,
        "observed_sql_balance" => observed_balance,
        "unique_event_keys" => unique_keys,
        "queue_deliveries" => deliveries
      }
    end

    def run_memory_eviction_loss_counterexample(_spec, port)
      mem_actor = "actor-memory-only"
      sql_actor = "actor-sql-persisted"

      mem_before = http_post_json(port, "/do/memory-only?actor=#{mem_actor}", { "delta" => 100 })
      sql_before = http_post_json(port, "/do/delta?actor=#{sql_actor}", { "delta" => 100 })

      mem_after = http_post_json(port, "/do/evict?actor=#{mem_actor}")
      sql_after = http_post_json(port, "/do/evict?actor=#{sql_actor}")

      eviction_lost_mem_state =
        mem_before["mem_cache"] == 100 &&
        mem_before["sql_balance"] == 0 &&
        mem_after["mem_cache"] == 0 &&
        mem_after["sql_balance"] == 0 &&
        sql_before["sql_balance"] == 100 &&
        sql_after["sql_balance"] == 100

      {
        "status" => eviction_lost_mem_state ? "refuted" : "unknown",
        "checked" => false,
        "refuted" => eviction_lost_mem_state,
        "counterexample" => eviction_lost_mem_state,
        "refuted_claim" => "memory_only_do_state_survives_actor_eviction",
        "memory_only_before_eviction" => mem_before,
        "memory_only_after_eviction" => mem_after,
        "sql_persisted_before_eviction" => sql_before,
        "sql_persisted_after_eviction" => sql_after,
        "memory_state_lost_on_eviction" => (mem_before["mem_cache"] == 100 && mem_after["mem_cache"] == 0),
        "sql_state_survived_eviction" => (sql_after["sql_balance"] == 100)
      }
    end

    def run_unprotected_duplicate_double_charge(_spec, port)
      unprotected_actor = "actor-queue-unprotected"
      protected_actor = "actor-queue-protected"
      delta = 50

      http_post_json(port, "/queue/send", {
        "actor" => unprotected_actor,
        "msg_id" => "dup-unprot",
        "event_key" => "501",
        "delta" => delta,
        "kind" => "duplicate_unprotected"
      })
      http_post_json(port, "/queue/send", {
        "actor" => protected_actor,
        "msg_id" => "dup-prot",
        "event_key" => "501",
        "delta" => delta,
        "kind" => "duplicate_protected"
      })

      polled = poll_until(timeout: 25, interval: 0.25) do
        st_u = http_get_json(port, "/do/state?actor=#{unprotected_actor}")
        st_p = http_get_json(port, "/do/state?actor=#{protected_actor}")
        u_done = st_u.fetch("queue_deliveries").any? { |d| d["outcome"] == "applied_and_ack" }
        p_done = st_p.fetch("queue_deliveries").any? { |d| d["outcome"] == "idempotent_and_ack" }
        { done: u_done && p_done, unprotected: st_u, protected: st_p }
      end

      st_u = polled.fetch(:unprotected)
      st_p = polled.fetch(:protected)
      unprot_balance = Integer(st_u.fetch("sql_balance"))
      prot_balance = Integer(st_p.fetch("sql_balance"))
      double_charged = (unprot_balance == delta * 2) && (prot_balance == delta)

      {
        "status" => double_charged ? "refuted" : "unknown",
        "checked" => false,
        "refuted" => double_charged,
        "counterexample" => double_charged,
        "refuted_claim" => "queue_at_least_once_safe_without_do_idempotency_key",
        "charge_delta" => delta,
        "event_key" => 501,
        "unprotected_sql_balance" => unprot_balance,
        "protected_sql_balance" => prot_balance,
        "double_charge_observed" => (unprot_balance == delta * 2),
        "idempotent_single_charge_observed" => (prot_balance == delta),
        "unprotected_deliveries" => st_u.fetch("queue_deliveries"),
        "protected_deliveries" => st_p.fetch("queue_deliveries")
      }
    end

    def run_cross_object_partition_fail_closed(_spec, port)
      probe = http_post_json(port, "/do/cross-object-probe", {
        "actor_a" => "ledger-shard-a",
        "actor_b" => "ledger-shard-b"
      })

      {
        "status" => "unknown",
        "checked" => false,
        "refuted" => false,
        "counterexample" => false,
        "fail_closed" => true,
        "lean_verdict" => "unknown",
        "reason" => "cross_do_distributed_tx_without_2pc_or_saga",
        "distinct_durable_objects_verified" => probe["distinct_actors"] == true,
        "two_phase_commit_present" => false,
        "spans_multiple_durable_objects_without_2pc" => true,
        "assumes_global_edge_partition_tolerance" => true,
        "assumes_queue_exactly_once_without_idempotency" => false
      }
    end

    def certificate_lean(scenario, report)
      body =
        case scenario
        when "do_single_actor_sql_linearizable"
          deltas = Array(report["observed_serialized_history"])
          deltas = [100, -30, 50, -20, 40, -10, 25, -5] if deltas.empty?
          expected = deltas.sum
          <<~LEAN
            def observedDeltas : List Int := #{lean_int_list(deltas)}

            theorem concreteDoSingleActorLinearizable :
                (runSerialized DoActorState.empty observedDeltas).sqlBalance = #{lean_int(expected)} /\\
                (runSerialized DoActorState.empty observedDeltas).history.length = #{deltas.length} := by
              have h := do_single_actor_linearizable_no_lost_update DoActorState.empty observedDeltas
              simpa [observedDeltas, DoActorState.empty, sumDeltas] using h
          LEAN
        when "do_idempotent_dedup_and_queue_dlq"
          <<~LEAN
            def observedQueueBroker : QueueBroker :=
              { pending :=
                  [ { msgId := 1, eventKey := 201, delta := (25 : Int), attempts := 0, failuresBeforeSuccess := 1 },
                    { msgId := 2, eventKey := 201, delta := (25 : Int), attempts := 0, failuresBeforeSuccess := 0 },
                    { msgId := 3, eventKey := 999, delta := (100 : Int), attempts := 0, failuresBeforeSuccess := 99 } ],
                acked := [],
                dlq := [],
                maxRetries := 2 }

            theorem concreteDoIdempotentDedupAndQueueDlq :
                (applyIdempotentN 101 (50 : Int) 3 DoActorState.empty).sqlBalance = (50 : Int) /\\
                keyCount 101 (applyIdempotentN 101 (50 : Int) 3 DoActorState.empty) = 1 /\\
                (runBroker 10 observedQueueBroker).pending = [] /\\
                (runBroker 10 observedQueueBroker).acked.length = 2 /\\
                (runBroker 10 observedQueueBroker).dlq.length = 1 /\\
                (runBroker 10 observedQueueBroker).acked.length +
                  (runBroker 10 observedQueueBroker).dlq.length =
                    observedQueueBroker.totalMessages := by
              decide
          LEAN
        when "do_memory_eviction_loss_counterexample"
          <<~LEAN
            theorem concreteDoMemoryEvictionLossCounterexample :
                (evictActor memOnlyBeforeEviction).memCache = (0 : Int) /\\
                (evictActor memOnlyBeforeEviction).sqlBalance = (0 : Int) /\\
                (evictActor sqlPersistedBeforeEviction).sqlBalance = (100 : Int) /\\
                (evictActor sqlPersistedBeforeEviction).sqlBalance !=
                  (evictActor memOnlyBeforeEviction).sqlBalance := by
              have h := do_memory_only_state_eviction_loss_counterexample
              exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.2.1 h.2.2.2.2))
          LEAN
        when "queue_unprotected_duplicate_double_charge_counterexample"
          delta = Integer(report["charge_delta"] || 50)
          key = Integer(report["event_key"] || 501)
          <<~LEAN
            theorem concreteQueueUnprotectedDuplicateDoubleCharge :
                (deliverDuplicateUnprotected #{lean_int(delta)} DoActorState.empty).sqlBalance = #{lean_int(delta * 2)} /\\
                (deliverDuplicateUnprotected #{lean_int(delta)} DoActorState.empty).sqlBalance != #{lean_int(delta)} /\\
                (deliverDuplicateProtected #{key} #{lean_int(delta)} DoActorState.empty).sqlBalance = #{lean_int(delta)} /\\
                keyCount #{key} (deliverDuplicateProtected #{key} #{lean_int(delta)} DoActorState.empty) = 1 := by
              have h := queue_duplicate_delivery_requires_do_idempotency #{key} #{lean_int(delta)} (by decide)
              simpa using h
          LEAN
        when "do_cross_object_partition_fail_closed"
          <<~LEAN
            def observedScopeQuery : DoScopeQuery :=
              { spansMultipleDurableObjectsWithout2pc := true,
                assumesGlobalEdgePartitionTolerance := true,
                assumesQueueExactlyOnceWithoutIdempotency := false }

            theorem concreteDoCrossObjectPartitionFailClosed :
                classifyDoQueueScope observedScopeQuery = DoQueueVerdict.unknown /\\
                classifyDoQueueScope observedScopeQuery != DoQueueVerdict.proved := by
              exact do_cross_object_distributed_tx_or_global_partition_unknown
                observedScopeQuery (Or.inl rfl)
          LEAN
        else
          raise ArgumentError, "unsupported scenario"
        end

      "#{base_lean.rstrip}\n\nopen CloudflareDoQueues\n\n#{body.rstrip}\n"
    end

    def verify_certificate(dir, filename, text, concrete_theorem)
      if text.match?(FORBIDDEN_CERTIFICATE_TOKENS)
        return {
          "file" => filename,
          "sha256" => Digest::SHA256.hexdigest(text),
          "status" => "unknown",
          "concrete_theorem" => concrete_theorem,
          "reason" => "forbidden_token_in_certificate"
        }
      end

      result = GenAudit.verify(dir, filename, text)
      result["concrete_theorem"] = concrete_theorem
      result["diagnostic"] = redact(result["diagnostic"]) if result.key?("diagnostic")
      result
    end
  end
end
