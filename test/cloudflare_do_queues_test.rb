# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "net/http"
require "open3"
require "rbconfig"
require "tmpdir"
require "uri"
require_relative "../lib/rails_formal/cloudflare_do_queues"
require_relative "../lib/rails_formal/gen_audit"

class CloudflareDoQueuesTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  TOOL = File.join(ROOT, "tools", "cloudflare_do_queues.rb")
  LEAN_FILE = File.join(ROOT, "Rails", "CloudflareDoQueues.lean")

  EMAIL_PATTERN = /[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}/
  UUID_PATTERN = /[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}/
  ACCOUNT_ID_PATTERN = /(?<![0-9a-fA-F])[0-9a-fA-F]{32}(?![0-9a-fA-F])/
  BEARER_PATTERN = /\bBearer\s+[A-Za-z0-9._-]+/i
  WORKERS_DEV_PATTERN = /workers\.dev/i

  EXPECTED_ALWAYS_EMIT = {
    "account_id_redacted" => true,
    "cloudflare_global_edge_network_partitions" => "unknown",
    "cross_do_distributed_tx_without_2pc" => "unknown",
    "queue_exactly_once_without_idempotent_consumer" => "unknown"
  }.freeze

  SCENARIO_EXPECTATIONS = {
    "do_single_actor_sql_linearizable" => {
      status: "checked",
      exit_code: 0,
      checked: true,
      refuted: false,
      concrete_theorem: "concreteDoSingleActorLinearizable"
    },
    "do_idempotent_dedup_and_queue_dlq" => {
      status: "checked",
      exit_code: 0,
      checked: true,
      refuted: false,
      concrete_theorem: "concreteDoIdempotentDedupAndQueueDlq"
    },
    "do_memory_eviction_loss_counterexample" => {
      status: "refuted",
      exit_code: 1,
      checked: false,
      refuted: true,
      concrete_theorem: "concreteDoMemoryEvictionLossCounterexample"
    },
    "queue_unprotected_duplicate_double_charge_counterexample" => {
      status: "refuted",
      exit_code: 1,
      checked: false,
      refuted: true,
      concrete_theorem: "concreteQueueUnprotectedDuplicateDoubleCharge"
    },
    "do_cross_object_partition_fail_closed" => {
      status: "unknown",
      exit_code: 1,
      checked: false,
      refuted: false,
      concrete_theorem: "concreteDoCrossObjectPartitionFailClosed"
    }
  }.freeze

  def self.scenario_results
    @scenario_results ||= begin
      Dir.mktmpdir("w206_test_suite_") do |tmp|
        SCENARIO_EXPECTATIONS.keys.to_h do |scenario|
          spec_path = File.join(tmp, "#{scenario}.json")
          out_dir = File.join(tmp, "out_#{scenario}")
          File.binwrite(spec_path, JSON.generate("scenario" => scenario))
          stdout, stderr, status = Open3.capture3(RbConfig.ruby, TOOL, spec_path, out_dir)
          report_path = File.join(out_dir, "report.json")
          raw = File.binread(report_path).force_encoding("UTF-8")
          cert_path = File.join(out_dir, RailsFormal::CloudflareDoQueues::CERT_FILENAME)
          cert_source = File.exist?(cert_path) ? File.read(cert_path, encoding: "UTF-8") : ""
          [scenario, {
            exit_code: status.exitstatus,
            stdout: stdout.to_s.dup.force_encoding("UTF-8").scrub,
            stderr: stderr.to_s.dup.force_encoding("UTF-8").scrub,
            raw: raw,
            report: JSON.parse(raw),
            certificate_source: cert_source
          }]
        end
      end
    end
  end

  def scenario_results
    self.class.scenario_results
  end

  def refute_sensitive(text, pattern, label)
    refute_match pattern, text.to_s, "#{label} leakage detected"
  end

  def test_lean_module_pure_ascii_clean_and_contains_all_six_theorems
    bytes = File.binread(LEAN_FILE).bytes
    assert_equal 0, bytes.count { |b| b > 127 }, "Lean module must be pure ASCII"

    source = File.binread(LEAN_FILE).force_encoding("UTF-8")
    forbidden = /\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b/
    refute_match forbidden, source, "forbidden Lean token found"

    RailsFormal::CloudflareDoQueues::LEAN_THEOREMS.each do |thm|
      assert_match(/^\s*theorem\s+#{Regexp.escape(thm)}\b/, source, "missing theorem #{thm}")
    end

    stdout, stderr, status = Open3.capture3("lean", LEAN_FILE)
    assert_equal 0, status.exitstatus, "lean exited non-zero: #{stdout} #{stderr}"
    assert_equal "", stdout.to_s.strip, "lean emitted stdout/warnings"
    assert_equal "", stderr.to_s.strip, "lean emitted stderr"
  end

  def test_all_five_scenarios_execute_on_live_wrangler_do_sqlite_and_queues
    results = scenario_results
    assert_equal SCENARIO_EXPECTATIONS.keys.sort, results.keys.sort

    SCENARIO_EXPECTATIONS.each do |scenario, expected|
      entry = results.fetch(scenario)
      report = entry[:report]

      assert_equal expected[:exit_code], entry[:exit_code], "#{scenario} CLI exit code"
      assert_equal scenario, report["scenario"]
      assert_equal expected[:status], report["status"], "#{scenario} status"
      assert_equal expected[:status], report["model_status"], "#{scenario} model_status"
      assert_equal expected[:checked], report["checked"], "#{scenario} checked"
      assert_equal expected[:refuted], report["refuted"], "#{scenario} refuted"
      assert_equal expected[:refuted], report["counterexample"], "#{scenario} counterexample"

      assert_equal true, report["executed_via_wrangler_local"]
      assert_equal "wrangler_dev_local_workerd_do_sqlite_queues", report["runtime_engine"]
      assert_equal "wrangler.cmd", report["wrangler_executable"] if Gem.win_platform?
      assert_match(/\A\d+\.\d+\.\d+/, report["wrangler_version"].to_s)

      EXPECTED_ALWAYS_EMIT.each do |k, v|
        assert_equal v, report[k], "#{scenario} always-emit #{k}"
      end

      cert = report.fetch("certificate")
      assert_equal "proved", cert["status"], "#{scenario} cert status: #{cert['diagnostic']}"
      assert_equal RailsFormal::CloudflareDoQueues::CERT_FILENAME, cert["file"]
      assert_equal expected[:concrete_theorem], cert["concrete_theorem"]
      assert_equal 64, cert["sha256"].to_s.length
      assert_includes entry[:certificate_source], "theorem #{expected[:concrete_theorem]}"
      RailsFormal::CloudflareDoQueues::LEAN_THEOREMS.each do |thm|
        assert_includes entry[:certificate_source], "theorem #{thm}"
      end

      parsed_stdout = JSON.parse(entry[:stdout])
      assert_equal report["status"], parsed_stdout["status"]
    end

    # Scenario 1: concurrent DO SQLite linearizability
    lin = results.fetch("do_single_actor_sql_linearizable")[:report]
    assert_equal 8, lin["concurrent_requests"]
    assert_equal 150, lin["expected_balance"]
    assert_equal 150, lin["observed_sql_balance"]
    assert_equal 8, lin["tx_count"]
    assert_equal 0, lin["lost_updates"]
    assert_equal true, lin["balance_conserved"]
    assert_equal 8, lin["observed_serialized_history"].length

    # Scenario 2: DO SQLite UNIQUE dedup + Queues retry + ack + poison DLQ
    dedup = results.fetch("do_idempotent_dedup_and_queue_dlq")[:report]
    assert_equal true, dedup["direct_dedup_first_applied"]
    assert_equal true, dedup["direct_dedup_duplicates_ignored"]
    assert_equal 3, dedup["queue_enqueued_count"]
    assert_equal 2, dedup["queue_acked_count"]
    assert_equal 1, dedup["queue_dlq_count"]
    assert_equal true, dedup["queue_message_conserved"]
    assert_equal 1, dedup["transient_retry_count"]
    assert_equal 3, dedup["poison_main_attempts"]
    assert_equal true, dedup["poison_routed_to_dlq"]
    assert_equal 75, dedup["expected_balance"]
    assert_equal 75, dedup["observed_sql_balance"]
    assert_equal %w[101 201], dedup["unique_event_keys"]

    # Scenario 3: memory-only DO eviction loss counterexample
    evict = results.fetch("do_memory_eviction_loss_counterexample")[:report]
    assert_equal true, evict["memory_state_lost_on_eviction"]
    assert_equal true, evict["sql_state_survived_eviction"]
    assert_equal 100, evict.dig("memory_only_before_eviction", "mem_cache")
    assert_equal 0, evict.dig("memory_only_after_eviction", "mem_cache")
    assert_equal 0, evict.dig("memory_only_after_eviction", "sql_balance")
    assert_equal 100, evict.dig("sql_persisted_after_eviction", "sql_balance")

    # Scenario 4: unprotected duplicate queue delivery double-charge counterexample
    dup = results.fetch("queue_unprotected_duplicate_double_charge_counterexample")[:report]
    assert_equal 50, dup["charge_delta"]
    assert_equal 100, dup["unprotected_sql_balance"]
    assert_equal 50, dup["protected_sql_balance"]
    assert_equal true, dup["double_charge_observed"]
    assert_equal true, dup["idempotent_single_charge_observed"]

    # Scenario 5: cross-DO distributed tx / global partition fail-closed
    cross = results.fetch("do_cross_object_partition_fail_closed")[:report]
    assert_equal true, cross["fail_closed"]
    assert_equal "unknown", cross["lean_verdict"]
    assert_equal true, cross["distinct_durable_objects_verified"]
    assert_equal false, cross["two_phase_commit_present"]
  end

  def test_zero_pii_uuid_account_id_token_or_home_path_leaks
    home = Dir.home.to_s
    home_forward = home.tr("\\", "/")
    home_escaped = home.gsub("\\", "\\\\")

    scenario_results.each do |scenario, entry|
      assert_equal true, entry[:report]["account_id_redacted"]
      refute entry[:report].key?("account_id"), "#{scenario} must not include account_id key"
      [entry[:raw], entry[:stdout], entry[:stderr], entry[:certificate_source]].each do |text|
        refute_sensitive(text, EMAIL_PATTERN, "#{scenario} email")
        refute_sensitive(text, UUID_PATTERN, "#{scenario} uuid")
        refute_sensitive(text, ACCOUNT_ID_PATTERN, "#{scenario} 32-hex account id")
        refute_sensitive(text, BEARER_PATTERN, "#{scenario} bearer token")
        refute_sensitive(text, WORKERS_DEV_PATTERN, "#{scenario} workers.dev")
        refute_includes text, home, "#{scenario} home path leaked" unless home.empty?
        refute_includes text, home_forward, "#{scenario} forward home path leaked" unless home_forward.empty?
        refute_includes text, home_escaped, "#{scenario} escaped home path leaked" unless home_escaped.empty?
      end
    end
  end

  def test_tampered_lean_certificate_is_rejected
    cert_source = scenario_results.fetch("do_single_actor_sql_linearizable")[:certificate_source]
    tampered = cert_source.sub("= (150 : Int)", "= (999 : Int)")
    refute_equal cert_source, tampered

    Dir.mktmpdir("w206_tamper_") do |dir|
      result = RailsFormal::GenAudit.verify(dir, "tampered_do_queues.lean", tampered)
      assert_equal "unknown", result["status"]
      refute_equal "proved", result["status"]
    end
  end

  def test_cli_exit_code_2_on_bad_args_invalid_json_and_unsupported_scenario
    ruby = RbConfig.ruby
    Dir.mktmpdir("w206_cli_err_") do |dir|
      stdout, _stderr, status = Open3.capture3(ruby, TOOL)
      assert_equal 2, status.exitstatus
      assert_equal "", stdout.strip

      invalid_json = File.join(dir, "bad.json")
      File.write(invalid_json, "{invalid", encoding: "UTF-8")
      _out, _err, status2 = Open3.capture3(ruby, TOOL, invalid_json, File.join(dir, "out_bad"))
      assert_equal 2, status2.exitstatus

      unsupported = File.join(dir, "unsupported.json")
      File.write(unsupported, JSON.generate("scenario" => "nonexistent_scenario"), encoding: "UTF-8")
      _out3, _err3, status3 = Open3.capture3(ruby, TOOL, unsupported, File.join(dir, "out_unsup"))
      assert_equal 2, status3.exitstatus
    end
  end

  def test_no_lingering_wrangler_or_workerd_processes_or_temp_dirs
    # Trigger cached runs first so teardown has completed for all scenarios.
    assert_equal 5, scenario_results.size

    # Also verify direct with_local_worker port shuts down cleanly after block exit.
    captured_port = nil
    RailsFormal::CloudflareDoQueues.with_local_worker do |port|
      captured_port = port
      health = RailsFormal::CloudflareDoQueues.http_get_json(port, "/health")
      assert_equal true, health["ok"]
    end
    refute_nil captured_port

    connection_refused = false
    begin
      http = Net::HTTP.new("127.0.0.1", captured_port)
      http.open_timeout = 1
      http.read_timeout = 1
      http.request(Net::HTTP::Get.new("/health"))
    rescue Errno::ECONNREFUSED, Errno::ECONNRESET, Net::OpenTimeout, Net::ReadTimeout, IOError
      connection_refused = true
    end
    assert_equal true, connection_refused, "workerd listener should be stopped after with_local_worker"

    # Verify zero leftover w206-do-q-worker temp directories in system tmpdir.
    leftover_dirs = Dir.glob(File.join(Dir.tmpdir, "w206-do-q-worker-*"))
    assert_empty leftover_dirs, "leftover temporary wrangler directories found"

    # Verify zero lingering wrangler/workerd processes referencing our worker temp dir.
    if Gem.win_platform?
      ps_cmd = "Get-CimInstance Win32_Process | Where-Object { ($_.Name -eq 'workerd.exe' -or $_.Name -eq 'node.exe') -and $_.CommandLine -like '*w206-do-q-worker-*' } | Measure-Object | Select-Object -ExpandProperty Count"
      out, _err, status = Open3.capture3("powershell.exe", "-NoProfile", "-Command", ps_cmd)
      assert_equal 0, status.exitstatus
      assert_equal 0, out.to_s.strip.to_i, "lingering w206 wrangler/workerd process detected"
    end
  end
end
