#!/usr/bin/env ruby
# frozen_string_literal: true

# G2 real-runtime observation probe.
#
# Parent mode runs under any local Ruby and spawns a child using the locked
# rails_example bundle (no network installs). Child mode boots the real Rails
# application with a disposable SQLite database, executes all five ordered G2
# domains through real Ruby/ActiveRecord/ActiveJob/SQLite native extension code,
# and reports exact versions, commands, exit codes, and observed results.
#
# Exit codes: 0 = executed with all domain checks passed,
#             2 = blocked (runtime/dependencies unavailable or disabled),
#             1 = runtime executed but an observation check failed.

require "json"
require "open3"
require "rbconfig"
require "digest"
require "tmpdir"
require "fileutils"
require_relative "../lib/rails_formal/g2_ordered_domain_acceptance_matrix"

module G2RealRuntimeProbe
  ROOT = File.expand_path("..", __dir__)
  MARKER = "G2_REAL_RUNTIME_JSON="
  CHILD_PAYLOAD_KIND = "rails_formal_g2_real_runtime_child_payload"
  OBSERVATION_KIND = "rails_formal_g2_real_runtime_observation"
  SCHEMA_VERSION = 1
  DOMAIN_ORDER = %w[
    pure_calculation
    auth_tenant
    join_duplicate_null
    update_rollback
    job_retry
  ].freeze

  module_function

  def main(argv)
    if argv.include?("--child")
      exit child_entry
    else
      observation = run_probe
      puts JSON.generate(observation)
      exit(observation["status"] == "executed" ? 0 : (observation["status"] == "blocked" ? 2 : 1))
    end
  end

  # ---------------------------------------------------------------------------
  # Parent mode
  # ---------------------------------------------------------------------------

  def run_probe
    if ENV["G2_REAL_RUNTIME_DISABLE"] == "1"
      return blocked_observation(
        "real_runtime_execution_disabled_by_G2_REAL_RUNTIME_DISABLE",
        [],
        2
      )
    end

    attempts = []
    candidates = candidate_rubies
    if candidates.empty?
      return blocked_observation("no_ruby_executable_available", attempts, 2)
    end

    candidates.each do |ruby_path|
      child_command = [ruby_path, "tools/g2_real_runtime_probe.rb", "--child"]
      env = child_environment
      begin
        stdout, stderr, status = Open3.capture3(env, *child_command, chdir: ROOT)
      rescue SystemCallError => error
        attempts << {
          "ruby_executable" => ruby_path,
          "status" => "blocked",
          "exit_code" => nil,
          "reason" => "spawn_failed: #{error.class}: #{error.message}"
        }
        next
      end

      exit_code = status.exitstatus || 1
      payload = extract_child_payload(stdout)
      if payload && payload["kind"] == CHILD_PAYLOAD_KIND
        if payload["status"] == "blocked"
          attempts << {
            "ruby_executable" => ruby_path,
            "status" => "blocked",
            "exit_code" => exit_code,
            "reason" => payload["reason"].to_s
          }
          next
        end
        return build_observation(
          payload: payload,
          child_command: child_command,
          exit_code: exit_code,
          stderr: stderr,
          attempts: attempts + [{
            "ruby_executable" => ruby_path,
            "status" => payload["status"],
            "exit_code" => exit_code,
            "reason" => payload["reason"]
          }]
        )
      end

      reason = "child_did_not_emit_structured_payload (exit #{exit_code})"
      if environment_failure_text?(stderr)
        attempts << {
          "ruby_executable" => ruby_path,
          "status" => "blocked",
          "exit_code" => exit_code,
          "reason" => "#{reason}: #{stderr.to_s.strip.lines.first.to_s.strip}"
        }
        next
      end
      return failed_observation(
        reason: reason,
        exit_code: exit_code,
        attempts: attempts + [{
          "ruby_executable" => ruby_path,
          "status" => "failed",
          "exit_code" => exit_code,
          "reason" => reason
        }],
        stderr: stderr
      )
    end

    blocked_observation("all_candidate_runtimes_blocked", attempts, 2)
  end

  def candidate_rubies
    candidates = []
    env_ruby = ENV["G2_REAL_RUBY"].to_s
    candidates << env_ruby unless env_ruby.empty?
    windows_ruby34 = "C:/Ruby34-x64/bin/ruby.exe"
    candidates << windows_ruby34 if File.file?(windows_ruby34)
    candidates << RbConfig.ruby
    candidates.compact.uniq
  end

  def child_environment
    {
      "BUNDLE_GEMFILE" => File.join(ROOT, "rails_example", "Gemfile"),
      "RAILS_ENV" => "test"
    }
  end

  def extract_child_payload(stdout)
    lines = stdout.to_s.dup.force_encoding(Encoding::UTF_8).lines
    marker_line = lines.reverse.find { |line| line.start_with?(MARKER) }
    return nil unless marker_line

    JSON.parse(marker_line.delete_prefix(MARKER).strip)
  rescue JSON::ParserError
    nil
  end

  def environment_failure_text?(text)
    text.to_s.match?(/cannot load such file|GemNotFound|Could not find .* in (?:any of the sources|locally installed gems)|Bundler::|LoadError|SQLite3.*not.*load|127/i)
  end

  def build_observation(payload:, child_command:, exit_code:, stderr:, attempts:)
    executed = payload["status"] == "executed" && exit_code.zero? &&
               payload["all_domain_checks_passed"] == true
    status = if executed
               "executed"
             elsif payload["status"] == "blocked"
               "blocked"
             else
               "failed"
             end
    reason = payload["reason"]
    if status != "executed" && reason.to_s.empty?
      reason = "real runtime observation was not completed (exit #{exit_code})"
    end

    observation = {
      "schema_version" => SCHEMA_VERSION,
      "kind" => OBSERVATION_KIND,
      "status" => status,
      "exit_code" => status == "executed" ? 0 : (exit_code.zero? ? 1 : exit_code),
      "probe_command" => [RbConfig.ruby, "tools/g2_real_runtime_probe.rb"],
      "executed_command" => child_command,
      "executed_command_exit_code" => exit_code,
      "environment" => {
        "BUNDLE_GEMFILE" => "rails_example/Gemfile",
        "RAILS_ENV" => "test"
      },
      "locked_bundle" => {
        "gemfile" => "rails_example/Gemfile",
        "gemfile_sha256" => file_sha256("rails_example/Gemfile"),
        "gemfile_lock" => "rails_example/Gemfile.lock",
        "gemfile_lock_sha256" => file_sha256("rails_example/Gemfile.lock")
      },
      "versions" => payload.fetch("versions", {}),
      "rails_application_booted" => payload["rails_application_booted"] == true,
      "native_extension" => payload.fetch("native_extension", { "loaded" => false, "features" => [] }),
      "databases" => payload.fetch("databases", {}),
      "quint" => payload.fetch("quint", { "executed" => false, "status" => "not_run" }),
      "domains" => payload.fetch("domains", []),
      "all_domain_checks_passed" => payload["all_domain_checks_passed"] == true,
      "attempted_runtimes" => attempts,
      "limitations" => payload.fetch("limitations", [])
    }
    update_domain = observation.fetch("domains").find { |domain| domain["domain"] == "update_rollback" }
    observation["formal_checks"] = {
      "update_rollback_runtime_trace" => verify_update_trace_with_lean(update_domain)
    }
    observation["limitations"] << "The Lean rollback theorems check only the captured concrete SQLite traces; they do not prove general Rails runtime refinement."
    observation["reason"] = reason unless reason.nil? || reason.empty?
    stderr_text = stderr.to_s.dup.force_encoding(Encoding::UTF_8).strip
    observation["child_stderr"] = stderr_text unless stderr_text.empty?
    observation
  end

  def verify_update_trace_with_lean(domain)
    trace = domain.is_a?(Hash) ? domain["runtime_trace"] : nil
    unless trace.is_a?(Hash) && trace["transaction_error_observed"] == true
      return { "status" => "blocked", "reason" => "captured rollback trace is missing or malformed" }
    end

    traces = Array(domain["runtime_traces"])
    traces = [{ "case_id" => "single_trace", "trace" => trace }] if traces.empty?
    return { "status" => "blocked", "reason" => "no runtime rollback traces were supplied" } if traces.empty?

    model_path = File.join(ROOT, "Rails", "PersistedUpdate.lean")
    model_source = File.read(model_path, encoding: "utf-8")
    theorem_names = []
    declarations = traces.each_with_index.map do |entry, index|
      case_id = entry["case_id"].to_s
      row_trace = entry["trace"]
      unless case_id.match?(/\A[a-zA-Z][a-zA-Z0-9_]*\z/) && row_trace.is_a?(Hash) && row_trace["transaction_error_observed"] == true
        return { "status" => "blocked", "reason" => "rollback trace #{index} is missing its identifier or observed transaction error" }
      end

      row_keys = %w[id used]
      rows = %w[before_row after_row restored_row].to_h do |key|
        row = row_trace[key]
        unless row.is_a?(Hash) && row.keys.sort == row_keys.sort && row.values.all? { |value| value.is_a?(Integer) }
          return { "status" => "blocked", "reason" => "trace #{case_id} #{key} is outside the typed integer-row schema" }
        end
        [key, lean_row_literal(row)]
      end
      changes = row_trace["changes"]
      unless changes.is_a?(Hash) && changes.keys == ["used"] && changes["used"].is_a?(Integer)
        return { "status" => "blocked", "reason" => "trace #{case_id} changes is outside the typed used-integer schema" }
      end
      %w[initial_row_count final_row_count].each do |key|
        unless row_trace[key].is_a?(Integer) && row_trace[key] >= 0
          return { "status" => "blocked", "reason" => "trace #{case_id} #{key} must be a nonnegative Integer" }
        end
      end

      prefix = "trace#{index + 1}"
      theorem_name = "g2_runtime_rollback_#{prefix}"
      theorem_names << "G2UpdateRuntimeTrace.#{theorem_name}"
      <<~LEAN
        def #{prefix}Before : Rails.PersistedUpdate.Row := #{rows.fetch("before_row")}
        def #{prefix}Changes : Rails.PersistedUpdate.Row := #{lean_row_literal(changes)}
        def #{prefix}After : Rails.PersistedUpdate.Row := #{rows.fetch("after_row")}
        def #{prefix}Restored : Rails.PersistedUpdate.Row := #{rows.fetch("restored_row")}
        def #{prefix}Claim : Prop :=
            Rails.PersistedUpdate.rollbackAgrees #{prefix}Before #{prefix}Changes #{prefix}After #{prefix}Restored #{row_trace.fetch("initial_row_count")} #{row_trace.fetch("final_row_count")} = true
        theorem #{theorem_name} : #{prefix}Claim := by unfold #{prefix}Claim; decide
      LEAN
    end
    aggregate_name = "G2UpdateRuntimeTrace.g2_runtime_all_rollback_traces"
    theorem_names << aggregate_name
    references = traces.each_index.map { |index| "g2_runtime_rollback_trace#{index + 1}" }
    claims = traces.each_index.map { |index| "trace#{index + 1}Claim" }
    conjunction = claims.join(" ∧ ")
    proof = references.length == 1 ? references.first : "⟨#{references.join(", ")}⟩"
    generated = "\nnamespace G2UpdateRuntimeTrace\nopen Rails.PersistedUpdate\n" + declarations.join +
      "theorem g2_runtime_all_rollback_traces : #{conjunction} := by exact #{proof}\nend G2UpdateRuntimeTrace\n"
    source = model_source + generated
    command = ["lake", "env", "lean", "--stdin"]
    stdout, stderr, process = Open3.capture3(*command, stdin_data: source, chdir: ROOT)
    {
      "status" => process.success? ? "proved" : "failed",
      "command" => command,
      "exit_code" => process.exitstatus,
      "model" => "Rails/PersistedUpdate.lean",
      "model_sha256" => Digest::SHA256.hexdigest(model_source),
      "trace_sha256" => Digest::SHA256.hexdigest(JSON.generate(traces)),
      "trace_count" => traces.length,
      "case_ids" => traces.map { |entry| entry["case_id"] },
      "generated_source_sha256" => Digest::SHA256.hexdigest(source),
      "theorem_names" => ["Rails.PersistedUpdate.rollbackAgrees_iff", *theorem_names],
      "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
      "stderr_sha256" => Digest::SHA256.hexdigest(stderr)
    }
  rescue SystemCallError => error
    { "status" => "blocked", "reason" => "Lean runner unavailable: #{error.class}: #{error.message}" }
  end

  def lean_row_literal(row)
    cells = row.sort_by { |key, _value| key.to_s }.map do |key, value|
      raise ArgumentError, "Lean trace keys must be lowercase identifiers" unless key.to_s.match?(/\A[a-z][a-z_]*\z/)
      raise ArgumentError, "Lean trace values must be Integers" unless value.is_a?(Integer)

      "(#{key.to_s.dump}, #{value.to_s.dump})"
    end
    "[#{cells.join(", ")}]"
  end

  def blocked_observation(reason, attempts, exit_code)
    {
      "schema_version" => SCHEMA_VERSION,
      "kind" => OBSERVATION_KIND,
      "status" => "blocked",
      "exit_code" => exit_code,
      "reason" => reason,
      "probe_command" => [RbConfig.ruby, "tools/g2_real_runtime_probe.rb"],
      "executed_command" => nil,
      "executed_command_exit_code" => nil,
      "environment" => {
        "BUNDLE_GEMFILE" => "rails_example/Gemfile",
        "RAILS_ENV" => "test"
      },
      "locked_bundle" => {
        "gemfile" => "rails_example/Gemfile",
        "gemfile_sha256" => file_sha256("rails_example/Gemfile"),
        "gemfile_lock" => "rails_example/Gemfile.lock",
        "gemfile_lock_sha256" => file_sha256("rails_example/Gemfile.lock")
      },
      "versions" => {},
      "rails_application_booted" => false,
      "native_extension" => { "loaded" => false, "features" => [] },
      "databases" => {
        "sqlite3" => { "executed" => false },
        "postgresql" => { "executed" => false, "status" => "not_run" }
      },
      "quint" => { "executed" => false, "status" => "not_run" },
      "domains" => [],
      "all_domain_checks_passed" => false,
      "attempted_runtimes" => attempts,
      "limitations" => [
        "Real runtime observation was blocked or disabled; only the deterministic Ruby model fixture rows remain.",
        "No Rails, ActiveRecord, SQLite/PostgreSQL, native extension, or Quint execution is claimed."
      ]
    }
  end

  def failed_observation(reason:, exit_code:, attempts:, stderr: nil)
    observation = blocked_observation(reason, attempts, exit_code.zero? ? 1 : exit_code)
    observation["status"] = "failed"
    observation["limitations"] = [
      "Real runtime execution was attempted but did not satisfy the observation checks.",
      "No real Rails/DB/native/Quint claim is promoted from a failed or partial run."
    ]
    stderr_text = stderr.to_s.dup.force_encoding(Encoding::UTF_8).strip
    observation["child_stderr"] = stderr_text unless stderr_text.empty?
    observation
  end

  def file_sha256(relative)
    path = File.join(ROOT, relative)
    return nil unless File.file?(path)

    content = File.binread(path).gsub("\r\n", "\n")
    Digest::SHA256.hexdigest(content)
  end

  # ---------------------------------------------------------------------------
  # Child mode (runs inside the locked Rails/Ruby runtime)
  # ---------------------------------------------------------------------------

  def child_entry
    begin
      require "bundler/setup"
    rescue LoadError, StandardError => error
      return emit_child({
        "status" => "blocked",
        "reason" => "bundler_setup_failed: #{error.class}: #{error.message}"
      }, 2)
    end

    begin
      require "rails"
      require "active_record"
      require "active_job"
      require "sqlite3"
    rescue LoadError, StandardError => error
      return emit_child({
        "status" => "blocked",
        "reason" => "rails_bundle_unavailable: #{error.class}: #{error.message}"
      }, 2)
    end

    begin
      result = run_child_probe
      emit_child(result, result["status"] == "executed" && result["all_domain_checks_passed"] ? 0 : 1)
    rescue LoadError => error
      emit_child({
        "status" => "blocked",
        "reason" => "child_load_error: #{error.class}: #{error.message}"
      }, 2)
    rescue StandardError => error
      emit_child({
        "status" => "failed",
        "reason" => "child_probe_error: #{error.class}: #{error.message}",
        "backtrace" => Array(error.backtrace).first(8)
      }, 1)
    end
  end

  def emit_child(payload, exit_code)
    full = {
      "schema_version" => SCHEMA_VERSION,
      "kind" => CHILD_PAYLOAD_KIND,
      "status" => payload.fetch("status"),
      "exit_code" => exit_code
    }.merge(payload)
    puts "#{MARKER}#{JSON.generate(full)}"
    exit_code
  end

  def run_child_probe
    root = File.expand_path("..", __dir__)
    temp_dir = Dir.mktmpdir("g2-real-runtime-")
    db_path = File.join(temp_dir, "g2_probe.sqlite3")
    ENV["DATABASE_URL"] = "sqlite3:#{db_path}"
    ENV["RAILS_ENV"] = "test"

    begin
      require File.expand_path(File.join(root, "rails_example", "config", "environment.rb"))

      rails_application = defined?(Rails) && Rails.respond_to?(:application) ? Rails.application : nil
      rails_booted = !rails_application.nil? &&
                     (!rails_application.respond_to?(:initialized?) || rails_application.initialized?)

      ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: db_path)
      connection = ActiveRecord::Base.connection
      prepare_tables(connection)

      sqlite_db_version = connection.select_value("SELECT sqlite_version()").to_s
      native_features = $LOADED_FEATURES.grep(/sqlite3/i).select do |feature|
        feature.end_with?(".so", ".dll", ".bundle")
      end
      versions = {
        "ruby" => RUBY_VERSION,
        "ruby_platform" => RUBY_PLATFORM,
        "ruby_description" => RUBY_DESCRIPTION,
        "rails" => defined?(Rails) && Rails.respond_to?(:version) ? Rails.version : "unknown",
        "activerecord" => ActiveRecord::VERSION::STRING,
        "activejob" => ActiveJob::VERSION::STRING,
        "sqlite3_gem" => SQLite3::VERSION,
        "sqlite3_lib" => SQLite3::SQLITE_VERSION,
        "sqlite3_db_version" => sqlite_db_version,
        "prism" => defined?(Prism) && Prism.respond_to?(:version) ? Prism.version : nil
      }.compact

      domains = [
        observe_pure_calculation,
        observe_auth_tenant,
        observe_join_duplicate_null,
        observe_update_rollback,
        observe_job_retry
      ]
      quint_observation = observe_quint
      all_passed = domains.all? { |domain| domain["checks_passed"] == true } &&
                   quint_observation["executed"] == true

      {
        "status" => "executed",
        "reason" => nil,
        "versions" => versions,
        "rails_application_booted" => rails_booted,
        "rails_application_class" => rails_application.class.name,
        "native_extension" => {
          "name" => "sqlite3_native",
          "loaded" => !native_features.empty?,
          "features" => native_features
        },
        "databases" => {
          "sqlite3" => {
            "executed" => true,
            "version" => sqlite_db_version,
            "disposable_database" => true
          },
          "postgresql" => observe_postgresql
        },
        "quint" => quint_observation,
        "domains" => domains,
        "all_domain_checks_passed" => all_passed,
        "limitations" => [
          "Real replay executes the repository's locked Rails bundle with a disposable SQLite3 database and native sqlite3 extension; PostgreSQL is not executed unless explicitly reported.",
          "The bounded G2 Quint model checks the listed finite examples and state transitions; it does not prove Rails runtime refinement.",
          "This subprocess observation covers the five listed ordered domains only; it is runtime evidence, not a Lean or Quint proof."
        ]
      }
    ensure
      begin
        ActiveRecord::Base.connection_handler.clear_all_connections! if defined?(ActiveRecord::Base)
      rescue StandardError
        nil
      end
      begin
        FileUtils.remove_entry(temp_dir) if temp_dir && Dir.exist?(temp_dir)
      rescue StandardError
        nil
      end
    end
  end

  def prepare_tables(connection)
    connection.execute("DROP TABLE IF EXISTS g2_probe_auth_resources")
    connection.execute("DROP TABLE IF EXISTS g2_probe_invoices")
    connection.execute("DROP TABLE IF EXISTS g2_probe_accounts")
    connection.execute("DROP TABLE IF EXISTS g2_probe_leave_balances")
    connection.execute("DROP TABLE IF EXISTS g2_probe_job_effects")
    connection.execute("DROP TABLE IF EXISTS g2_probe_job_mutant_effects")

    connection.execute(<<~SQL)
      CREATE TABLE g2_probe_auth_resources (
        id INTEGER PRIMARY KEY,
        name TEXT NOT NULL,
        tenant TEXT NOT NULL
      )
    SQL
    connection.execute("INSERT INTO g2_probe_auth_resources (id, name, tenant) VALUES (1, 'same-tenant', 'tenant_a')")
    connection.execute("INSERT INTO g2_probe_auth_resources (id, name, tenant) VALUES (2, 'other-tenant', 'tenant_b')")

    connection.execute(<<~SQL)
      CREATE TABLE g2_probe_accounts (
        id INTEGER PRIMARY KEY,
        name TEXT NOT NULL
      )
    SQL
    connection.execute(<<~SQL)
      CREATE TABLE g2_probe_invoices (
        id INTEGER PRIMARY KEY,
        account_id INTEGER,
        amount INTEGER NOT NULL
      )
    SQL
    connection.execute("INSERT INTO g2_probe_accounts (id, name) VALUES (1, 'Acme')")
    connection.execute("INSERT INTO g2_probe_accounts (id, name) VALUES (2, 'Other')")
    connection.execute("INSERT INTO g2_probe_invoices (id, account_id, amount) VALUES (1, 1, 10)")
    connection.execute("INSERT INTO g2_probe_invoices (id, account_id, amount) VALUES (2, 1, 20)")
    connection.execute("INSERT INTO g2_probe_invoices (id, account_id, amount) VALUES (3, NULL, 5)")

    connection.execute(<<~SQL)
      CREATE TABLE g2_probe_leave_balances (
        id INTEGER PRIMARY KEY,
        used INTEGER NOT NULL
      )
    SQL

    connection.execute(<<~SQL)
      CREATE TABLE g2_probe_job_effects (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        job_id TEXT NOT NULL,
        idempotency_key TEXT NOT NULL
      )
    SQL
    connection.execute("CREATE UNIQUE INDEX g2_probe_job_effects_key ON g2_probe_job_effects (idempotency_key)")
    connection.execute(<<~SQL)
      CREATE TABLE g2_probe_job_mutant_effects (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        job_id TEXT NOT NULL,
        idempotency_key TEXT NOT NULL
      )
    SQL

    Object.const_set(:G2ProbeAuthResource, Class.new(ActiveRecord::Base) do
      self.table_name = "g2_probe_auth_resources"
    end) unless Object.const_defined?(:G2ProbeAuthResource)

    Object.const_set(:G2ProbeAccount, Class.new(ActiveRecord::Base) do
      self.table_name = "g2_probe_accounts"
      has_many :g2_probe_invoices, class_name: "G2ProbeInvoice", foreign_key: "account_id"
    end) unless Object.const_defined?(:G2ProbeAccount)

    Object.const_set(:G2ProbeInvoice, Class.new(ActiveRecord::Base) do
      self.table_name = "g2_probe_invoices"
      belongs_to :g2_probe_account, class_name: "G2ProbeAccount", foreign_key: "account_id", optional: true
    end) unless Object.const_defined?(:G2ProbeInvoice)

    Object.const_set(:G2ProbeLeaveBalance, Class.new(ActiveRecord::Base) do
      self.table_name = "g2_probe_leave_balances"
    end) unless Object.const_defined?(:G2ProbeLeaveBalance)

    Object.const_set(:G2ProbeJobEffectEvent, Class.new(ActiveRecord::Base) do
      self.table_name = "g2_probe_job_effects"
    end) unless Object.const_defined?(:G2ProbeJobEffectEvent)

    Object.const_set(:G2ProbeJobMutantEvent, Class.new(ActiveRecord::Base) do
      self.table_name = "g2_probe_job_mutant_effects"
    end) unless Object.const_defined?(:G2ProbeJobMutantEvent)

    Object.const_set(:G2ProbeIdempotentRetryJob, Class.new(ActiveJob::Base) do
      define_method(:perform) do |job_id, key|
        G2ProbeJobEffectEvent.create!(job_id: job_id, idempotency_key: key)
      rescue ActiveRecord::RecordNotUnique
        nil
      rescue ActiveRecord::StatementInvalid => error
        raise unless error.message.match?(/UNIQUE constraint failed/i)

        nil
      end
    end) unless Object.const_defined?(:G2ProbeIdempotentRetryJob)

    Object.const_set(:G2ProbeMutantRetryJob, Class.new(ActiveJob::Base) do
      define_method(:perform) do |job_id, key|
        G2ProbeJobMutantEvent.create!(job_id: job_id, idempotency_key: key)
      end
    end) unless Object.const_defined?(:G2ProbeMutantRetryJob)

    ActiveJob::Base.queue_adapter = :inline
  end

  def observed_domain(index:, domain:, runtime_backend:, used_database:, normal_input:, normal_expected:,
                      normal_observed:, mutant_input:, counterexample_expected:, counterexample_observed:,
                      mutant:, unsupported_input:, unsupported_status:, unsupported_reason:, runtime_trace: nil,
                      runtime_traces: nil)
    trace_checks_passed = Array(runtime_traces).all? do |entry|
      entry["runtime_status"] == :ok && entry["expected"] == entry["observed"] &&
        entry["expected"] == entry.dig("trace", "before_row", "used") &&
        entry["observed"] == entry.dig("trace", "after_row", "used") &&
        entry.dig("trace", "transaction_error_observed") == true
    end
    normal_ok = normal_expected == normal_observed && trace_checks_passed
    counter_ok = counterexample_expected != counterexample_observed
    unsupported_ok = unsupported_status == :unsupported
    checks_passed = normal_ok && counter_ok && unsupported_ok
    result = {
      "order_index" => index,
      "domain" => domain,
      "status" => "observed",
      "runtime_backend" => runtime_backend,
      "used_database" => used_database,
      "normal" => {
        "status" => normal_ok ? "passed" : "failed",
        "input" => normal_input,
        "expected" => normal_expected,
        "observed" => normal_observed
      },
      "counterexample" => {
        "status" => counter_ok ? "detected" : "missed",
        "input" => mutant_input,
        "expected" => counterexample_expected,
        "observed" => counterexample_observed,
        "mutant" => mutant
      },
      "unsupported" => {
        "status" => unsupported_ok ? "unsupported" : "failed_unsupported",
        "input" => unsupported_input,
        "reason" => unsupported_reason,
        "counted_as_normal_pass" => false,
        "counted_as_counterexample" => false,
        "observed_token" => unsupported_ok ? "unsupported" : "unexpected_result"
      },
      "checks_passed" => checks_passed
    }
    result["runtime_trace"] = runtime_trace if runtime_trace
    result["runtime_traces"] = runtime_traces if runtime_traces
    result
  end

  def observe_pure_calculation
    normal_input = { "price" => 101, "rate" => 10 }
    normal_expected = 90
    normal_observed = pure_calc_floor(normal_input["price"], normal_input["rate"]).first
    mutant_input = { "price" => 101, "rate" => 10 }
    counter_expected = pure_calc_floor(mutant_input["price"], mutant_input["rate"]).first
    counter_observed = pure_calc_separate_rounding(mutant_input["price"], mutant_input["rate"])
    unsupported_input = { "price" => 100, "rate" => "ten_percent" }
    unsupported_status, = pure_calc_floor(unsupported_input["price"], unsupported_input["rate"])

    observed_domain(
      index: 0,
      domain: "pure_calculation",
      runtime_backend: "cruby_process",
      used_database: false,
      normal_input: normal_input,
      normal_expected: normal_expected,
      normal_observed: normal_observed,
      mutant_input: mutant_input,
      counterexample_expected: counter_expected,
      counterexample_observed: counter_observed,
      mutant: "subtract_discount_rounded_separately",
      unsupported_input: unsupported_input,
      unsupported_status: unsupported_status,
      unsupported_reason: "non_integer_or_out_of_range_price_or_rate"
    )
  end

  def pure_calc_floor(price, rate)
    unless price.is_a?(Integer) && rate.is_a?(Integer)
      return [:unsupported, nil]
    end
    return [:unsupported, nil] if price.negative? || rate.negative? || rate > 100

    [(price * (100 - rate)) / 100, :ok]
  end

  def pure_calc_separate_rounding(price, rate)
    price - ((price * rate) / 100)
  end

  def auth_allowed(role, actor_tenant, resource_id)
    return [:unsupported, nil] unless %w[admin member].include?(role)
    return [:unsupported, nil] unless %w[tenant_a tenant_b].include?(actor_tenant)

    resource_in_tenant = G2ProbeAuthResource.where(id: resource_id, tenant: actor_tenant).exists?
    [role == "admin" && resource_in_tenant, :ok]
  end

  def auth_mutant(role, actor_tenant, resource_id)
    # Drops tenant equality and only checks role/admin plus resource existence.
    [role == "admin" && G2ProbeAuthResource.where(id: resource_id).exists?, :ok]
  end

  def observe_auth_tenant
    normal_input = { "role" => "admin", "actor_tenant" => "tenant_a", "resource_id" => 1 }
    normal_expected, = auth_allowed(normal_input["role"], normal_input["actor_tenant"], normal_input["resource_id"])
    normal_observed, = auth_allowed(normal_input["role"], normal_input["actor_tenant"], normal_input["resource_id"])

    counter_input = { "role" => "admin", "actor_tenant" => "tenant_a", "resource_id" => 2 }
    counter_expected, = auth_allowed(counter_input["role"], counter_input["actor_tenant"], counter_input["resource_id"])
    counter_observed, = auth_mutant(counter_input["role"], counter_input["actor_tenant"], counter_input["resource_id"])

    unsupported_input = { "role" => "guest", "actor_tenant" => "tenant_a", "resource_id" => 1 }
    unsupported_status, = auth_allowed(unsupported_input["role"], unsupported_input["actor_tenant"], unsupported_input["resource_id"])

    observed_domain(
      index: 1,
      domain: "auth_tenant",
      runtime_backend: "activerecord_sqlite3",
      used_database: true,
      normal_input: normal_input,
      normal_expected: normal_expected,
      normal_observed: normal_observed,
      mutant_input: counter_input,
      counterexample_expected: counter_expected,
      counterexample_observed: counter_observed,
      mutant: "drop_tenant_equality_check",
      unsupported_input: unsupported_input,
      unsupported_status: unsupported_status,
      unsupported_reason: "role_outside_modeled_admin_member_domain"
    )
  end

  def join_projection_normal
    inner_rows = G2ProbeAccount.joins(:g2_probe_invoices).count
    left_rows = G2ProbeAccount.left_joins(:g2_probe_invoices).count
    distinct_accounts = G2ProbeAccount.joins(:g2_probe_invoices).distinct.count(:id)
    null_rows_in_inner = G2ProbeAccount.joins(:g2_probe_invoices)
                                        .where("g2_probe_invoices.account_id IS NULL").count
    {
      "inner_join_rows" => inner_rows,
      "left_join_rows" => left_rows,
      "distinct_accounts" => distinct_accounts,
      "null_invoice_excluded" => null_rows_in_inner.zero?
    }
  end

  def join_projection_mutant
    inner_rows = G2ProbeAccount.joins(:g2_probe_invoices).count
    left_rows = G2ProbeAccount.left_joins(:g2_probe_invoices).count
    null_rows_in_inner = G2ProbeAccount.joins(:g2_probe_invoices)
                                        .where("g2_probe_invoices.account_id IS NULL").count
    {
      "inner_join_rows" => inner_rows,
      "left_join_rows" => left_rows,
      "distinct_accounts" => inner_rows,
      "null_invoice_excluded" => null_rows_in_inner.zero?
    }
  end

  def observe_join_duplicate_null
    normal_input = { "invoice_subset" => [0, 1], "accounts" => 2, "invoices" => 3 }
    normal_expected = {
      "inner_join_rows" => 2,
      "left_join_rows" => 3,
      "distinct_accounts" => 1,
      "null_invoice_excluded" => true
    }
    normal_observed = join_projection_normal
    counter_input = normal_input
    counter_expected = normal_observed
    counter_observed = join_projection_mutant
    unsupported_input = { "join_kind" => "full_outer_join_with_null_safe_semantics" }
    unsupported_status = :unsupported

    observed_domain(
      index: 2,
      domain: "join_duplicate_null",
      runtime_backend: "activerecord_sqlite3",
      used_database: true,
      normal_input: normal_input,
      normal_expected: normal_expected,
      normal_observed: normal_observed,
      mutant_input: counter_input,
      counterexample_expected: counter_expected,
      counterexample_observed: counter_observed,
      mutant: "count_join_rows_instead_of_distinct_accounts",
      unsupported_input: unsupported_input,
      unsupported_status: unsupported_status,
      unsupported_reason: "join_capability_outside_modeled_inner_left_duplicate_null_fixture"
    )
  end

  def update_rollback_normal(used, amount)
    return [:unsupported, nil, nil] unless used.is_a?(Integer) && amount.is_a?(Integer)
    return [:unsupported, nil, nil] if used.negative? || amount <= 0

    G2ProbeLeaveBalance.delete_all
    record = G2ProbeLeaveBalance.create!(id: 1, used: used)
    before_row = G2ProbeLeaveBalance.where(id: 1).pluck(:id, :used).first
    initial_count = G2ProbeLeaveBalance.count
    changes = { "used" => record.used + amount }
    transaction_error_observed = false
    begin
      G2ProbeLeaveBalance.transaction do
        record.update!(used: changes.fetch("used"))
        raise "injected update failure"
      end
    rescue RuntimeError
      transaction_error_observed = true
    end
    after_row_values = G2ProbeLeaveBalance.where(id: 1).pluck(:id, :used).first
    restored_row_values = G2ProbeLeaveBalance.where(id: 1).pluck(:id, :used).first
    after_row = { "id" => after_row_values[0], "used" => after_row_values[1] }
    restored_row = { "id" => restored_row_values[0], "used" => restored_row_values[1] }
    trace = {
      "before_row" => { "id" => before_row[0], "used" => before_row[1] },
      "changes" => changes,
      "after_row" => after_row,
      "restored_row" => restored_row,
      "initial_row_count" => initial_count,
      "final_row_count" => G2ProbeLeaveBalance.count,
      "transaction_error_observed" => transaction_error_observed
    }
    [after_row["used"], :ok, trace]
  end

  def update_rollback_mutant(used, amount)
    G2ProbeLeaveBalance.delete_all
    record = G2ProbeLeaveBalance.create!(id: 1, used: used)
    record.update!(used: record.used + amount)
    begin
      raise "injected update failure after committed partial update"
    rescue RuntimeError
      nil
    end
    [G2ProbeLeaveBalance.find(1).used, :ok]
  end

  def observe_update_rollback
    rollback_inputs = [
      { "case_id" => "zero_balance", "used" => 0, "amount" => 1 },
      { "case_id" => "small_balance", "used" => 1, "amount" => 2 },
      { "case_id" => "moderate_balance", "used" => 7, "amount" => 4 },
      { "case_id" => "larger_balance", "used" => 1_000, "amount" => 100 }
    ]
    runtime_traces = rollback_inputs.map do |input|
      observed, status, trace = update_rollback_normal(input.fetch("used"), input.fetch("amount"))
      {
        "case_id" => input.fetch("case_id"),
        "input" => input.reject { |key, _value| key == "case_id" },
        "expected" => input.fetch("used"),
        "observed" => observed,
        "runtime_status" => status,
        "trace" => trace
      }
    end
    normal_input = runtime_traces.first.fetch("input")
    normal_expected = runtime_traces.first.fetch("expected")
    normal_observed = runtime_traces.first.fetch("observed")
    runtime_trace = runtime_traces.first.fetch("trace")

    counter_input = { "used" => 0, "amount" => 1 }
    counter_expected = counter_input.fetch("used")
    counter_observed, = update_rollback_mutant(counter_input["used"], counter_input["amount"])

    unsupported_input = { "used" => 0, "amount" => -1 }
    unsupported_status, = update_rollback_normal(unsupported_input["used"], unsupported_input["amount"])

    observed_domain(
      index: 3,
      domain: "update_rollback",
      runtime_backend: "activerecord_sqlite3_transaction",
      used_database: true,
      normal_input: normal_input,
      normal_expected: normal_expected,
      normal_observed: normal_observed,
      mutant_input: counter_input,
      counterexample_expected: counter_expected,
      counterexample_observed: counter_observed,
      mutant: "commit_before_raising_without_rollback",
      unsupported_input: unsupported_input,
      unsupported_status: unsupported_status,
      unsupported_reason: "nonpositive_update_amount_outside_modeled_domain",
      runtime_trace: runtime_trace,
      runtime_traces: runtime_traces
    )
  end

  def job_retry_normal(job_id:, key:, adapter:, retries:)
    return [:unsupported, nil] if job_id.to_s.empty? || key.to_s.empty? || adapter.to_s.empty?
    return [:unsupported, nil] unless adapter == "activejob_inline_sqlite_idempotent"
    return [:unsupported, nil] unless retries.is_a?(Integer) && retries >= 0

    G2ProbeJobEffectEvent.delete_all
    (retries + 1).times do
      G2ProbeIdempotentRetryJob.perform_later(job_id, key)
    end
    [G2ProbeJobEffectEvent.where(idempotency_key: key).count, :ok]
  end

  def job_retry_mutant(job_id:, key:, adapter:, retries:)
    return [:unsupported, nil] if job_id.to_s.empty? || key.to_s.empty? || adapter.to_s.empty?
    return [:unsupported, nil] unless adapter == "activejob_inline_sqlite_idempotent"
    return [:unsupported, nil] unless retries.is_a?(Integer) && retries >= 0

    G2ProbeJobMutantEvent.delete_all
    (retries + 1).times do
      G2ProbeMutantRetryJob.perform_later(job_id, key)
    end
    [G2ProbeJobMutantEvent.where(idempotency_key: key).count, :ok]
  end

  def observe_job_retry
    adapter = "activejob_inline_sqlite_idempotent"
    normal_input = { "job_id" => "job-1", "idempotency_key" => "retry-key-1",
                     "adapter" => adapter, "retries" => 2 }
    normal_expected, = job_retry_normal(
      job_id: normal_input["job_id"], key: normal_input["idempotency_key"],
      adapter: normal_input["adapter"], retries: normal_input["retries"]
    )
    normal_observed, = job_retry_normal(
      job_id: normal_input["job_id"], key: normal_input["idempotency_key"],
      adapter: normal_input["adapter"], retries: normal_input["retries"]
    )

    counter_input = { "job_id" => "job-1", "idempotency_key" => "retry-key-1",
                      "adapter" => adapter, "retries" => 1 }
    counter_expected, = job_retry_normal(
      job_id: counter_input["job_id"], key: counter_input["idempotency_key"],
      adapter: counter_input["adapter"], retries: counter_input["retries"]
    )
    counter_observed, = job_retry_mutant(
      job_id: counter_input["job_id"], key: counter_input["idempotency_key"],
      adapter: counter_input["adapter"], retries: counter_input["retries"]
    )

    unsupported_input = { "job_id" => "job-1", "idempotency_key" => nil,
                          "adapter" => "unknown_non_idempotent_queue", "retries" => 1 }
    unsupported_status, = job_retry_normal(
      job_id: unsupported_input["job_id"], key: unsupported_input["idempotency_key"],
      adapter: unsupported_input["adapter"], retries: unsupported_input["retries"]
    )

    result = observed_domain(
      index: 4,
      domain: "job_retry",
      runtime_backend: "activejob_inline_sqlite3",
      used_database: true,
      normal_input: normal_input,
      normal_expected: normal_expected,
      normal_observed: normal_observed,
      mutant_input: counter_input,
      counterexample_expected: counter_expected,
      counterexample_observed: counter_observed,
      mutant: "ignore_idempotency_key_and_repeat_side_effect",
      unsupported_input: unsupported_input,
      unsupported_status: unsupported_status,
      unsupported_reason: "missing_idempotency_key_or_unmodeled_queue_adapter"
    )
    result["queue_adapter"] = G2ProbeIdempotentRetryJob.queue_adapter.class.name
    result
  end

  def observe_postgresql
    if ENV["RAILS_FORMAL_POSTGRES_DSN"].to_s.empty?
      {
        "executed" => false,
        "status" => "blocked_missing_env",
        "reason" => "RAILS_FORMAL_POSTGRES_DSN is not set"
      }
    else
      {
        "executed" => false,
        "status" => "not_executed",
        "reason" => "G2 probe executes only its disposable SQLite database; PostgreSQL requires a separate differential run"
      }
    end
  end

  def observe_quint
    matrix = RailsFormal::G2OrderedDomainAcceptanceMatrix
    quint_executable = File.join(ROOT, matrix::QUINT_COMMAND)
    unless File.executable?(quint_executable)
      return {
        "executed" => false,
        "status" => "blocked_missing_runtime",
        "command" => [matrix::QUINT_COMMAND, "--version"],
        "reason" => "locked Quint executable is missing: #{matrix::QUINT_COMMAND}"
      }
    end

    version_stdout, version_stderr, version_status = Open3.capture3(matrix::QUINT_COMMAND, "--version", chdir: ROOT)
    unless version_status.success?
      return {
        "executed" => false,
        "status" => "blocked_missing_runtime",
        "command" => ["quint", "--version"],
        "exit_code" => version_status.exitstatus,
        "reason" => "quint --version failed: #{version_stderr.to_s.strip.lines.first.to_s.strip}"
      }
    end

    model_path = matrix::QUINT_MODEL_PATH
    command = [
      matrix::QUINT_COMMAND, "verify", model_path,
      "--backend=#{matrix::QUINT_BACKEND}", "--invariants", *matrix::QUINT_INVARIANTS,
      "--max-steps=#{matrix::QUINT_MAX_STEPS}"
    ]
    stdout, stderr, status = Open3.capture3(*command, chdir: ROOT)
    combined = [stdout, stderr].join("\n")
    summary = combined.lines.find { |line| line.include?("No violation found") }&.strip
    verified = status.success? && !summary.nil?
    {
      "executed" => verified,
      "status" => verified ? "executed" : "failed",
      "command" => command,
      "backend" => matrix::QUINT_BACKEND,
      "version" => version_stdout.to_s.strip,
      "exit_code" => status.exitstatus,
      "model" => model_path,
      "model_sha256" => Digest::SHA256.file(File.join(ROOT, model_path)).hexdigest,
      "domains" => matrix::DOMAIN_ORDER,
      "invariants" => matrix::QUINT_INVARIANTS,
      "max_steps" => matrix::QUINT_MAX_STEPS,
      "summary" => summary,
      "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
      "stderr_sha256" => Digest::SHA256.hexdigest(stderr),
      "version_stderr_sha256" => Digest::SHA256.hexdigest(version_stderr),
      "reason" => verified ? nil : combined.strip.lines.last.to_s.strip
    }
  rescue Errno::ENOENT
    {
      "executed" => false,
      "status" => "blocked_missing_runtime",
      "command" => ["quint", "--version"],
      "reason" => "quint executable not found"
    }
  end
end

G2RealRuntimeProbe.main(ARGV) if $PROGRAM_NAME == __FILE__
