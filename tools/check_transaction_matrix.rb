# frozen_string_literal: true

# Run the #17 probe against an isolated cluster and exercise the no-DSN
# rejection path. Never connect to a database from the caller's environment.
require "json"
require "open3"
require "rbconfig"
require "securerandom"
require "socket"
require "tmpdir"

module TransactionMatrix
  ROOT = File.expand_path("..", __dir__)
  DSN = "RAILS_FORMAL_POSTGRES_DSN"
  EXPECTED = {
    "success" => "committed", "failure" => "rolled_back",
    "partial" => "partially_committed", "unknown" => "unknown", "retry" => "committed",
    "commit_failure" => "rolled_back", "after_commit_job_failure" => "committed"
  }.freeze
  COMMIT_FAILURE_EFFECTS = %w[begin write_parent write_child commit_attempt rollback].freeze
  AFTER_COMMIT_JOB_FAILURE_EFFECTS = %w[begin write_row commit_attempt after_commit job_dispatch_attempt job_failure].freeze
  module_function

  def validate_commit_failure!(observation)
    expected = {
      "classification" => "rolled_back",
      "failure_class" => "ActiveRecord::InvalidForeignKey",
      "initial_rows" => { "parents" => [], "children" => [] },
      "final_rows" => { "parents" => [], "children" => [] },
      "effects" => COMMIT_FAILURE_EFFECTS
    }
    expected.each do |key, value|
      raise ArgumentError, "commit_failure #{key} mismatch" unless observation[key].eql?(value)
    end
    true
  end

  def validate_after_commit_job_failure!(observation)
    expected = {
      "classification" => "committed",
      "job_status" => "failed",
      "failure_class" => "RuntimeError",
      "initial_rows" => [],
      "final_rows" => [[1, "committed"]],
      "effects" => AFTER_COMMIT_JOB_FAILURE_EFFECTS
    }
    expected.each do |key, value|
      raise ArgumentError, "after_commit_job_failure #{key} mismatch" unless observation[key].eql?(value)
    end
    true
  end

  def with_cluster
    Dir.mktmpdir("transaction-matrix-") do |dir|
      data = File.join(dir, "cluster")
      password = SecureRandom.hex(24)
      credentials = File.join(dir, "password")
      File.write(credentials, password + "\n", perm: 0o600)
      output, status = Open3.capture2e("initdb", "-D", data, "-U", "probe",
                                       "--auth=scram-sha-256", "--pwfile=#{credentials}",
                                       "--no-locale", "--encoding=UTF8")
      File.unlink(credentials)
      raise "initdb failed: #{output}" unless status.success?

      port = TCPServer.open("127.0.0.1", 0) { |server| server.addr[1] }
      log = File.join(dir, "postgres.log")
      ctl = ["pg_ctl", "-D", data, "-w"]
      begin
        options = "-h 127.0.0.1 -p #{port} -c shared_buffers=16MB -c max_connections=10"
        # A Windows server can inherit a capture pipe and keep it open
        # after pg_ctl exits. Wait for the controller, not for pipe EOF.
        started = system(*ctl, "-l", log, "-o", options, "start",
                         in: File::NULL, out: File::NULL, err: File::NULL)
        raise "pg_ctl failed to start the isolated cluster" unless started

        yield "postgresql://probe:#{password}@127.0.0.1:#{port}/postgres"
      ensure
        if File.exist?(File.join(data, "postmaster.pid"))
          _, stopped = Open3.capture2e(*ctl, "-m", "fast", "stop")
          raise "failed to stop temporary PostgreSQL" unless stopped.success?
        end
      end
    end
  end

  def check(dsn)
    env = { DSN => dsn }
    stdout, _stderr, status = Open3.capture3(env, RbConfig.ruby,
      "rails_example/test/transaction_failure_probe.rb", chdir: ROOT)
    report = JSON.parse(stdout.lines.last.to_s)
    expected = dsn ? "passed" : "sqlite_passed_postgres_blocked"
    unless report["status"] == expected && status.success? == !dsn.nil?
      raise "unexpected probe result: #{report['status'].inspect}, exit #{status.exitstatus}"
    end
    backends = report.fetch("backends").to_h { |row| [row.fetch("backend"), row] }
    results = %w[sqlite postgresql].to_h do |name|
      row = backends.fetch(name)
      if name == "postgresql" && !dsn
        raise "missing DSN was not rejected" unless row["status"] == "blocked_external"
      else
        values = row.fetch("classifications")
        unless row["status"] == "passed" && values == EXPECTED &&
               row.dig("scenarios", "unknown", "committed_observed") == true
          raise "incomplete scenario evidence for #{name}"
        end
        validate_commit_failure!(row.dig("scenarios", "commit_failure"))
        validate_after_commit_job_failure!(row.dig("scenarios", "after_commit_job_failure"))
      end
      [name, row.slice("status", "classifications")]
    end
    { "postgres_configured" => !dsn.nil?, "probe_exit" => status.exitstatus, "backends" => results }
  end

  def integration(dsn)
    output, status = Open3.capture2e({ DSN => dsn }, RbConfig.ruby, "test/rails_formal_test.rb",
      "-n", "test_transaction_exception_rollback_and_retry_replay", chdir: ROOT)
    summary = output.lines.find { |line| line.match?(/\A1 runs, [1-9]\d* assertions, 0 failures, 0 errors, 0 skips\s*\z/) }
    raise "transaction integration failed or skipped" unless status.success? && summary

    summary.strip
  end
end

if $PROGRAM_NAME == __FILE__
  run = lambda do |dsn|
    TransactionMatrix.check(dsn).merge("integration" => TransactionMatrix.integration(dsn))
  end
  results = [run.call(nil)]
  TransactionMatrix.with_cluster { |dsn| results << run.call(dsn) }
  puts JSON.pretty_generate("ruby" => RUBY_VERSION, "runs" => results)
end
