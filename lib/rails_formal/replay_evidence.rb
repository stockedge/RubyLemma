# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "time"
require "timeout"
require "tmpdir"
require_relative "rails_itf_plan"

module RailsFormal
  # #42: verify a live Rails replay claim before the simulator labels it live.
  #
  # A claim is not evidence by itself. A registered trusted runner has to
  # execute the selected trace against the current implementation, and the
  # trace, model, implementation, commit, action arguments, initial state, and
  # observed values all have to agree. Claims that only contain hand-written
  # provenance flags or hashes are rejected; a failed or mismatching execution
  # is never reported as live evidence.
  module ReplayEvidence
    RUNNERS = {
      "rails_itf_replay" => {
        "script" => "tools/replay_quint_trace.rb",
        "description" => "Decode a Quint ITF trace and execute it through the real Rails/SQLite controller path"
      }
    }.freeze

    IMPLEMENTATION_PATH = "rails_example/app/controllers/rails_leave_requests_controller.rb"
    DEFAULT_MODEL_PATH = "rails_example/quint/rails_core.qnt"
    SHA256 = /\A[0-9a-f]{64}\z/

    module_function

    def trusted_runner_ids
      RUNNERS.keys
    end

    # Returns a structured verification result. `live` is true only when the
    # registered runner actually executed the trace and every check passed.
    def verify(claim, root:, expected_trace_path: nil, expected_trace_sha256: nil,
               expected_actions: nil, expected_initial_state: nil, timeout_seconds: 300)
      root = File.expand_path(root)

      return failure("rejected", "live replay claim must be an object") unless claim.is_a?(Hash)

      runner = runner_id(claim)
      unless RUNNERS.key?(runner)
        return failure("rejected", "live replay must name a registered trusted runner, got #{runner.inspect}",
                       "registered_runners" => RUNNERS.keys)
      end

      trace_path = resolve_path(claim["trace"] || claim["trace_path"], root)
      unless trace_path && File.file?(trace_path)
        return failure("rejected", "live replay requires an existing trace file")
      end
      if expected_trace_path && File.expand_path(expected_trace_path, root) != trace_path
        return failure("stale", "simulator trace does not match the selected replay trace")
      end

      trace_sha = file_sha256(trace_path)
      if expected_trace_sha256 && expected_trace_sha256 != trace_sha
        return failure("stale", "simulator trace digest does not match the replay trace")
      end
      if claim["trace_sha256"] && claim["trace_sha256"] != trace_sha
        return failure("stale", "claim trace digest does not match the selected trace")
      end

      plan = RailsItfPlan.load(trace_path)
      model_actions = plan.fetch("actions")
      live_actions = plan.fetch("live_actions")

      if expected_actions && canonical(expected_actions) != canonical(model_actions)
        return failure("rejected", "selected action sequence does not match the trace")
      end
      if claim["actions"] && !actions_match_claim?(claim["actions"], model_actions, live_actions)
        return failure("rejected", "claim action sequence does not match the trace")
      end

      total = claim["total_days"] || claim["total"]
      unless total.is_a?(Integer) && total.positive?
        return failure("rejected", "live replay requires a positive total_days")
      end

      model_path = resolve_model_path(claim, root)
      unless model_path && File.file?(model_path)
        return failure("rejected", "live replay model file is missing")
      end

      implementation_path = File.join(root, IMPLEMENTATION_PATH)
      unless File.file?(implementation_path)
        return failure("rejected", "implementation file is missing")
      end

      model_sha = file_sha256(model_path)
      implementation_sha = file_sha256(implementation_path)
      head = git_head(root)
      return failure("rejected", "repository commit is unavailable") if head.nil?

      model_claim_sha = claim["model_sha256"]
      model_claim_sha ||= claim["model"]["sha256"] if claim["model"].is_a?(Hash)
      repository_claim = claim["repository"].is_a?(Hash) ? claim["repository"]["commit"] : nil
      checks = [
        check("trace", claim["trace_sha256"], trace_sha),
        check("model", model_claim_sha, model_sha),
        check("implementation", claim["implementation_sha256"], implementation_sha),
        check("commit", claim["commit"] || repository_claim, head),
        check("model_commit", claim["model_commit"], head),
        check("implementation_commit", claim["implementation_commit"], head)
      ]
      mismatch = checks.find { |row| row["status"] == "mismatch" }
      if mismatch
        return failure("stale",
                       "#{mismatch['field']} does not match the current repository",
                       "checks" => checks, "current_commit" => head)
      end

      expected_initial = initial_state(total)
      claim_initial = normalize_initial(claim["initial_state"])
      if claim_initial && claim_initial != expected_initial
        return failure("rejected", "claim initial state does not match the trace model",
                       "checks" => [check("initial_state", claim["initial_state"], expected_initial)])
      end
      if expected_initial_state &&
         normalize_initial(expected_initial_state) &&
         normalize_initial(expected_initial_state) != expected_initial
        return failure("rejected", "simulator initial state does not match the replay model")
      end

      runner_script = File.join(root, RUNNERS.fetch(runner).fetch("script"))
      return failure("rejected", "trusted runner script is missing") unless File.file?(runner_script)

      runner_sha = file_sha256(runner_script)
      claimed_runner_sha = claim["runner"].is_a?(Hash) ? claim["runner"]["sha256"] : nil
      if claimed_runner_sha && claimed_runner_sha != runner_sha
        return failure("stale", "trusted runner script digest changed")
      end

      execution = execute(runner_script, trace_path, total, model_path, root, timeout_seconds)
      unless execution.fetch("status") == "ok"
        return result("failed", live: false, executed: true, reason: execution.fetch("reason"),
                      extra: { "checks" => checks, "execution" => execution,
                               "trace_sha256" => trace_sha, "commit" => head })
      end

      report = execution.delete("report")
      unless report.is_a?(Hash)
        return failure("failed", "trusted runner produced no report", "execution" => execution)
      end
      execution_data = execution["execution"] || execution

      verified = validate_report(
        report, claim: claim, execution: execution_data,
        expected: {
          "runner" => runner, "trace_sha256" => trace_sha, "model_sha256" => model_sha,
          "implementation_sha256" => implementation_sha, "commit" => head,
          "model_actions" => model_actions, "live_actions" => live_actions,
          "initial_state" => expected_initial, "total_days" => total
        }
      )
      return verified unless verified["live"] == true

      verified.merge(
        "runner" => { "id" => runner, "script" => RUNNERS.fetch(runner).fetch("script"), "sha256" => runner_sha },
        "trace" => relative_path(root, trace_path),
        "trace_sha256" => trace_sha,
        "total_days" => total,
        "commit" => head,
        "model_commit" => head,
        "implementation_commit" => head,
        "model" => { "path" => relative_path(root, model_path), "sha256" => model_sha },
        "implementation" => { "path" => IMPLEMENTATION_PATH, "sha256" => implementation_sha },
        "provenance" => "live_rails_sqlite",
        "evidence_kind" => "live_execution"
      )
    rescue RailsItfPlan::InvalidTrace, JSON::ParserError, Errno::ENOENT => error
      failure("rejected", "invalid replay input: #{error.class}: #{error.message}")
    rescue StandardError => error
      failure("failed", "live replay verification error: #{error.class}: #{error.message}")
    end

    def failure(status, reason, extra = {})
      result(status, live: false, executed: false, reason: reason, extra: extra)
    end

    def result(status, live:, executed:, reason: nil, extra: {})
      {
        "schema_version" => 1,
        "kind" => "rails_formal_replay_verification",
        "status" => status,
        "live" => live,
        "verified" => live,
        "executed" => executed,
        "reason" => reason
      }.compact.merge(extra)
    end

    def runner_id(claim)
      runner = claim["runner"]
      return runner if runner.is_a?(String)
      return runner["id"] if runner.is_a?(Hash)

      claim["runner_id"]
    end

    def resolve_path(path, root)
      text = path.to_s.strip
      return nil if text.empty?

      File.expand_path(text, root)
    end

    def resolve_model_path(claim, root)
      value = claim["model"] || claim["model_path"]
      value = value["path"] if value.is_a?(Hash)
      resolve_path(value || DEFAULT_MODEL_PATH, root)
    end

    def file_sha256(path)
      Digest::SHA256.hexdigest(File.binread(path).gsub("\r\n", "\n"))
    end

    def relative_path(root, path)
      expanded = File.expand_path(path)
      prefix = "#{File.expand_path(root)}#{File::SEPARATOR}"
      expanded.start_with?(prefix) ? expanded[prefix.length..] : expanded
    end

    def git_head(root)
      stdout, status = Open3.capture2("git", "rev-parse", "HEAD", chdir: root)
      status.success? ? stdout.strip : nil
    rescue Errno::ENOENT
      nil
    end

    def initial_state(total)
      { "total" => total, "used" => 0 }
    end

    def normalize_initial(value)
      return nil unless value.is_a?(Hash)

      selected = value.each_with_object({}) do |(key, item), result|
        name = key.to_s
        result[name] = item if %w[total used].include?(name)
      end
      selected.empty? ? nil : selected.sort.to_h
    end

    def canonical(value)
      case value
      when Hash
        value.each_with_object({}) { |(key, item), result| result[key.to_s] = canonical(item) }.sort.to_h
      when Array
        value.map { |item| canonical(item) }
      else
        value
      end
    end

    def actions_match_claim?(claimed, model_actions, live_actions)
      normalized = canonical(claimed)
      normalized == canonical(model_actions) || normalized == canonical(live_actions)
    end

    def check(field, claimed, actual)
      return { "field" => field, "status" => "unclaimed", "actual" => actual } if claimed.nil?

      {
        "field" => field,
        "status" => claimed == actual ? "match" : "mismatch",
        "claimed" => claimed,
        "actual" => actual
      }
    end

    def execute(script, trace_path, total, model_path, root, timeout_seconds)
      directory = Dir.mktmpdir("rails-formal-live-")
      report_path = File.join(directory, "report.json")
      command = [RbConfig.ruby, script, "--trace", trace_path, "--total", total.to_s,
                 "--report", report_path, "--model", model_path]
      environment = ENV.to_h
      %w[BUNDLE_PATH BUNDLE_APP_CONFIG BUNDLE_FROZEN BUNDLE_FORCE_RUBY_PLATFORM].each { |name| environment.delete(name) }
      environment["BUNDLE_GEMFILE"] = File.join(root, "rails_example/Gemfile")
      started = Time.now.utc
      clock = Process.clock_gettime(Process::CLOCK_MONOTONIC)
      stdout = +""
      stderr = +""
      status = nil
      timed_out = false

      begin
        Open3.popen3(environment, *command, chdir: root) do |stdin, out, err, wait|
          stdin.close
          readers = [Thread.new { stdout = out.read }, Thread.new { stderr = err.read }]
          begin
            Timeout.timeout(timeout_seconds) do
              status = wait.value.exitstatus
              readers.each(&:join)
            end
          rescue Timeout::Error
            timed_out = true
            terminate(wait)
            readers.each do |reader|
              reader.join(1)
              reader.kill if reader.alive?
              reader.join
            end
          end
        end
      rescue Errno::ENOENT => error
        return failure("failed", error.message, "command" => command,
                       "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
                       "stderr_sha256" => Digest::SHA256.hexdigest(stderr))
      end

      duration = (Process.clock_gettime(Process::CLOCK_MONOTONIC) - clock).round(3)
      base = {
        "command" => command.map { |item| relative_path(root, item) },
        "exit_status" => status,
        "timed_out" => timed_out,
        "started_at" => started.iso8601,
        "duration_seconds" => duration,
        "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr)
      }
      if timed_out
        return failure("failed", "trusted runner timed out after #{timeout_seconds}s", "execution" => base)
      end

      report = File.file?(report_path) ? JSON.parse(File.read(report_path, encoding: "utf-8")) : nil
      if status.to_i != 0
        reason = report.is_a?(Hash) ? "trusted runner exited #{status} with status #{report['status'].inspect}" :
                                     "trusted runner exited #{status}"
        return failure("failed", reason, "execution" => base, "report" => report)
      end
      unless report.is_a?(Hash)
        return failure("failed", "trusted runner produced no report", "execution" => base)
      end
      { "status" => "ok", "execution" => base, "report" => report }
    ensure
      FileUtils.remove_entry(directory) if directory && File.directory?(directory)
    end

    def terminate(wait)
      if Gem.win_platform?
        system("taskkill", "/PID", wait.pid.to_s, "/T", "/F", out: File::NULL, err: File::NULL)
        wait.join
      else
        Process.kill("TERM", -wait.pid)
        wait.join(0.25)
        Process.kill("KILL", -wait.pid)
        wait.join
      end
    rescue StandardError
      nil
    end

    def validate_report(report, claim:, expected:, execution:)
      problems = []
      problems << "runner identity differs" unless report.dig("runner", "id") == expected["runner"]
      problems << "report is not live Rails provenance" unless report["provenance"] == "live_rails_sqlite" &&
                                                             report["evidence_kind"] == "live_execution"
      problems << "report trace digest differs" unless report["trace_sha256"] == expected["trace_sha256"]
      problems << "report model digest differs" unless report["model_sha256"] == expected["model_sha256"]
      problems << "report implementation digest differs" unless report["implementation_sha256"] == expected["implementation_sha256"]
      problems << "report commit is stale" unless report["commit"] == expected["commit"]
      problems << "report initial state differs" unless normalize_initial(report["initial_state"]) == expected["initial_state"]
      problems << "report action sequence differs" unless canonical(report["live_actions"]) == canonical(expected["live_actions"])
      problems << "report model action sequence differs" unless canonical(report["model_actions"]) == canonical(expected["model_actions"])

      steps = Array(report["steps"])
      problems << "report has no observed steps" if steps.empty?
      mismatches = []
      expected["live_actions"].each_with_index do |action, index|
        step = steps[index]
        next unless step

        if action["expected_status"] && step["status"] != action["expected_status"]
          mismatches << { "index" => index, "field" => "status",
                          "expected" => action["expected_status"], "observed" => step["status"] }
        end
        next unless action["expected_used"] && step["used"] != action["expected_used"]

        mismatches << { "index" => index, "field" => "used",
                        "expected" => action["expected_used"], "observed" => step["used"] }
      end
      problems << "observed values disagree with the model" unless mismatches.empty?
      problems << "reported log digest differs from the fresh execution" unless
        report.dig("execution", "stdout_sha256") == execution["stdout_sha256"]

      prior_steps = Array(claim["steps"])
      if prior_steps.any? && canonical(prior_steps) != canonical(steps)
        problems << "recorded observed values differ from the fresh execution"
      end
      if claim["actions"] && canonical(claim["actions"]) != canonical(report["model_actions"]) &&
         canonical(claim["actions"]) != canonical(report["live_actions"])
        problems << "recorded action values differ from the fresh execution"
      end

      comparison = {
        "status" => problems.empty? ? "match" : "mismatch",
        "trace_sha256" => expected["trace_sha256"],
        "expected_initial_state" => expected["initial_state"],
        "observed_initial_state" => normalize_initial(report["initial_state"]),
        "expected_actions" => expected["model_actions"],
        "observed_actions" => report["model_actions"],
        "observed_steps" => steps,
        "mismatches" => mismatches,
        "model_sha256" => expected["model_sha256"],
        "implementation_sha256" => expected["implementation_sha256"],
        "note" => "Expected values are decoded from the selected Quint ITF trace; observed values come from the fresh Rails replay."
      }
      return failure("mismatch", problems.join("; "),
                     "executed" => true, "comparison" => comparison, "steps" => steps,
                     "actions" => report["model_actions"], "execution" => execution) unless problems.empty?

      result("verified", live: true, executed: true, reason: nil,
             extra: {
               "comparison" => comparison,
               "steps" => steps,
               "actions" => report["model_actions"],
               "model_actions" => report["model_actions"],
               "live_actions" => report["live_actions"],
               "initial_state" => report["initial_state"],
               "observed" => { "source" => "live_rails", "steps" => steps, "result" => report["result"] },
               "expected" => { "source" => "quint_itf", "actions" => report["model_actions"],
                               "initial_state" => expected["initial_state"] },
               "execution" => execution
             })
    end
  end
end
