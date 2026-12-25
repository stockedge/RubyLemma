# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "openssl"
require "securerandom"
require "time"
require "timeout"

module RailsFormal
  # Issue #181 (E18.181.1 / E18.181.2):
  # Independent verification runner that strictly separates pre-execution plans
  # from post-execution results, captures real subprocess argv/cwd/timestamps/
  # exit/signal/stdout+stderr digests and parsed test metrics, preserves retry
  # history without overwriting failed attempts, and signs runner artifacts so
  # manual JSON edits, self-reported PR JSON, log reuse, and duplicate run IDs
  # are deterministically rejected.
  module Evd18Runner
    SCHEMA_VERSION = 1
    PLAN_KIND = "rails_formal_evd18_execution_plan"
    RESULT_KIND = "rails_formal_evd18_runner_evidence"
    ISSUE_ID = 181
    WORK_IDS = %w[E18.181.1 E18.181.2].freeze
    DEFAULT_KEY_ID = "evd18-independent-runner-local-v1"
    DEFAULT_SIGNING_KEY = "evd18-independent-runner-neutral-key-v1"
    HASH_PATTERN = /\A[0-9a-f]{64}\z/.freeze
    SHA_PATTERN = /\A[0-9a-f]{7,40}\z/.freeze

    class RunnerError < StandardError
      attr_reader :code

      def initialize(code, message)
        @code = code.to_s
        super(message)
      end
    end

    module_function

    def canonical_value(value)
      case value
      when Hash
        value.keys.map(&:to_s).sort.each_with_object({}) do |k, acc|
          raw_key = value.key?(k) ? k : k.to_sym
          acc[k] = canonical_value(value[raw_key])
        end
      when Array
        value.map { |item| canonical_value(item) }
      else
        value
      end
    end

    def canonical_json(value)
      JSON.generate(canonical_value(value))
    end

    def sha256_text(text)
      Digest::SHA256.hexdigest(text.to_s.b)
    end

    def sha256_file(path)
      Digest::SHA256.file(path).hexdigest
    end

    def sign_payload(payload, signing_key: DEFAULT_SIGNING_KEY, key_id: DEFAULT_KEY_ID)
      stripped = payload.reject { |k, _| k.to_s == "signature" }
      canonical = canonical_json(stripped)
      payload_sha = sha256_text(canonical)
      hmac = OpenSSL::HMAC.hexdigest("SHA256", signing_key.to_s, canonical)
      {
        "algorithm" => "HMAC-SHA256",
        "key_id" => key_id.to_s,
        "origin" => "independent_runner",
        "payload_sha256" => payload_sha,
        "hmac_sha256" => hmac
      }
    end

    def build_plan(issue_id:, work_ids:, target_sha:, source_files:, commands:,
                   unmet_external_requirements: [], review_status: "not_run")
      raise RunnerError.new("invalid_target_sha", "target_sha must be 7-40 hex") unless target_sha.to_s.match?(SHA_PATTERN)

      normalized_commands = Array(commands).map do |cmd|
        c = cmd.transform_keys(&:to_s)
        raise RunnerError.new("invalid_command_plan", "command id and argv required") if c["id"].to_s.empty? || !c["argv"].is_a?(Array) || c["argv"].empty?

        {
          "id" => c["id"].to_s,
          "kind" => (c["kind"] || "minitest").to_s,
          "required" => c.key?("required") ? c["required"] == true : true,
          "argv" => c["argv"].map(&:to_s),
          "timeout_seconds" => (c["timeout_seconds"] || 180).to_f,
          "env" => c["env"].is_a?(Hash) ? c["env"].transform_keys(&:to_s).transform_values(&:to_s) : {}
        }
      end

      plan = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => PLAN_KIND,
        "issue_id" => Integer(issue_id),
        "work_ids" => Array(work_ids).map(&:to_s),
        "target_sha" => target_sha.to_s,
        "source_files" => Array(source_files).map(&:to_s).uniq.sort,
        "commands" => normalized_commands,
        "unmet_external_requirements" => Array(unmet_external_requirements),
        "review_status" => review_status.to_s
      }
      plan["plan_sha256"] = sha256_text(canonical_json(plan))
      plan
    end

    def parse_metrics(kind, stdout_text, stderr_text)
      combined = "#{stdout_text}\n#{stderr_text}"
      case kind.to_s
      when "minitest"
        m = combined.match(/(\d+)\s+runs?,\s+(\d+)\s+assertions?,\s+(\d+)\s+failures?,\s+(\d+)\s+errors?,\s+(\d+)\s+skips?/)
        if m
          {
            "metric_type" => "minitest",
            "parsed" => true,
            "runs" => m[1].to_i,
            "assertions" => m[2].to_i,
            "failures" => m[3].to_i,
            "errors" => m[4].to_i,
            "skips" => m[5].to_i
          }
        else
          { "metric_type" => "minitest", "parsed" => false }
        end
      when "lean_audit"
        m = combined.match(/Verified\s+(\d+)\s+user-written theorems\s+\(\+\s+(\d+)\s+compiler-generated lemmas\)\s+use only\s+\[([^\]]+)\]/)
        if m
          {
            "metric_type" => "lean_audit",
            "parsed" => true,
            "user_theorems" => m[1].to_i,
            "compiler_lemmas" => m[2].to_i,
            "axioms" => m[3].split(",").map(&:strip)
          }
        else
          { "metric_type" => "lean_audit", "parsed" => false }
        end
      when "lean_build"
        ok = combined.include?("Build completed successfully")
        { "metric_type" => "lean_build", "parsed" => true, "build_succeeded" => ok }
      else
        { "metric_type" => kind.to_s, "parsed" => true, "stdout_bytes" => stdout_text.to_s.bytesize }
      end
    end

    def execute_command(cmd_spec, cwd:, log_dir:, run_id:, attempt_index:, executor: nil)
      FileUtils.mkdir_p(log_dir)
      cmd_id = cmd_spec.fetch("id")
      argv = cmd_spec.fetch("argv")
      timeout_sec = cmd_spec.fetch("timeout_seconds").to_f
      env = cmd_spec.fetch("env", {})

      started_at = Time.now.utc
      stdout_str = +""
      stderr_str = +""
      exit_code = nil
      term_signal = nil
      exec_status = "not_started"
      error_message = nil

      begin
        if executor
          res = executor.call(cmd_spec, cwd: cwd, env: env)
          stdout_str = res[:stdout].to_s
          stderr_str = res[:stderr].to_s
          exit_code = res[:exit_code]
          term_signal = res[:signal]
          exec_status = res[:status].to_s
          error_message = res[:error]
        else
          Timeout.timeout(timeout_sec) do
            out, err, status = Open3.capture3(env, *argv, chdir: cwd)
            stdout_str = out.to_s
            stderr_str = err.to_s
            exit_code = status.exitstatus
            term_signal = status.termsig
            exec_status = if term_signal
                            "signaled"
                          elsif exit_code == 0
                            "completed"
                          else
                            "failed"
                          end
          end
        end
      rescue Timeout::Error
        exec_status = "timeout"
        error_message = "command timed out after #{timeout_sec}s"
      rescue Errno::EACCES => e
        exec_status = "permission_denied"
        error_message = e.message
      rescue Errno::ENOENT => e
        exec_status = "not_started"
        error_message = e.message
      rescue StandardError => e
        exec_status = "error"
        error_message = "#{e.class}: #{e.message}"
      end

      finished_at = Time.now.utc
      safe_id = cmd_id.gsub(/[^A-Za-z0-9_.-]/, "_")
      stdout_file = File.join(log_dir, "#{run_id}_a#{attempt_index}_#{safe_id}.stdout.log")
      stderr_file = File.join(log_dir, "#{run_id}_a#{attempt_index}_#{safe_id}.stderr.log")
      File.binwrite(stdout_file, stdout_str)
      File.binwrite(stderr_file, stderr_str)

      metrics = parse_metrics(cmd_spec.fetch("kind"), stdout_str, stderr_str)
      derived_outcome = derive_command_outcome(cmd_spec.fetch("kind"), exec_status, exit_code, term_signal, metrics)

      {
        "id" => cmd_id,
        "kind" => cmd_spec.fetch("kind"),
        "required" => cmd_spec.fetch("required"),
        "argv" => argv,
        "cwd" => File.expand_path(cwd),
        "started_at" => started_at.iso8601(3),
        "finished_at" => finished_at.iso8601(3),
        "duration_seconds" => (finished_at - started_at).round(4),
        "execution_status" => exec_status,
        "exit_code" => exit_code,
        "signal" => term_signal,
        "error" => error_message,
        "stdout_log" => File.basename(stdout_file),
        "stderr_log" => File.basename(stderr_file),
        "stdout_sha256" => sha256_file(stdout_file),
        "stderr_sha256" => sha256_file(stderr_file),
        "metrics" => metrics,
        "outcome" => derived_outcome
      }
    end

    def derive_command_outcome(kind, exec_status, exit_code, term_signal, metrics)
      return "timeout" if exec_status == "timeout"
      return "blocked" if %w[permission_denied not_started blocked].include?(exec_status)
      return "failed" if exec_status == "signaled" || !term_signal.nil?
      return "failed" unless exec_status == "completed" && exit_code == 0

      case kind.to_s
      when "minitest"
        return "failed" unless metrics["parsed"] == true
        return "failed" unless metrics["runs"].to_i > 0 && metrics["assertions"].to_i > 0
        return "failed" unless metrics["failures"].to_i == 0 && metrics["errors"].to_i == 0 && metrics["skips"].to_i == 0

        "passed"
      when "lean_audit"
        return "failed" unless metrics["parsed"] == true && metrics["user_theorems"].to_i > 0
        allowed = %w[propext Classical.choice Quot.sound]
        return "failed" unless (Array(metrics["axioms"]) - allowed).empty?

        "passed"
      when "lean_build"
        metrics["build_succeeded"] == true ? "passed" : "failed"
      else
        "passed"
      end
    end

    def derive_overall_status(command_results, unmet_external_requirements)
      required_cmds = command_results.select { |c| c["required"] == true }
      return ["unverified", "no_required_commands"] if required_cmds.empty?
      return ["timeout", "required_command_timed_out"] if required_cmds.any? { |c| c["outcome"] == "timeout" }
      return ["blocked", "required_command_blocked_or_not_started"] if required_cmds.any? { |c| c["outcome"] == "blocked" }
      return ["failed", "required_command_failed"] if required_cmds.any? { |c| c["outcome"] != "passed" }

      if Array(unmet_external_requirements).any?
        ["verified_tests_only_unmet_external_requirements", "all_required_commands_passed_but_external_requirements_unmet"]
      else
        ["verified", "all_required_commands_passed"]
      end
    end

    def execute_plan(plan, cwd:, log_dir:, signing_key: DEFAULT_SIGNING_KEY, key_id: DEFAULT_KEY_ID,
                     run_id: nil, previous_attempts: [], executor: nil, environment_label: "clean_checkout")
      run_id ||= "run-#{Time.now.utc.strftime('%Y%m%dT%H%M%SZ')}-#{SecureRandom.hex(4)}"
      attempt_index = Array(previous_attempts).length + 1
      abs_cwd = File.expand_path(cwd)

      input_hashes = {}
      missing_inputs = []
      Array(plan["source_files"]).each do |rel|
        full = File.join(abs_cwd, rel)
        if File.file?(full)
          input_hashes[rel] = sha256_file(full)
        else
          input_hashes[rel] = nil
          missing_inputs << rel
        end
      end

      command_results = Array(plan["commands"]).map do |cmd_spec|
        execute_command(cmd_spec, cwd: abs_cwd, log_dir: log_dir, run_id: run_id,
                                  attempt_index: attempt_index, executor: executor)
      end

      status, reason = if missing_inputs.any?
                         ["invalid", "missing_source_files:#{missing_inputs.join(',')}"]
                       else
                         derive_overall_status(command_results, plan["unmet_external_requirements"])
                       end

      minitest_cmds = command_results.select { |c| c["kind"] == "minitest" && c.dig("metrics", "parsed") == true }
      aggregated_counts = if minitest_cmds.any?
                            {
                              "status" => minitest_cmds.all? { |c| c["outcome"] == "passed" } ? "passed" : "failed",
                              "runs" => minitest_cmds.sum { |c| c.dig("metrics", "runs").to_i },
                              "assertions" => minitest_cmds.sum { |c| c.dig("metrics", "assertions").to_i },
                              "failures" => minitest_cmds.sum { |c| c.dig("metrics", "failures").to_i },
                              "errors" => minitest_cmds.sum { |c| c.dig("metrics", "errors").to_i },
                              "skips" => minitest_cmds.sum { |c| c.dig("metrics", "skips").to_i }
                            }
                          else
                            { "status" => "not_applicable", "runs" => 0, "assertions" => 0, "failures" => 0, "errors" => 0, "skips" => 0 }
                          end

      current_attempt = {
        "attempt" => attempt_index,
        "run_id" => run_id,
        "recorded_at" => Time.now.utc.iso8601(3),
        "status" => status,
        "reason" => reason,
        "commands" => command_results
      }

      artifact = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => RESULT_KIND,
        "origin" => "independent_runner",
        "issue_id" => plan.fetch("issue_id"),
        "work_ids" => plan.fetch("work_ids"),
        "run_id" => run_id,
        "target_sha" => plan.fetch("target_sha"),
        "environment" => {
          "label" => environment_label.to_s,
          "ruby_version" => RUBY_VERSION,
          "ruby_platform" => RUBY_PLATFORM
        },
        "plan" => plan,
        "status" => status,
        "reason" => reason,
        "unit_tests_passed" => command_results.select { |c| c["required"] }.all? { |c| c["outcome"] == "passed" } && command_results.any? { |c| c["required"] },
        "unmet_external_requirements" => Array(plan["unmet_external_requirements"]),
        "input_artifact_hashes" => input_hashes,
        "commands" => command_results,
        "test_counts" => aggregated_counts,
        "attempts" => Array(previous_attempts) + [current_attempt],
        "independent_review" => {
          "status" => plan["review_status"].to_s,
          "required" => true
        }
      }
      artifact["signature"] = sign_payload(artifact, signing_key: signing_key, key_id: key_id)
      artifact
    end

    def verify_runner_artifact(artifact, log_dir:, signing_key: DEFAULT_SIGNING_KEY,
                               expected_target_sha: nil, seen_run_ids: nil)
      errors = []
      unless artifact.is_a?(Hash)
        return { "valid" => false, "status" => "invalid", "errors" => ["artifact_not_object"] }
      end

      unless artifact["origin"] == "independent_runner"
        errors << "untrusted_origin:#{artifact['origin'].inspect}"
      end

      sig = artifact["signature"]
      if !sig.is_a?(Hash) || sig["origin"] != "independent_runner"
        errors << "missing_or_untrusted_signature"
      else
        expected_sig = sign_payload(artifact, signing_key: signing_key, key_id: sig["key_id"])
        errors << "payload_digest_mismatch" unless sig["payload_sha256"] == expected_sig["payload_sha256"]
        errors << "signature_mismatch" unless sig["hmac_sha256"] == expected_sig["hmac_sha256"]
      end

      if expected_target_sha && artifact["target_sha"].to_s != expected_target_sha.to_s
        errors << "target_sha_mismatch:expected=#{expected_target_sha}:actual=#{artifact['target_sha']}"
      end

      run_id = artifact["run_id"].to_s
      payload_sha = sig.is_a?(Hash) ? sig["payload_sha256"].to_s : nil
      if seen_run_ids.is_a?(Hash) && !run_id.empty?
        if seen_run_ids.key?(run_id) && seen_run_ids[run_id] != payload_sha
          errors << "duplicate_run_id_conflict:#{run_id}"
        else
          seen_run_ids[run_id] = payload_sha
        end
      end

      Array(artifact["commands"]).each do |cmd|
        next unless cmd.is_a?(Hash)

        %w[stdout stderr].each do |stream|
          log_name = cmd["#{stream}_log"]
          expected_hash = cmd["#{stream}_sha256"]
          full_path = log_name ? File.join(log_dir, log_name) : nil
          if full_path.nil? || !File.file?(full_path)
            errors << "log_missing:#{cmd['id']}:#{stream}"
          elsif sha256_file(full_path) != expected_hash
            errors << "log_digest_mismatch:#{cmd['id']}:#{stream}"
          end
        end
      end

      # Ensure retry history was not truncated or overwritten
      attempts = Array(artifact["attempts"])
      if attempts.empty?
        errors << "attempts_history_missing"
      else
        nums = attempts.map { |a| a["attempt"] }
        errors << "attempts_not_monotonic" unless nums == (1..attempts.length).to_a
      end

      {
        "valid" => errors.empty?,
        "status" => errors.empty? ? "verified" : "invalid",
        "errors" => errors
      }
    end
  end
end
