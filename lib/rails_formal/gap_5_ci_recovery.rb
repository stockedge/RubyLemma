# frozen_string_literal: true

require "digest"
require "json"
require "time"

module RailsFormal
  # Issue #5 (GAP.5.1 / GAP.5.2 / GAP.5.3): CI run recovery, required-job
  # reconciliation, instability aggregation, and #84 Closed-condition expiry.
  #
  # The module is deliberately fail-closed:
  # - a failed run or job without usable log text is `cause_undetermined`, not
  #   guessed into an environment/dependency/inspection bucket;
  # - a required job that is missing, all-skipped, or timed out makes the
  #   aggregate failed;
  # - a retry never erases the pre-retry result;
  # - Closed conditions whose evidence depends on flaky/failing checks are
  #   reported as expired under #84 instead of being silently kept green.
  module Gap5CiRecovery
    SCHEMA_VERSION = 1
    ISSUE_ID = 5
    PARENT_ISSUE_ID = 85
    WORK_IDS = %w[GAP.5.1 GAP.5.2 GAP.5.3].freeze

    DEFAULT_SNAPSHOT_PATH = "rails_formal/ci_runs_ac2d013_snapshot.json"
    DEFAULT_SHA = "ac2d0132547b11d82d4103ec25e91b079ab234b4"
    DEFAULT_EVENT = "push"

    CLASSIFICATIONS = %w[
      success pre_runner_failure environment dependency inspection_failure
      cause_undetermined
    ].freeze
    FAILURE_CLASSIFICATIONS = %w[
      pre_runner_failure environment dependency inspection_failure
      cause_undetermined
    ].freeze
    CLASSIFICATION_PRIORITY = %w[
      pre_runner_failure environment dependency inspection_failure
      cause_undetermined
    ].freeze

    DEFAULT_REQUIRED_JOBS = %w[
      publish-safety governance-invalidation rails-formal-end-to-end
      veil-rails-proof verify verification-manifest
    ].freeze

    SUCCESS_RESULTS = %w[success passed pass ok].freeze
    SKIPPED_RESULTS = %w[skipped skip neutral].freeze
    TIMEOUT_RESULTS = %w[timed_out timeout timedout].freeze
    FAILURE_RESULTS = %w[failure failed error cancelled action_required stale unknown].freeze
    CACHELESS_MODES = %w[disabled none off miss no_cache false].freeze
    CACHE_HIT_MODES = %w[hit true enabled cached].freeze

    HASH_PATTERN = /\A[0-9a-f]{40,64}\z/

    # Structured signals that are causally before runner execution. These are
    # checked before log text because a startup failure has no meaningful log.
    PRE_RUNNER_SIGNALS = [
      /startup[_ ]failure/i,
      /no (?:hosted )?runner.*(?:available|matching|assigned|online|acquired)/i,
      /(?:failed|unable) to (?:start|acquire|allocate|assign|launch).*runner/i,
      /(?:runner|machine).*(?:not (?:available|found|assigned|started)|offline|unreachable|could not be acquired|failed to start)/i,
      /job was not (?:started|acquired)/i,
      /waiting for a runner/i,
      /(?:billing|spending limit|payment|quota|usage limit|actions.*disabled|repository.*disabled)/i,
      /cancelled before (?:the )?(?:runner|job) started/i,
      /runner group.*(?:not found|unavailable|denied)/i
    ].freeze

    EVIDENCE_PATTERNS = {
      "dependency" => [
        /\b(?:dependency|dependencies)\b.{0,120}\b(?:fail|failed|error|missing|not found|unable|could not|mismatch|lock|unresolved)\b/i,
        /\b(?:bundle install|bundle exec|bundler|gemfile|gemfile\.lock|package-lock|npm ci|npm install|yarn install|pnpm install|pip install|cargo fetch|cargo build|gradle|maven)\b.{0,120}\b(?:fail|failed|error|missing|not found|mismatch|unable|could not|resolve|lock)\b/i,
        /could not find (?:gem|package|module|dependency|lockfile)/i,
        /npm ERR!/i,
        /unable to (?:locate|find|resolve|download).{0,80}(?:package|dependency|gem|module|artifact|lockfile)/i,
        /(?:lockfile|package-lock|gemfile\.lock|cargo\.lock).{0,80}(?:mismatch|outdated|missing|error|fail|corrupt)/i,
        /dependency (?:installation|resolution|download|fetch) failed/i,
        /(?:module|load)error.{0,120}(?:gem|dependency|package)/i
      ],
      "environment" => [
        /out of memory|oom[- ]?kill(?:ed)?|\boom\b|memory limit exceeded/i,
        /no space left|enospc|disk (?:full|quota)|filesystem full/i,
        /permission denied|eacces|operation not permitted/i,
        /network is unreachable|econnrefused|etimedout|temporary failure in name resolution|name or service not known|dns failure/i,
        /runner (?:crashed|crash|failure|failed|offline|restarted|shutdown)/i,
        /segmentation fault|core dumped|sigsegv/i,
        /(?:toolchain|interpreter|runtime|compiler|shell).{0,80}(?:not found|missing|unavailable|unsupported|version mismatch)/i,
        /command not found/i,
        /(?:could not|failed to) (?:setup|initialize|prepare|provision).{0,80}(?:environment|runner|workspace)/i,
        /(?:architecture|platform|os version).{0,40}(?:mismatch|unsupported)/i,
        /environment (?:error|failed|failure)/i
      ],
      "inspection_failure" => [
        /assertion (?:failed|failure)|assert(?:ion)?_error|expected .* to (?:equal|be|match|include)/i,
        /\b(?:test|tests|spec|specs|rspec|minitest|jest|pytest)\b.{0,120}\b(?:fail|failed|failure|error)\b/i,
        /\b(?:fail|failed|failure|error)\b.{0,120}\b(?:test|tests|spec|specs|rspec|minitest)\b/i,
        /\b(?:lint|rubocop|format|typecheck|type check)\b.{0,120}\b(?:fail|failed|failure|error)\b/i,
        /\b(?:proof|lean|theorem|kernel)\b.{0,120}\b(?:error|fail|failed|failure|sorry|unsound|axiom)\b/i,
        /\b(?:verification|verify|inspection|gate|check)\b.{0,120}\b(?:fail|failed|failure|error|mismatch|violation)\b/i,
        /exit (?:code|status) [1-9]\d*/i,
        /policy violation|regression detected|counterexample found|unsafe change/i,
        /compilation failed|compile error|syntax error/i
      ]
    }.freeze

    class InvalidInput < ArgumentError; end

    module_function

    # ---- JSON loading and normalization helpers -----------------------------------------

    def decode_json_bytes(bytes)
      raw = bytes.dup.force_encoding(Encoding::BINARY)
      if raw.start_with?("\xFF\xFE".b)
        text = raw.byteslice(2..).force_encoding(Encoding::UTF_16LE).encode(Encoding::UTF_8)
      elsif raw.start_with?("\xFE\xFF".b)
        text = raw.byteslice(2..).force_encoding(Encoding::UTF_16BE).encode(Encoding::UTF_8)
      elsif raw.start_with?("\xEF\xBB\xBF".b)
        text = raw.byteslice(3..).force_encoding(Encoding::UTF_8)
      else
        # Some shells emit UTF-16LE/BE without a BOM. Detect the alternating
        # ASCII/NUL shape even though NUL bytes are technically valid UTF-8.
        pairs = raw.bytesize.even? ? raw.bytes.each_slice(2).to_a : []
        high_zero = pairs.count { |pair| pair.length == 2 && pair[1].zero? }
        low_zero = pairs.count { |pair| pair.length == 2 && pair[0].zero? }
        if !pairs.empty? && high_zero > pairs.length / 2
          text = raw.force_encoding(Encoding::UTF_16LE).encode(Encoding::UTF_8)
        elsif !pairs.empty? && low_zero > pairs.length / 2
          text = raw.force_encoding(Encoding::UTF_16BE).encode(Encoding::UTF_8)
        else
          text = raw.force_encoding(Encoding::UTF_8)
          text = text.scrub unless text.valid_encoding?
        end
      end
      text.sub(/\A\uFEFF/, "")
    rescue EncodingError => error
      raise InvalidInput, "JSON is not valid UTF-8/UTF-16: #{error.message}"
    end

    def load_json(path, label = "JSON")
      raise InvalidInput.new("missing_file: #{label} not found: #{path}") unless File.file?(path)

      parse_json(File.binread(path), label)
    rescue SystemCallError => error
      raise InvalidInput, "#{label} could not be read: #{error.class}: #{error.message}"
    end

    def parse_json(text_or_bytes, label = "JSON")
      text = if text_or_bytes.is_a?(String) && text_or_bytes.encoding == Encoding::BINARY
               decode_json_bytes(text_or_bytes)
             else
               text_or_bytes.to_s.dup.force_encoding(Encoding::UTF_8).sub(/\A\uFEFF/, "")
             end
      JSON.parse(text)
    rescue JSON::ParserError => error
      raise InvalidInput, "#{label} is invalid JSON: #{error.message}"
    end

    def string_value(value)
      value.is_a?(String) ? value.strip : nil
    end

    def nonempty_string?(value)
      value.is_a?(String) && !value.strip.empty?
    end

    def normalize_result(value)
      text = value.to_s.strip.downcase.tr(" -", "__")
      return "passed" if SUCCESS_RESULTS.include?(text)
      return "skipped" if SKIPPED_RESULTS.include?(text)
      return "timeout" if TIMEOUT_RESULTS.include?(text)
      return "failed" if %w[failure failed error action_required stale].include?(text)
      return "cancelled" if text == "cancelled"
      return "unknown" if text.empty? || text == "unknown"

      text
    end

    def successful_result?(value)
      normalize_result(value) == "passed"
    end

    # ---- GAP.5.1 run/job classification --------------------------------------------------

    # Collect log/diagnostic text. Step names alone are intentionally not used
    # as root-cause evidence: without log text the classification must remain
    # `cause_undetermined`.
    def collect_evidence_text(record)
      return ["", false] unless record.is_a?(Hash)

      texts = []
      %w[log logs output stdout stderr error failure_reason failure_message message summary reason].each do |key|
        collect_text_value(record[key], texts)
      end
      Array(record["steps"]).each do |step|
        next unless step.is_a?(Hash)
        next unless failure_step?(step)

        %w[log logs output stdout stderr error failure_reason message summary].each do |key|
          collect_text_value(step[key], texts)
        end
      end
      combined = texts.map(&:strip).reject(&:empty?).join("\n")
      [combined, !combined.empty?]
    end

    def collect_text_value(value, texts)
      case value
      when String
        texts << value unless value.strip.empty?
      when Array
        value.each { |entry| collect_text_value(entry, texts) }
      when Hash
        %w[text content message body output lines].each { |key| collect_text_value(value[key], texts) }
      end
    end

    def failure_step?(step)
      result = normalize_result(step["conclusion"] || step["result"] || step["status"])
      %w[failed timeout cancelled].include?(result)
    end

    def first_failed_step(record)
      Array(record["steps"]).find { |step| step.is_a?(Hash) && failure_step?(step) }
    end

    def first_failed_step_name(record)
      step = first_failed_step(record)
      return nil unless step

      step["name"] || step["id"] || step["step"]
    end

    def pre_runner_structural_signal?(record)
      return true if record["pre_runner_failure"] == true
      return true if record["runner_started"] == false
      return true if record["conclusion"].to_s.downcase == "startup_failure"
      return true if record["failure_class"].to_s == "pre_runner_failure"

      # A job that records an explicit started_at key with null while failing
      # never began executing on a runner.
      record.key?("started_at") && record["started_at"].nil? &&
        %w[failed failure cancelled timed_out].include?(normalize_result(record["conclusion"] || record["result"]))
    end

    def first_pattern_match(text, patterns)
      best = nil
      patterns.each do |pattern|
        match = pattern.match(text)
        next unless match
        candidate = [match.begin(0), match[0]]
        best = candidate if best.nil? || candidate[0] < best[0]
      end
      best
    end

    def first_matching_line(text, keyword)
      return nil unless nonempty_string?(keyword)

      lines = text.to_s.split(/\r?\n/)
      lines.find { |line| line.downcase.include?(keyword.to_s.downcase) }&.strip
    end

    def classify_record(record, run_context: nil)
      record = {} unless record.is_a?(Hash)
      conclusion = record["conclusion"] || record["result"] || record["status"]
      result = normalize_result(conclusion)
      if result == "passed"
        return {
          "classification" => "success",
          "logs_available" => collect_evidence_text(record)[1],
          "matched_signal" => "success_conclusion",
          "first_failure_point" => nil,
          "reason" => "run or job completed with success"
        }
      end

      evidence_text, logs_available = collect_evidence_text(record)
      if pre_runner_structural_signal?(record)
        signal = if record["runner_started"] == false
                   "runner_started_false"
                 elsif record["conclusion"].to_s.downcase == "startup_failure"
                   "conclusion_startup_failure"
                 elsif record.key?("started_at") && record["started_at"].nil?
                   "started_at_missing"
                 else
                   "pre_runner_failure_flag"
                 end
        return {
          "classification" => "pre_runner_failure",
          "logs_available" => logs_available,
          "matched_signal" => signal,
          "first_failure_point" => "before_runner_start",
          "reason" => "failure occurred before a runner started executing the job"
        }
      end

      pre_runner_match = first_pattern_match(evidence_text, PRE_RUNNER_SIGNALS)
      if pre_runner_match
        return {
          "classification" => "pre_runner_failure",
          "logs_available" => logs_available,
          "matched_signal" => pre_runner_match[1],
          "first_failure_point" => first_matching_line(evidence_text, pre_runner_match[1]),
          "reason" => "log indicates the failure occurred before runner execution"
        }
      end

      candidates = EVIDENCE_PATTERNS.filter_map do |classification, patterns|
        match = first_pattern_match(evidence_text, patterns)
        next unless match
        [match[0], CLASSIFICATION_PRIORITY.index(classification), classification, match[1]]
      end
      unless candidates.empty?
        _index, _priority, classification, keyword = candidates.min_by { |row| [row[0], row[1]] }
        return {
          "classification" => classification,
          "logs_available" => logs_available,
          "matched_signal" => keyword,
          "first_failure_point" => first_matching_line(evidence_text, keyword) ||
                                    "log_line_at_offset_#{_index}",
          "reason" => "log/error text identifies #{classification}"
        }
      end

      if evidence_text.strip.empty?
        {
          "classification" => "cause_undetermined",
          "logs_available" => false,
          "matched_signal" => "log_missing",
          "first_failure_point" => first_failed_step_name(record) || "unknown",
          "reason" => "logs/job failure detail are missing; root cause cannot be determined"
        }
      else
        {
          "classification" => "cause_undetermined",
          "logs_available" => true,
          "matched_signal" => "unclassified_failure",
          "first_failure_point" => first_matching_line(evidence_text, evidence_text.lines.first.to_s.strip) ||
                                    evidence_text.lines.first.to_s.strip,
          "reason" => "failure evidence did not match a known failure class"
        }
      end
    end

    def classify_job(job, run: nil)
      record = job.is_a?(Hash) ? job : {}
      result = classify_record(record, run_context: run)
      {
        "job_id" => record["id"] || record["name"] || record["job_id"] || record["job"],
        "name" => record["name"] || record["id"] || record["job_id"],
        "status" => record["status"],
        "conclusion" => record["conclusion"] || record["result"],
        "run_id" => record["run_id"] || (run && run["id"]),
        "head_sha" => record["head_sha"] || (run && run["head_sha"]),
        "classification" => result.fetch("classification"),
        "logs_available" => result.fetch("logs_available"),
        "matched_signal" => result.fetch("matched_signal"),
        "first_failure_point" => result.fetch("first_failure_point"),
        "reason" => result.fetch("reason"),
        "steps" => Array(record["steps"]).map do |step|
          next step unless step.is_a?(Hash)

          {
            "name" => step["name"] || step["id"],
            "status" => step["status"],
            "conclusion" => step["conclusion"] || step["result"],
            "result" => normalize_result(step["conclusion"] || step["result"] || step["status"])
          }
        end
      }
    end

    def classification_from_jobs(job_rows)
      failed = job_rows.reject { |row| row["classification"] == "success" }
      return "success" if failed.empty?

      classes = failed.map { |row| row["classification"] }.uniq
      return classes.first if classes.length == 1

      classes.min_by { |classification| CLASSIFICATION_PRIORITY.index(classification) || 99 }
    end

    def classify_run(run)
      run = {} unless run.is_a?(Hash)
      jobs = Array(run["jobs"]).select { |job| job.is_a?(Hash) }
      job_rows = jobs.map { |job| classify_job(job, run: run) }
      if job_rows.empty?
        result = classify_record(run)
        # A failed workflow run without job/log details is never guessed.
        if !successful_result?(run["conclusion"] || run["result"] || run["status"]) &&
           result.fetch("classification") == "cause_undetermined"
          result = result.merge(
            "matched_signal" => "logs_and_jobs_missing",
            "reason" => "workflow run has no embedded jobs/logs; root cause cannot be determined"
          )
        end
        classification = result.fetch("classification")
        logs_available = result.fetch("logs_available")
        first_failure = result.fetch("first_failure_point")
        matched_signal = result.fetch("matched_signal")
        reason = result.fetch("reason")
      else
        classification = classification_from_jobs(job_rows)
        failed_jobs = job_rows.reject { |row| row["classification"] == "success" }
        logs_available = job_rows.any? { |row| row["logs_available"] }
        first_failure = failed_jobs.first && failed_jobs.first["first_failure_point"]
        matched_signal = failed_jobs.map { |row| row["matched_signal"] }.compact.uniq.join(",")
        reason = if failed_jobs.empty?
                   "all embedded jobs succeeded"
                 else
                   "classified from #{failed_jobs.length} failed embedded job(s)"
                 end
      end

      {
        "run_id" => run["id"] || run["run_id"],
        "name" => run["name"] || run["workflow_name"],
        "path" => run["path"] || run["workflow_path"],
        "head_sha" => run["head_sha"] || run["sha"] || run["commit"],
        "event" => run["event"],
        "run_attempt" => run["run_attempt"] || run["attempt"],
        "status" => run["status"],
        "conclusion" => run["conclusion"] || run["result"],
        "created_at" => run["created_at"],
        "run_started_at" => run["run_started_at"],
        "updated_at" => run["updated_at"] || run["completed_at"],
        "job_count" => job_rows.length,
        "classification" => classification,
        "logs_available" => logs_available,
        "matched_signal" => matched_signal,
        "first_failure_point" => first_failure,
        "reason" => reason,
        "jobs" => job_rows
      }
    end

    def classify_snapshot(snapshot, sha: DEFAULT_SHA, event: DEFAULT_EVENT, diagnostic_run: nil)
      raise InvalidInput, "snapshot must be an object" unless snapshot.is_a?(Hash)

      runs = snapshot["workflow_runs"]
      raise InvalidInput, "snapshot.workflow_runs must be an array" unless runs.is_a?(Array)
      raise InvalidInput, "snapshot.workflow_runs must be nonempty" if runs.empty?

      total_count = snapshot["total_count"]
      count_matches = total_count.is_a?(Integer) && total_count == runs.length
      rows = runs.map { |run| classify_run(run) }
      sha_mismatch = rows.reject { |row| row["head_sha"] == sha }
      event_mismatch = rows.reject { |row| row["event"] == event }
      run_counts = rows.group_by { |row| row["classification"] }.transform_values(&:length)
      job_rows = rows.flat_map { |row| row["jobs"] }
      job_counts = job_rows.group_by { |row| row["classification"] }.transform_values(&:length)
      valid = count_matches && sha_mismatch.empty? && event_mismatch.empty?
      status = valid ? "verified" : "rejected"
      reason = if valid
                 "classified #{rows.length} workflow run(s) for #{sha} (#{event})"
                 elsif !count_matches
                   "snapshot total_count does not equal workflow_runs length"
                 elsif !sha_mismatch.empty?
                   "snapshot contains runs for a different commit"
                 else
                   "snapshot contains runs for a different event"
                 end
      diagnostic = diagnostic_run ? verify_diagnostic_run(diagnostic_run) : {
        "status" => "not_run",
        "required_for_recovery_claim" => true,
        "reason" => "no diagnostic run record supplied; recovery evidence is not claimed"
      }

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_5_1_run_classification",
        "issue_id" => ISSUE_ID,
        "work_id" => "GAP.5.1",
        "status" => status,
        "reason" => reason,
        "target_sha" => sha,
        "target_event" => event,
        "snapshot" => {
          "total_count" => total_count,
          "workflow_run_count" => runs.length,
          "count_matches" => count_matches,
          "sha_mismatch_count" => sha_mismatch.length,
          "event_mismatch_count" => event_mismatch.length,
          "embedded_jobs_present" => rows.any? { |row| row["job_count"].positive? },
          "embedded_logs_present" => rows.any? { |row| row["logs_available"] }
        },
        "run_count" => rows.length,
        "job_count" => job_rows.length,
        "run_classification_counts" => run_counts,
        "job_classification_counts" => job_counts,
        "classification_values" => CLASSIFICATIONS.dup,
        "failure_run_count" => rows.count { |row| row["classification"] != "success" },
        "success_run_count" => rows.count { |row| row["classification"] == "success" },
        "cause_undetermined_run_count" => rows.count { |row| row["classification"] == "cause_undetermined" },
        "missing_log_run_count" => rows.count { |row| row["classification"] != "success" && !row["logs_available"] },
        "missing_job_log_count" => job_rows.count { |row| row["classification"] != "success" && !row["logs_available"] },
        "all_runs_succeeded" => rows.all? { |row| row["classification"] == "success" },
        "recovery_required" => !rows.all? { |row| row["classification"] == "success" },
        "diagnostic_run" => diagnostic,
        "runs" => rows,
        "limitations" => [
          "A workflow_run snapshot without embedded jobs/logs cannot distinguish pre-runner, environment, dependency, or inspection failures; such runs are recorded as cause_undetermined.",
          "Cause classification is derived from available run/job logs and structural runner-start signals; it is not a proof of root cause."
        ]
      }
    end

    def verify_diagnostic_run(record)
      unless record.is_a?(Hash)
        return {
          "schema_version" => SCHEMA_VERSION,
          "work_id" => "GAP.5.1",
          "status" => "rejected",
          "reason" => "diagnostic run record must be an object"
        }
      end

      blockers = []
      blockers << "diagnostic_run_id_missing" unless nonempty_string?(record["diagnostic_run_id"])
      blockers << "commit_missing_or_invalid" unless record["commit"].to_s.match?(HASH_PATTERN)
      blockers << "runner_did_not_start" unless record["runner_started"] == true
      blockers << "first_failure_point_missing" unless nonempty_string?(record["first_failure_point"])
      log_text, has_log = collect_evidence_text(record)
      blockers << "diagnostic_log_missing" unless has_log
      blockers << "recovery_evidence_missing" unless
        nonempty_string?(record["recovery_evidence"]) ||
        nonempty_string?(record["fixed_by_commit"]) ||
        (record["recovered"] == true && nonempty_string?(record["recovery_run_id"]))
      unless blockers.empty?
        return {
          "schema_version" => SCHEMA_VERSION,
          "work_id" => "GAP.5.1",
          "status" => "rejected",
          "reason" => blockers.first,
          "blockers" => blockers,
          "diagnostic_run_id" => record["diagnostic_run_id"],
          "commit" => record["commit"],
          "runner_started" => record["runner_started"] == true,
          "first_failure_point" => record["first_failure_point"],
          "logs_available" => has_log,
          "recovery_evidence" => record["recovery_evidence"]
        }
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "work_id" => "GAP.5.1",
        "status" => "verified",
        "reason" => "diagnostic run records runner start, first failure point, log evidence, and recovery evidence",
        "blockers" => [],
        "diagnostic_run_id" => record["diagnostic_run_id"],
        "commit" => record["commit"],
        "runner_started" => true,
        "first_failure_point" => record["first_failure_point"],
        "logs_available" => true,
        "recovery_evidence" => record["recovery_evidence"] || record["fixed_by_commit"] || record["recovery_run_id"],
        "log_excerpt" => log_text.lines.first.to_s.strip
      }
    end

    # ---- GAP.5.2 required-job reconciliation --------------------------------------------

    def normalize_job_id(entry)
      case entry
      when String
        entry.strip
      when Hash
        (entry["id"] || entry["name"] || entry["job"] || entry["job_id"]).to_s.strip
      end
    end

    def normalize_required_specs(required_jobs)
      Array(required_jobs).map.with_index do |entry, index|
        case entry
        when String
          id = entry.strip
          raise InvalidInput, "required_jobs[#{index}] is empty" if id.empty?
          { "id" => id, "required" => true }
        when Hash
          id = normalize_job_id(entry)
          raise InvalidInput, "required_jobs[#{index}] needs an id" if id.empty?
          { "id" => id, "required" => true }
        else
          raise InvalidInput, "required_jobs[#{index}] must be a string or object"
        end
      end
    end

    def extract_observed_jobs(document)
      observed = []
      Array(document["jobs"]).each { |job| observed << job if job.is_a?(Hash) }
      Array(document["observed_jobs"]).each { |job| observed << job if job.is_a?(Hash) }
      Array(document["workflow_runs"]).each do |run|
        next unless run.is_a?(Hash)

        Array(run["jobs"]).each do |job|
          next unless job.is_a?(Hash)

          observed << job.merge(
            "head_sha" => job["head_sha"] || run["head_sha"] || run["sha"] || run["commit"],
            "workflow" => job["workflow"] || run["path"] || run["workflow_path"],
            "run_id" => job["run_id"] || run["id"] || run["run_id"]
          )
        end
      end
      observed
    end

    def observed_job_aliases(job)
      [job["id"], job["name"], job["job"], job["job_id"]].compact
                                                          .map { |value| value.to_s.strip }
                                                          .reject(&:empty?).uniq
    end

    def observed_job_id(job)
      (job["name"] || job["job"] || job["job_id"] || job["id"]).to_s
    end

    def job_result(job)
      raw = if job["timed_out"] == true
              "timed_out"
            else
              job["conclusion"] || job["result"] || job["status"]
            end
      normalize_result(raw)
    end

    def job_step_analysis(job)
      steps = job["steps"]
      return { "has_steps" => false, "executed_steps" => nil, "skipped_steps" => nil,
               "failed_steps" => [] } unless steps.is_a?(Array)

      results = steps.map do |step|
        next "skipped" unless step.is_a?(Hash)
        normalize_result(step["conclusion"] || step["result"] || step["status"])
      end
      {
        "has_steps" => true,
        "executed_steps" => results.count { |result| %w[passed failed timeout].include?(result) },
        "skipped_steps" => results.count { |result| result == "skipped" },
        "failed_steps" => results.each_with_index.filter_map do |result, index|
          next unless %w[failed timeout cancelled].include?(result)
          steps[index]["name"] || steps[index]["id"] || "step_#{index + 1}"
        end
      }
    end

    def evaluate_observed_job(job, required_id, sha)
      blockers = []
      result = job_result(job)
      observed_sha = job["head_sha"] || job["sha"] || job["commit"]
      if nonempty_string?(observed_sha) && nonempty_string?(sha) && observed_sha != sha
        blockers << {
          "kind" => "sha_mismatch",
          "job" => required_id,
          "expected" => sha,
          "observed" => observed_sha,
          "reason" => "observed job belongs to a different commit"
        }
      end
      if job["timed_out"] == true || result == "timeout"
        blockers << {
          "kind" => "required_job_timeout",
          "job" => required_id,
          "result" => "timed_out",
          "reason" => "required job timed out"
        }
      elsif result == "skipped"
        blockers << {
          "kind" => "required_job_skipped",
          "job" => required_id,
          "result" => "skipped",
          "reason" => "required job was skipped"
        }
      elsif result != "passed"
        blockers << {
          "kind" => "required_job_failed",
          "job" => required_id,
          "result" => result,
          "reason" => "required job did not succeed (#{result})"
        }
      end

      step_info = job_step_analysis(job)
      if step_info.fetch("has_steps")
        if step_info.fetch("executed_steps").zero?
          blockers << {
            "kind" => "required_job_all_skipped",
            "job" => required_id,
            "result" => "skipped",
            "reason" => "required job has no executed steps (all steps skipped or empty)"
          }
        end
        unless step_info.fetch("failed_steps").empty?
          blockers << {
            "kind" => "required_job_step_failed",
            "job" => required_id,
            "result" => "failed",
            "reason" => "required job step failed: #{step_info.fetch('failed_steps').join(', ')}",
            "steps" => step_info.fetch("failed_steps")
          }
        end
      end

      {
        "job" => required_id,
        "observed_id" => observed_job_id(job),
        "workflow" => job["workflow"],
        "run_id" => job["run_id"],
        "head_sha" => observed_sha,
        "status" => job["status"],
        "conclusion" => job["conclusion"],
        "result" => result,
        "step_analysis" => step_info,
        "passed" => blockers.empty?,
        "blockers" => blockers
      }
    end

    def normalize_local_or_hosted_entries(value)
      Array(value).map.with_index do |entry, index|
        if entry.is_a?(Hash)
          {
            "id" => (entry["id"] || entry["name"] || entry["job"] || entry["check"] || "entry_#{index + 1}").to_s,
            "result" => normalize_result(entry["result"] || entry["status"] || entry["conclusion"] || entry["verdict"]),
            "raw_result" => entry["result"] || entry["status"] || entry["conclusion"] || entry["verdict"],
            "command" => entry["command"],
            "commit" => entry["commit"] || entry["sha"]
          }
        else
          {
            "id" => "entry_#{index + 1}",
            "result" => normalize_result(entry),
            "raw_result" => entry
          }
        end
      end
    end

    def reconcile_required_jobs(document, expected_sha: nil, required_jobs: nil,
                               optional_jobs: nil)
      raise InvalidInput, "reconciliation input must be an object" unless document.is_a?(Hash)

      workflow_commit = document["workflow"].is_a?(Hash) ? document["workflow"]["commit"] : nil
      sha = expected_sha || document["sha"] || document["commit"] || workflow_commit
      sha = sha.to_s.strip if sha
      observed = extract_observed_jobs(document)
      raw_required = required_jobs || document["required_jobs"]
      if raw_required.nil? || Array(raw_required).empty?
        derived = observed.select { |job| job["required"] == true }
                          .map { |job| observed_job_id(job) }
        raw_required = derived.empty? ? DEFAULT_REQUIRED_JOBS : derived
      end
      required_specs = normalize_required_specs(raw_required)
      required_ids = required_specs.map { |spec| spec.fetch("id") }
      raise InvalidInput, "required job list must be nonempty" if required_ids.empty?
      unless required_ids.uniq.length == required_ids.length
        raise InvalidInput, "required job list contains duplicate ids"
      end

      by_id = Hash.new { |hash, key| hash[key] = [] }
      observed.each do |job|
        observed_job_aliases(job).each { |alias_id| by_id[alias_id] << job }
      end
      blockers = []
      required_rows = required_specs.map do |spec|
        id = spec.fetch("id")
        matches = by_id.fetch(id, [])
        if matches.empty?
          row_blockers = [{
            "kind" => "required_job_missing",
            "job" => id,
            "result" => "missing",
            "reason" => "required job is absent from the observed execution"
          }]
          blockers.concat(row_blockers)
          next {
            "job" => id,
            "required" => true,
            "observed_count" => 0,
            "result" => "missing",
            "passed" => false,
            "blockers" => row_blockers,
            "observations" => []
          }
        end

        observations = matches.map { |job| evaluate_observed_job(job, id, sha) }
        row_blockers = observations.flat_map { |row| row.fetch("blockers") }
        blockers.concat(row_blockers)
        {
          "job" => id,
          "required" => true,
          "observed_count" => matches.length,
          "result" => if observations.all? { |row| row.fetch("passed") }
                        "passed"
                      else
                        observations.map { |row| row.fetch("result") }.uniq.join(",")
                      end,
          "passed" => observations.all? { |row| row.fetch("passed") },
          "blockers" => row_blockers,
          "observations" => observations
        }
      end

      if required_rows.all? { |row| row["result"] == "skipped" }
        blockers << {
          "kind" => "all_required_jobs_skipped",
          "job" => "*",
          "result" => "skipped",
          "reason" => "every required job was skipped"
        }
      end

      optional_ids = (Array(document["optional_jobs"]).map { |entry| normalize_job_id(entry) } +
                      Array(optional_jobs).map { |entry| normalize_job_id(entry) } +
                      observed.select { |job| job["required"] == false }.map { |job| observed_job_id(job) })
                     .map(&:to_s).map(&:strip).reject(&:empty?).uniq - required_ids
      optional_rows = optional_ids.map do |id|
        matches = by_id.fetch(id, [])
        if matches.empty?
          {
            "job" => id,
            "required" => false,
            "observed" => false,
            "result" => "not_observed",
            "failed" => false,
            "reason" => "optional job was not observed"
          }
        else
          results = matches.map { |job| job_result(job) }
          failed = results.any? { |result| result != "passed" }
          {
            "job" => id,
            "required" => false,
            "observed" => true,
            "result" => results.uniq.join(","),
            "failed" => failed,
            "reason" => failed ? "optional job has remaining failure" : "optional job passed",
            "observations" => matches.map do |job|
              {
                "status" => job["status"],
                "conclusion" => job["conclusion"],
                "result" => job_result(job),
                "timed_out" => job["timed_out"] == true,
                "head_sha" => job["head_sha"] || job["sha"] || job["commit"]
              }
            end
          }
        end
      end
      optional_failures = optional_rows.select { |row| row["failed"] }

      local_rows = normalize_local_or_hosted_entries(document["local_reproduction"] ||
                                                       document["local_results"])
      hosted_rows = normalize_local_or_hosted_entries(document["hosted_results"] ||
                                                       document["hosted"])
      local_map = local_rows.to_h { |row| [row.fetch("id"), row] }
      hosted_map = hosted_rows.to_h { |row| [row.fetch("id"), row] }
      differences = (local_map.keys & hosted_map.keys).sort.filter_map do |id|
        local = local_map.fetch(id)
        hosted = hosted_map.fetch(id)
        next if local.fetch("result") == hosted.fetch("result")

        {
          "id" => id,
          "kind" => "local_hosted_verdict_difference",
          "local_result" => local.fetch("result"),
          "hosted_result" => hosted.fetch("result"),
          "local_raw_result" => local["raw_result"],
          "hosted_raw_result" => hosted["raw_result"],
          "reason" => "local reproduction and hosted judgement differ; both are reported separately"
        }
      end
      local_only = (local_map.keys - hosted_map.keys).sort
      hosted_only = (hosted_map.keys - local_map.keys).sort

      status = blockers.empty? ? "passed" : "failed"
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_5_2_required_job_reconciliation",
        "issue_id" => ISSUE_ID,
        "work_id" => "GAP.5.2",
        "status" => status,
        "reason" => if blockers.empty?
                      "all #{required_ids.length} required job(s) succeeded for #{sha}"
                    else
                      "#{blockers.length} required-job blocker(s): #{blockers.map { |b| b['kind'] }.uniq.join(', ')}"
                    end,
        "sha" => sha,
        "sha_valid" => nonempty_string?(sha),
        "required_jobs" => required_ids,
        "required_job_results" => required_rows,
        "observed_job_count" => observed.length,
        "blockers" => blockers,
        "aggregate_passed" => blockers.empty?,
        "all_required_passed" => required_rows.all? { |row| row.fetch("passed") },
        "all_required_skipped" => required_rows.all? { |row| row["result"] == "skipped" },
        "optional_jobs" => optional_rows,
        "optional_job_remaining_failures" => optional_failures,
        "optional_failure_count" => optional_failures.length,
        "local_reproduction" => {
          "status" => if local_rows.empty?
                        "not_supplied"
                      elsif local_rows.all? { |row| row["result"] == "passed" }
                        "passed"
                      else
                        "failed"
                      end,
          "results" => local_rows
        },
        "hosted" => {
          "status" => status,
          "results" => hosted_rows
        },
        "local_hosted_differences" => differences,
        "local_hosted_difference_count" => differences.length,
        "local_only_ids" => local_only,
        "hosted_only_ids" => hosted_only,
        "optional_failures_separate_from_required_gate" => true,
        "limitations" => [
          "Optional-job remaining failures are listed separately and do not change the required-job aggregate.",
          "A required job with no executed steps, missing from the observation, or timed out fails the aggregate.",
          "Local reproduction differences are displayed separately from the hosted aggregate verdict."
        ]
      }
    end

    # ---- GAP.5.3 instability, retry preservation, and #84 expiry ------------------------

    def normalize_results_map(raw, default_id: "check")
      case raw
      when Hash
        raw.map do |id, value|
          if value.is_a?(Hash)
            {
              "check" => (value["id"] || value["name"] || value["check"] || id).to_s,
              "result" => normalize_result(value["result"] || value["status"] || value["conclusion"]),
              "raw_result" => value["result"] || value["status"] || value["conclusion"],
              "attempt" => value["attempt"]
            }
          else
            {
              "check" => id.to_s,
              "result" => normalize_result(value),
              "raw_result" => value,
              "attempt" => nil
            }
          end
        end
      when Array
        raw.map.with_index do |entry, index|
          if entry.is_a?(Hash)
            {
              "check" => (entry["id"] || entry["name"] || entry["check"] || "#{default_id}_#{index + 1}").to_s,
              "result" => normalize_result(entry["result"] || entry["status"] || entry["conclusion"]),
              "raw_result" => entry["result"] || entry["status"] || entry["conclusion"],
              "attempt" => entry["attempt"]
            }
          else
            {
              "check" => "#{default_id}_#{index + 1}",
              "result" => normalize_result(entry),
              "raw_result" => entry,
              "attempt" => nil
            }
          end
        end
      when nil
        []
      else
        [{
          "check" => default_id,
          "result" => normalize_result(raw),
          "raw_result" => raw,
          "attempt" => nil
        }]
      end
    end

    def collect_run_observations(run, source:, index:)
      run = { "result" => run } unless run.is_a?(Hash)
      sha = run["sha"] || run["commit"] || run["head_sha"]
      seed = run["seed"]
      event = run["event"] || run["trigger"]
      cache_value = run["cache"]
      cache_mode = run["cache_mode"] ||
                   (cache_value.is_a?(Hash) ? cache_value["mode"] : cache_value)
      cache_mode = cache_mode.to_s.downcase unless cache_mode.nil?
      base_run_id = run["run_id"] || run["id"] || "#{source}_#{index + 1}"
      base_attempt = run["attempt"] || run["run_attempt"] || 1
      base_attempt = base_attempt.to_i
      base_attempt = 1 if base_attempt <= 0

      rows = []
      base_results = run.key?("results") ? run["results"] :
                     run.key?("checks") ? run["checks"] : nil
      if base_results.nil? && run.key?("result")
        base_results = [{ "id" => run["check"] || run["check_id"] || "run_result",
                          "result" => run["result"] }]
      elsif base_results.nil? && run.key?("conclusion")
        base_results = [{ "id" => run["check"] || run["check_id"] || "run_result",
                          "result" => run["conclusion"] }]
      end
      normalize_results_map(base_results, default_id: "check").each do |entry|
        rows << {
          "run_id" => base_run_id,
          "source" => source,
          "sha" => sha,
          "seed" => seed,
          "event" => event,
          "cache_mode" => cache_mode,
          "attempt" => entry["attempt"] || base_attempt,
          "check" => entry["check"],
          "result" => entry["result"],
          "raw_result" => entry["raw_result"],
          "pre_retry" => (entry["attempt"] || base_attempt).to_i == base_attempt && base_attempt == 1,
          "retry" => (entry["attempt"] || base_attempt).to_i > 1
        }
      end

      # Explicit attempts/retries are preserved in order and never overwrite
      # the pre-retry attempt.
      attempts = []
      Array(run["attempts"]).each_with_index do |attempt, attempt_index|
        next unless attempt.is_a?(Hash)

        attempts << [attempt["attempt"] || (attempt_index + 1), attempt, "attempts"]
      end
      Array(run["retries"]).each_with_index do |retry_entry, retry_index|
        next unless retry_entry.is_a?(Hash)

        attempts << [retry_entry["attempt"] || (base_attempt + retry_index + 1), retry_entry, "retries"]
      end
      attempts.each do |attempt_number, attempt_record, attempt_source|
        attempt_results = attempt_record.key?("results") ? attempt_record["results"] :
                          attempt_record.key?("checks") ? attempt_record["checks"] :
                          attempt_record.key?("result") ? [{ "id" => attempt_record["check"] || "run_result",
                                                            "result" => attempt_record["result"] }] : nil
        normalize_results_map(attempt_results, default_id: "check").each do |entry|
          number = (entry["attempt"] || attempt_number).to_i
          rows << {
            "run_id" => attempt_record["run_id"] || base_run_id,
            "source" => "#{source}:#{attempt_source}",
            "sha" => attempt_record["sha"] || sha,
            "seed" => attempt_record["seed"].nil? ? seed : attempt_record["seed"],
            "event" => attempt_record["event"] || event,
            "cache_mode" => (attempt_record["cache_mode"] || cache_mode)&.to_s&.downcase,
            "attempt" => number,
            "check" => entry["check"],
            "result" => entry["result"],
            "raw_result" => entry["raw_result"],
            "pre_retry" => number <= 1,
            "retry" => number > 1
          }
        end
      end
      rows
    end

    def collect_all_run_observations(document)
      runs = []
      Array(document["runs"]).each_with_index { |run, index| runs << [run, "runs", index] }
      Array(document["scheduled_runs"]).each_with_index { |run, index| runs << [run, "scheduled_runs", index] }
      Array(document["repeated_runs"]).each_with_index { |run, index| runs << [run, "repeated_runs", index] }
      runs.flat_map do |run, source, index|
        collect_run_observations(run, source: source, index: index)
      end
    end

    def retry_masked?(observations)
      ordered = observations.sort_by { |row| [row["attempt"].to_i, row["run_id"].to_s] }
      return false if ordered.length < 2

      first_non_success = ordered.index { |row| row["result"] != "passed" }
      return false unless first_non_success
      return false if first_non_success == ordered.length - 1

      ordered[(first_non_success + 1)..].any? { |row| row["result"] == "passed" }
    end

    def load_closed_conditions_from_assurance(root)
      resolution_path = File.join(root, "rails_formal/assurance/resolution.json")
      return [] unless File.file?(resolution_path)

      resolution = load_json(resolution_path, "assurance resolution")
      issues = resolution["issues"]
      return [] unless issues.is_a?(Hash)

      conditions = []
      issues.each do |issue_id, entry|
        next unless entry.is_a?(Hash)
        next unless entry["status"].to_s == "resolved"

        Array(entry["criteria"]).each_with_index do |criterion_status, index|
          next unless %w[proved model_checked tested translation_validated documented_boundary completed acquired].include?(criterion_status.to_s)
          next if criterion_status.to_s == "not_run"

          conditions << {
            "id" => "#{issue_id}.C#{index + 1}",
            "issue_id" => issue_id.to_i,
            "status" => "closed",
            "source" => "rails_formal/assurance/resolution.json",
            "evidence_commit" => resolution["baseline_commit"],
            "checks" => [],
            "closed" => true
          }
        end
      end
      conditions
    end

    def normalize_closed_condition(entry, index)
      entry = { "id" => entry } unless entry.is_a?(Hash)
      id = entry["id"] || entry["condition_id"] || entry["criterion_id"] || "closed_condition_#{index + 1}"
      status = entry["status"].to_s.downcase
      closed = if entry.key?("closed")
                 entry["closed"] == true
               else
                 %w[closed resolved completed done passed].include?(status) || status.empty?
               end
      {
        "id" => id.to_s,
        "issue_id" => entry["issue_id"] || entry["issue"],
        "status" => status.empty? ? "closed" : status,
        "closed" => closed,
        "checks" => Array(entry["checks"] || entry["check_ids"] || entry["depends_on_checks"]).map(&:to_s),
        "sha" => entry["sha"] || entry["commit"] || entry["evidence_commit"],
        "seed" => entry["seed"] || entry["evidence_seed"],
        "result" => entry["result"] || entry["evidence_status"],
        "source" => entry["source"] || "input"
      }
    end

    def build_closed_condition_expiry_report(closed_conditions:, target_sha:, target_seed:,
                                              affected_checks:, failing_checks:,
                                              scheduled_cacheless_ok: true, root: nil,
                                              include_assurance: false)
      conditions = Array(closed_conditions).map.with_index { |entry, index| normalize_closed_condition(entry, index) }
      conditions = load_closed_conditions_from_assurance(root).map.with_index { |entry, index| normalize_closed_condition(entry, index) } if conditions.empty? && include_assurance
      closed = conditions.select { |condition| condition.fetch("closed") }
      affected = affected_checks.map(&:to_s)
      failing = failing_checks.map(&:to_s)

      rows = closed.map do |condition|
        reasons = []
        linked = condition.fetch("checks") & (affected + failing)
        unless linked.empty?
          reasons << {
            "code" => "flaky_or_failing_check",
            "checks" => linked,
            "detail" => "closed condition evidence depends on flaky/failing check(s)"
          }
        end
        if nonempty_string?(condition["sha"]) && nonempty_string?(target_sha) &&
           condition["sha"] != target_sha
          reasons << {
            "code" => "stale_sha",
            "expected" => target_sha,
            "observed" => condition["sha"],
            "detail" => "closed condition was bound to a different commit"
          }
        end
        if !condition["seed"].nil? && !target_seed.nil? &&
           condition["seed"].to_s != target_seed.to_s
          reasons << {
            "code" => "stale_seed",
            "expected" => target_seed,
            "observed" => condition["seed"],
            "detail" => "closed condition was bound to a different seed"
          }
        end
        if nonempty_string?(condition["result"]) &&
           ![nil, "passed", "success", "verified"].include?(normalize_result(condition["result"]))
          reasons << {
            "code" => "unsuccessful_evidence",
            "result" => condition["result"],
            "detail" => "closed condition evidence is not successful"
          }
        end
        {
          "id" => condition.fetch("id"),
          "issue_id" => condition["issue_id"],
          "status" => condition.fetch("status"),
          "source" => condition.fetch("source"),
          "checks" => condition.fetch("checks"),
          "expired" => !reasons.empty?,
          "reasons" => reasons
        }
      end

      expired = rows.select { |row| row["expired"] }
      non_closed = conditions.length - closed.length
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_5_3_closed_condition_expiry_report",
        "work_id" => "GAP.5.3",
        "authority_issue" => 84,
        "target_issue" => 5,
        "status" => if rows.empty?
                      "not_evaluated"
                    elsif expired.empty?
                      "no_expired_closed_conditions"
                    else
                      "expired_conditions_found"
                    end,
        "rule" => "Under #84, a Closed condition whose evidence depends on a flaky/failing check, stale commit/seed, or missing cacheless scheduled run is invalidated and must be reopened/revalidated; retry success does not erase the pre-retry failure.",
        "closed_condition_count" => closed.length,
        "expired_condition_count" => expired.length,
        "non_closed_condition_count" => non_closed,
        "closed_conditions" => rows,
        "expired_conditions" => expired,
        "reopen_required" => !expired.empty?,
        "reason" => if expired.empty?
                      "no Closed conditions expired under the recorded instability inputs"
                    else
                      "#{expired.length} Closed condition(s) expired under #84 rules"
                    end
      }
    end

    def analyze_stability(document, target_sha: nil, target_seed: nil, root: nil,
                          include_assurance: false)
      raise InvalidInput, "stability input must be an object" unless document.is_a?(Hash)

      observations = collect_all_run_observations(document)
      raise InvalidInput, "stability input contains no run results" if observations.empty?

      sha = target_sha || document["sha"] || document["commit"]
      seed = target_seed.nil? ? document["seed"] : target_seed
      sha = sha.to_s.strip if sha
      seed = Integer(seed) if !seed.nil? && seed.to_s.match?(/\A-?\d+\z/)

      # Preserve every pre-retry result, including failed attempts that a retry
      # later turned green.
      pre_retry_results = observations.select { |row| row["pre_retry"] == true }
      retry_results = observations.select { |row| row["retry"] == true }

      groups = observations.group_by do |row|
        [row["sha"].to_s, row["seed"].to_s, row["check"].to_s]
      end
      check_rows = groups.map do |(group_sha, group_seed, check), rows|
        outcomes = rows.map { |row| row["result"] }.uniq.sort
        passed = rows.any? { |row| row["result"] == "passed" }
        non_passed = rows.any? { |row| row["result"] != "passed" }
        flaky = outcomes.length > 1 && passed && non_passed
        pre_retry_outcomes = rows.select { |row| row["pre_retry"] == true }
                                 .map { |row| row["result"] }.uniq.sort
        retry_outcomes = rows.select { |row| row["retry"] == true }
                             .map { |row| row["result"] }.uniq.sort
        {
          "check" => check,
          "sha" => group_sha.empty? ? nil : group_sha,
          "seed" => group_seed.empty? ? nil : group_seed,
          "attempts" => rows.length,
          "outcomes" => outcomes,
          "passed" => passed,
          "non_passed" => non_passed,
          "flaky" => flaky,
          "retry_masked" => flaky && retry_masked?(rows),
          "pre_retry_outcomes" => pre_retry_outcomes,
          "retry_outcomes" => retry_outcomes,
          "run_ids" => rows.map { |row| row["run_id"] }.compact.uniq,
          "observations" => rows.sort_by { |row| [row["attempt"].to_i, row["run_id"].to_s] }
        }
      end
      flaky_checks = check_rows.select { |row| row["flaky"] }
      failing_checks = check_rows.select { |row| row["non_passed"] && !row["flaky"] }
      stable_passing = check_rows.select { |row| row["passed"] && !row["non_passed"] }

      scheduled_observations = observations.select { |row| row["event"].to_s == "schedule" }
      cacheless_scheduled = scheduled_observations.select do |row|
        CACHELESS_MODES.include?(row["cache_mode"].to_s)
      end
      cache_hit_scheduled = scheduled_observations.select do |row|
        CACHE_HIT_MODES.include?(row["cache_mode"].to_s)
      end
      scheduled_cacheless_ok = !cacheless_scheduled.empty? &&
                               cache_hit_scheduled.empty? &&
                               cacheless_scheduled.all? { |row| row["result"] == "passed" }
      cacheless_scheduled_summary = {
        "status" => if cache_hit_scheduled.any?
                      "scheduled_run_used_cache"
                    elsif cacheless_scheduled.empty?
                      scheduled_observations.empty? ? "scheduled_runs_missing" : "cacheless_scheduled_runs_missing"
                    elsif !cacheless_scheduled.all? { |row| row["result"] == "passed" }
                      "cacheless_scheduled_run_failed"
                    else
                      "verified"
                    end,
        "scheduled_run_count" => scheduled_observations.map { |row| row["run_id"] }.uniq.length,
        "cacheless_run_count" => cacheless_scheduled.map { |row| row["run_id"] }.uniq.length,
        "cache_hit_scheduled_count" => cache_hit_scheduled.map { |row| row["run_id"] }.uniq.length,
        "cache_modes" => scheduled_observations.map { |row| row["cache_mode"] }.uniq.sort,
        "all_cacheless_scheduled_passed" => scheduled_cacheless_ok,
        "runs" => cacheless_scheduled.map do |row|
          result = row["result"]
          conclusion = SCHEDULED_CONCLUSION_MAP[result] || result
          {
            "run_id" => row["run_id"],
            "check" => row["check"],
            "cache_mode" => row["cache_mode"],
            "attempt" => row["attempt"],
            "result" => result,
            "conclusion" => conclusion
          }
        end
      }

      closed_conditions = document["closed_conditions"]
      expiry = build_closed_condition_expiry_report(
        closed_conditions: closed_conditions || [],
        target_sha: sha,
        target_seed: seed,
        affected_checks: flaky_checks.map { |row| row["check"] } + failing_checks.map { |row| row["check"] },
        failing_checks: failing_checks.map { |row| row["check"] },
        scheduled_cacheless_ok: scheduled_cacheless_ok,
        root: root,
        include_assurance: include_assurance
      )
      if closed_conditions.nil? && !include_assurance
        expiry = expiry.merge(
          "status" => "not_evaluated",
          "reason" => "no closed_conditions supplied and assurance ledger loading was not requested"
        )
      end

      gaps = []
      gaps << "flaky_checks_detected" unless flaky_checks.empty?
      gaps << "failing_checks_detected" unless failing_checks.empty?
      gaps << "cacheless_scheduled_run_missing_or_failed" unless scheduled_cacheless_ok
      gaps << "expired_closed_conditions" if expiry.fetch("expired_condition_count").positive?
      status = gaps.empty? ? "verified" : "failed"
      reason = if gaps.empty?
                 "no flaky checks, cacheless scheduled validation passed, and no Closed conditions expired"
                 else
                 "instability aggregation found #{gaps.join(', ')}"
                 end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_gap_5_3_instability_report",
        "issue_id" => ISSUE_ID,
        "work_id" => "GAP.5.3",
        "status" => status,
        "reason" => reason,
        "target_sha" => sha,
        "target_seed" => seed,
        "observation_count" => observations.length,
        "group_count" => groups.length,
        "flaky_check_count" => flaky_checks.length,
        "failing_check_count" => failing_checks.length,
        "stable_passing_check_count" => stable_passing.length,
        "flaky_checks" => flaky_checks,
        "failing_checks" => failing_checks,
        "stable_passing_checks" => stable_passing,
        "pre_retry_results" => pre_retry_results,
        "retry_results" => retry_results,
        "pre_retry_result_count" => pre_retry_results.length,
        "retry_result_count" => retry_results.length,
        "retry_results_preserved" => true,
        "cacheless_scheduled" => cacheless_scheduled_summary,
        "closed_condition_expiry" => expiry,
        "closed_conditions_expired" => expiry.fetch("expired_conditions"),
        "closed_conditions_expired_count" => expiry.fetch("expired_condition_count"),
        "gaps" => gaps,
        "limitations" => [
          "Flakiness is inferred from differing outcomes for the same sha/seed/check across recorded attempts.",
          "A failed attempt followed by a passing retry remains in pre_retry_results and is reported as retry_masked.",
          "Closed-condition expiry follows #84 invalidation rules and does not modify GitHub issue state automatically."
        ]
      }
    end

    SCHEDULED_CONCLUSION_MAP = {
      "passed" => "success",
      "failed" => "failure",
      "skipped" => "skipped",
      "timeout" => "timed_out",
      "cancelled" => "cancelled"
    }.freeze
  end
end
