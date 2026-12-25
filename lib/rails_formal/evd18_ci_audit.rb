# frozen_string_literal: true

require "json"
require "digest"

module RailsFormal
  # Issue #5 (E18.5.1):
  # Compares the 1e1b32a push (run 49600900122's 9 jobs and 22 workflow failures)
  # against the previous ac2d013 push snapshot without guessing causes from missing
  # steps or BlobNotFound. Distinguishes pre-runner vs post-runner failures via
  # minimal diagnostic job start records and Actions notifications, and rejects
  # local test success as a substitute for hosted CI recovery.
  module Evd18CiAudit
    SCHEMA_VERSION = 1
    ISSUE_ID = 5
    WORK_ID = "E18.5.1"

    module_function

    def read_json_utf(path)
      raw = File.binread(path)
      text = if raw.bytesize >= 2 && raw.bytes[0] == 0xFF && raw.bytes[1] == 0xFE
               raw.force_encoding(Encoding::UTF_16LE).encode(Encoding::UTF_8).sub(/\A\uFEFF/, "")
             elsif raw.bytesize >= 2 && raw.bytes[0] == 0xFE && raw.bytes[1] == 0xFF
               raw.force_encoding(Encoding::UTF_16BE).encode(Encoding::UTF_8).sub(/\A\uFEFF/, "")
             else
               raw.force_encoding(Encoding::UTF_8).sub(/\A\uFEFF/, "")
             end
      JSON.parse(text)
    end

    def classify_job(job, actions_notification: nil)
      steps = Array(job["steps"])
      started_at = job["started_at"]
      completed_at = job["completed_at"]
      conclusion = job["conclusion"].to_s

      if conclusion == "success"
        return { "job_id" => job["id"], "name" => job["name"], "phase" => "completed", "classification" => "success", "reason" => "job_succeeded" }
      end

      if steps.empty?
        if actions_notification.to_s.downcase.include?("billing") || actions_notification.to_s.downcase.include?("spending limit")
          { "job_id" => job["id"], "name" => job["name"], "phase" => "pre_runner", "classification" => "pre_runner_failure_confirmed_by_notification", "reason" => "actions_billing_or_quota_notification" }
        else
          # Never guess cause from missing steps / BlobNotFound alone
          { "job_id" => job["id"], "name" => job["name"], "phase" => "undetermined", "classification" => "cause_undetermined", "reason" => "steps_missing_and_no_actions_notification" }
        end
      elsif started_at && completed_at
        failed_step = steps.find { |s| s["conclusion"].to_s == "failure" }
        {
          "job_id" => job["id"],
          "name" => job["name"],
          "phase" => "post_runner",
          "classification" => failed_step ? "post_runner_step_failure" : "post_runner_failure",
          "first_failed_step" => failed_step ? failed_step["name"] : nil,
          "reason" => failed_step ? "step_failed:#{failed_step['name']}" : "job_failed_after_runner_start"
        }
      else
        { "job_id" => job["id"], "name" => job["name"], "phase" => "undetermined", "classification" => "cause_undetermined", "reason" => "incomplete_job_metadata" }
      end
    end

    def compare_snapshots(prev_runs_path:, current_runs_path:, current_jobs_path:, actions_notification: nil)
      prev_runs = read_json_utf(prev_runs_path)
      curr_runs = read_json_utf(current_runs_path)
      curr_jobs = read_json_utf(current_jobs_path)

      prev_list = Array(prev_runs["workflow_runs"])
      curr_list = Array(curr_runs["workflow_runs"])
      jobs_list = Array(curr_jobs["jobs"])

      classified_jobs = jobs_list.map { |j| classify_job(j, actions_notification: actions_notification) }

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_evd18_ci_audit",
        "issue_id" => ISSUE_ID,
        "work_id" => WORK_ID,
        "previous_push" => {
          "total_runs" => prev_list.length,
          "failed_runs" => prev_list.count { |r| r["conclusion"] == "failure" },
          "sha" => prev_list.first&.dig("head_sha")
        },
        "current_push" => {
          "total_runs" => curr_list.length,
          "failed_runs" => curr_list.count { |r| r["conclusion"] == "failure" },
          "sha" => curr_list.first&.dig("head_sha")
        },
        "run_49600900122_jobs" => {
          "total_jobs" => jobs_list.length,
          "classified" => classified_jobs,
          "undetermined_count" => classified_jobs.count { |j| j["classification"] == "cause_undetermined" },
          "pre_runner_count" => classified_jobs.count { |j| j["phase"] == "pre_runner" },
          "post_runner_count" => classified_jobs.count { |j| j["phase"] == "post_runner" }
        },
        "hosted_ci_recovered" => false,
        "hosted_ci_status" => "blocked_hosted_ci_not_recovered"
      }
    end

    # E18.5.1: Reconcile hosted required jobs for the same SHA; local success NEVER substitutes for hosted CI.
    def evaluate_hosted_recovery(target_sha:, required_jobs:, hosted_results:, local_results: nil)
      hosted_map = Array(hosted_results).each_with_object({}) { |r, h| h[r["name"].to_s] = r }
      missing = []
      failed = []
      sha_mismatch = []
      missing_logs = []

      Array(required_jobs).each do |name|
        row = hosted_map[name.to_s]
        if row.nil?
          missing << name.to_s
          next
        end
        sha_mismatch << name.to_s unless row["head_sha"].to_s == target_sha.to_s
        failed << name.to_s unless row["conclusion"].to_s == "success"
        missing_logs << name.to_s if row["log_sha256"].to_s.empty?
      end

      local_all_passed = Array(local_results).any? && Array(local_results).all? { |r| r["exit_code"] == 0 }
      hosted_ok = Array(required_jobs).any? && missing.empty? && failed.empty? && sha_mismatch.empty? && missing_logs.empty?

      {
        "schema_version" => SCHEMA_VERSION,
        "issue_id" => ISSUE_ID,
        "work_id" => WORK_ID,
        "target_sha" => target_sha,
        "hosted_recovered" => hosted_ok,
        "local_substitute_rejected" => (!hosted_ok && local_all_passed),
        "status" => hosted_ok ? "hosted_verified" : "hosted_unrecovered",
        "missing_required_jobs" => missing,
        "failed_required_jobs" => failed,
        "sha_mismatch_jobs" => sha_mismatch,
        "missing_log_jobs" => missing_logs
      }
    end
  end
end
