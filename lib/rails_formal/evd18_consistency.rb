# frozen_string_literal: true

require "digest"
require "json"
require_relative "evd18_runner"

module RailsFormal
  # Issue #52 (E18.52.1 / E18.52.2):
  # Strict evidence consistency checker.
  # Rejects contradictions within the same run (passed/verified paired with
  # not_run / unexecuted notes / empty commands / null executed_runs / zero
  # assertions / source SHA-256 mismatch / missing logs / tampered signature /
  # wrong SHA) and distinguishes invalid evidence from unverified evidence
  # (missing external dependencies or pending independent review).
  module Evd18Consistency
    SCHEMA_VERSION = 1
    ISSUE_ID = 52
    WORK_IDS = %w[E18.52.1 E18.52.2].freeze
    HASH_PATTERN = /\A[0-9a-f]{64}\z/.freeze
    SHA_PATTERN = /\A[0-9a-f]{7,40}\z/.freeze

    POSITIVE_STATUSES = %w[
      passed verified verified_locally_pending_clean_checkout_and_independent_review
      verified_locally_pending_human_study_and_independent_review
      verified_tests_only_unmet_external_requirements
      semantic_preservation_verified
    ].freeze

    NOT_RUN_MARKERS = [
      "not_run",
      "not executed",
      "not_probed",
      "shell permission",
      "permission denied",
      "permission rejected",
      "未実行",
      "not_computed"
    ].freeze

    # Fixed negative examples mandated by E18.52.1
    FIXED_NEGATIVE_EXAMPLES = {
      "issue_47_passed_with_not_run_reason" => {
        "issue_id" => 47,
        "status" => "verified",
        "commit" => "1e1b32a370669a85ad97ffd2d87f7c9c3c36e4af",
        "commands" => [
          { "id" => "t", "command" => "ruby -w test/gap_47_oss_benchmark_test.rb", "status" => "passed", "exit_code" => 0 }
        ],
        "test_counts" => { "status" => "passed", "runs" => 7, "assertions" => 0, "failures" => 0, "errors" => 0 },
        "reason" => "shell permission denied; not_run in this session"
      },
      "issue_199_verified_with_verification_status_not_run" => {
        "issue_id" => 199,
        "status" => "verified",
        "commit" => "1e1b32a370669a85ad97ffd2d87f7c9c3c36e4af",
        "verification_status" => "not_run",
        "commands" => [
          { "id" => "t", "command" => "ruby -w test/gap_199_defect_taxonomy_test.rb", "status" => "passed", "exit_code" => 0 }
        ]
      },
      "issue_200_empty_commands_marked_verified" => {
        "issue_id" => 200,
        "status" => "semantic_preservation_verified",
        "commit" => "1e1b32a370669a85ad97ffd2d87f7c9c3c36e4af",
        "commands" => []
      }
    }.freeze

    module_function

    def inspect_evidence(evidence, repo_root: nil, log_dir: nil, signing_key: Evd18Runner::DEFAULT_SIGNING_KEY,
                         expected_target_sha: nil, require_independent_review: false, seen_run_ids: nil)
      invalid_reasons = []
      unverified_reasons = []
      optional_not_run = []

      unless evidence.is_a?(Hash)
        return build_report("invalid", ["evidence_not_object"], [], [])
      end

      status = evidence["status"].to_s
      positive = POSITIVE_STATUSES.include?(status)

      # 1. Commit / target SHA check
      commit_sha = (evidence["target_sha"] || evidence["commit"]).to_s
      if commit_sha.empty? || !commit_sha.match?(SHA_PATTERN)
        invalid_reasons << "missing_or_invalid_commit_sha:#{commit_sha.inspect}"
      elsif expected_target_sha && !commit_sha.start_with?(expected_target_sha.to_s[0, 7]) &&
            !expected_target_sha.to_s.start_with?(commit_sha[0, 7])
        invalid_reasons << "commit_sha_mismatch:expected=#{expected_target_sha}:actual=#{commit_sha}"
      end

      # 2. Commands check: empty commands cannot be positive
      commands = evidence["commands"]
      if !commands.is_a?(Array) || commands.empty?
        if positive
          invalid_reasons << "empty_commands_with_positive_status"
        else
          unverified_reasons << "no_commands_recorded"
        end
      else
        required_cmds = commands.select { |c| c.is_a?(Hash) && c.fetch("required", true) == true }
        optional_cmds = commands.select { |c| c.is_a?(Hash) && c.fetch("required", true) == false }

        optional_cmds.each do |c|
          if %w[not_run skipped].include?(c["status"].to_s) || %w[not_run skipped].include?(c["outcome"].to_s)
            optional_not_run << (c["id"] || c["command"]).to_s
          end
        end

        if required_cmds.empty? && positive
          invalid_reasons << "no_required_commands_with_positive_status"
        end

        required_cmds.each do |c|
          c_status = (c["outcome"] || c["status"]).to_s
          if positive && %w[not_run failed timeout blocked error].include?(c_status)
            invalid_reasons << "required_command_not_passed:#{c['id'] || c['command']}:#{c_status}"
          elsif %w[not_run blocked].include?(c_status)
            unverified_reasons << "required_command_#{c_status}:#{c['id'] || c['command']}"
          end
          if c_status == "passed" && c["exit_code"] != 0
            invalid_reasons << "passed_command_nonzero_exit:#{c['id'] || c['command']}:#{c['exit_code'].inspect}"
          end
          if c["kind"] == "minitest" && c_status == "passed"
            metrics = c["metrics"]
            if !metrics.is_a?(Hash) || metrics["parsed"] != true || metrics["runs"].to_i <= 0 || metrics["assertions"].to_i <= 0
              invalid_reasons << "missing_machine_readable_minitest_metrics:#{c['id']}"
            end
          end
        end
      end

      # 3. Contradiction checks when status is positive
      if positive
        # verification_status = not_run (#199 pattern)
        if evidence["verification_status"].to_s == "not_run"
          invalid_reasons << "contradiction_verification_status_not_run"
        end
        # criteria / reason / notes containing not_run markers (#47, #198, #211 pattern)
        reason_text = [evidence["reason"], evidence["note"], evidence["notes"]].compact.map(&:to_s).join(" ").downcase
        if NOT_RUN_MARKERS.any? { |m| reason_text.include?(m) }
          invalid_reasons << "contradiction_positive_status_with_not_run_text"
        end
        if evidence["criteria"].is_a?(Hash)
          evidence["criteria"].each do |cid, detail|
            next unless detail.is_a?(Hash)

            if %w[not_run implemented_not_run].include?(detail["status"].to_s) ||
               detail["verification"].to_s == "not_run"
              invalid_reasons << "contradiction_criterion_not_run:#{cid}"
            end
          end
        end
      end

      # 4. Test counts checks (#47, #178, assertion-only pattern)
      tc = evidence["test_counts"]
      if tc.is_a?(Hash)
        if !tc["runs"].nil? && tc.key?("executed_runs") && tc["executed_runs"].nil?
          invalid_reasons << "contradiction_runs_set_but_executed_runs_null"
        end
        if tc["status"].to_s == "passed" || (positive && tc["runs"].to_i > 0)
          if tc["runs"].to_i > 0 && tc.key?("assertions") && tc["assertions"].to_i == 0
            invalid_reasons << "contradiction_runs_positive_but_zero_assertions"
          end
          if tc["assertions"].to_i > 0 && !tc.key?("runs") && !tc.key?("failures")
            invalid_reasons << "assertions_only_without_runs_and_failures"
          end
          if tc["failures"].to_i > 0 || tc["errors"].to_i > 0
            invalid_reasons << "positive_status_with_nonzero_failures_or_errors"
          end
        end
      end

      # 5. Source file SHA-256 verification (#37, #191, #5/#10/#29/#45/#47/#50/#178/#198/#199/#211/#212 pattern)
      input_hashes = evidence["input_artifact_hashes"]
      if input_hashes.is_a?(Hash)
        if input_hashes["status"].to_s == "not_run" && positive
          invalid_reasons << "input_hashes_not_run_with_positive_status"
        else
          hash_map = input_hashes["files"].is_a?(Hash) ? input_hashes["files"] : input_hashes
          hash_map.each do |rel, expected_hex|
            next if %w[status note hash_note].include?(rel.to_s)

            if expected_hex.nil? || !expected_hex.to_s.match?(HASH_PATTERN)
              invalid_reasons << "invalid_or_missing_input_hash:#{rel}" if positive
            elsif repo_root
              full = File.join(repo_root, rel.to_s)
              if !File.file?(full)
                invalid_reasons << "input_file_missing:#{rel}"
              else
                actual_hex = Digest::SHA256.file(full).hexdigest
                if actual_hex != expected_hex.to_s
                  invalid_reasons << "input_hash_mismatch:#{rel}:expected=#{expected_hex[0, 10]}:actual=#{actual_hex[0, 10]}"
                end
              end
            end
          end
        end
      end

      # 6. Runner signature & raw logs verification (when artifact is from #181 runner)
      if evidence["kind"] == Evd18Runner::RESULT_KIND || evidence.key?("signature")
        if log_dir.nil?
          invalid_reasons << "log_dir_required_for_runner_artifact"
        else
          runner_check = Evd18Runner.verify_runner_artifact(
            evidence, log_dir: log_dir, signing_key: signing_key,
                      expected_target_sha: expected_target_sha, seen_run_ids: seen_run_ids
          )
          invalid_reasons.concat(runner_check["errors"]) unless runner_check["valid"]
        end
      end

      # 7. Unmet external requirements & independent review
      if Array(evidence["unmet_external_requirements"]).any?
        unverified_reasons << "unmet_external_requirements:#{Array(evidence['unmet_external_requirements']).length}"
      end

      review_status = evidence.dig("independent_review", "status").to_s
      if require_independent_review && review_status != "approved"
        unverified_reasons << "independent_review_not_approved:#{review_status.empty? ? 'missing' : review_status}"
      end

      final_status = if invalid_reasons.any?
                       "invalid"
                     elsif unverified_reasons.any? || !positive
                       "unverified"
                     else
                       "verified"
                     end

      build_report(final_status, invalid_reasons.uniq, unverified_reasons.uniq, optional_not_run.uniq)
    end

    def build_report(status, invalid_reasons, unverified_reasons, optional_not_run)
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_evd18_consistency_report",
        "issue_id" => ISSUE_ID,
        "work_ids" => WORK_IDS,
        "status" => status,
        "invalid_reasons" => invalid_reasons,
        "unverified_reasons" => unverified_reasons,
        "optional_not_run" => optional_not_run
      }
    end

    def verify_fixed_negatives
      results = FIXED_NEGATIVE_EXAMPLES.transform_values do |example|
        report = inspect_evidence(example)
        {
          "rejected_as_invalid" => report["status"] == "invalid",
          "status" => report["status"],
          "invalid_reasons" => report["invalid_reasons"]
        }
      end
      {
        "all_rejected" => results.values.all? { |r| r["rejected_as_invalid"] },
        "cases" => results
      }
    end
  end
end
