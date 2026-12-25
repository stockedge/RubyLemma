# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "time"
require "tmpdir"
require_relative "gap_212_distribution"
require_relative "ml50_ci"
require_relative "understanding_debt_eval"

module RailsFormal
  # W-G4 local release preparation:
  #   - reproducible offline demo transcript with explicit scope labels,
  #   - fail-closed local release readiness checks over the bundled distribution,
  #     project/dependency licenses, secret inclusion, CI workflow text (never
  #     executed here), saved-candidate-vs-real-AI disclosure, and release draft.
  #
  # The module reuses Gap212Distribution for package build/verify, ML50CI for
  # SBOM/license/secret policy checks, and UnderstandingDebtEval scope labels.
  # It never publishes, uploads, pushes, merges, calls an external API, or runs CI.
  module G4ReleaseReadiness
    SCHEMA_VERSION = 1
    REPORT_KIND = "rails_formal_g4_release_readiness_report"
    TRANSCRIPT_KIND = "rails_formal_g4_offline_demo_transcript"
    REPOSITORY_ROOT = File.expand_path("../..", __dir__)
    API_KEY_ENV_KEYS = %w[CF_AI_REVIEW_URL CF_AUTH_TOKEN CF_AI_MODEL].freeze
    REQUIRED_LOCK_PATHS = %w[
      rails_example/Gemfile.lock
      vendor/ruby-lean/Gemfile.lock
      tools/quint/package-lock.json
      ml50/dependencies.json
      ml50/rubygems-metadata.json
    ].freeze
    RELEASE_SCAN_PATHS = %w[
      README.md
      README.ja.md
      LICENSE
      docs/reports/RELEASE_DRAFT.md
      docs/rails_formal/INSTALL_EN.md
      docs/rails_formal/INSTALL_JA.md
      tools/run_spec_only_demo.rb
      lib/rails_formal/gap_50_release_gate.rb
      lib/rails_formal/gap_212_distribution.rb
      lib/rails_formal/understanding_debt_eval.rb
      lib/rails_formal/g4_release_readiness.rb
      rails_formal/evidence/work8_end_to_end_demo.json
      rails_formal/evidence/work8_understanding_50q_report.json
      rails_formal/evidence/g4_offline_demo_transcript.json
    ].freeze
    README_EN_TOP_MARKERS = [
      "internal neutral fixture",
      "saved candidate replay",
      "real ai inference",
      "no external api key",
      "general human understanding-debt reduction",
      "ruby tools/run_spec_only_demo.rb",
      "output example",
      "proof scope",
      "boundaries",
      "reproduce"
    ].freeze
    README_JA_TOP_MARKERS = [
      "対象者",
      "実行コマンド",
      "出力例",
      "証明範囲",
      "限界・非主張",
      "再現方法",
      "保存済み候補の再生",
      "実ai推論",
      "外部apiキー不要",
      "一般的な人手理解負債削減",
      "ruby tools/run_spec_only_demo.rb"
    ].freeze
    RELEASE_DRAFT_MARKERS = [
      "internal local release draft only",
      "no external publication, upload, push, or merge",
      "rails_formal/evidence/g4_release_readiness.json",
      "live real-ai evaluation: blocked/not_run",
      "human evaluation: not_run",
      "measured line reduction: not_measured",
      "## license"
    ].freeze
    CI_REQUIRED_TEST_MARKERS = %w[
      test/gap_50_release_gate_test.rb
      test/gap_212_distribution_test.rb
      test/understanding_debt_eval_test.rb
      test/work8_real_ai_eval_test.rb
    ].freeze

    module_function

    # ---- Offline demo transcript -------------------------------------------------------

    def demo_stdout_lines(demo, evaluation)
      q1 = demo.dig("steps", "q1_guaranteed_approval_50000")
      q2 = demo.dig("steps", "q2_out_of_scope_notification_refused")
      q3 = demo.dig("steps", "q3_pr_diff_at_100000")
      q4 = demo.dig("steps", "q4_underspecified_discount_101_10")
      q5 = demo.dig("steps", "q5_after_impl_mutation_stale")
      lines = [
        "DEMO_Q1=#{q1['status']}(#{q1['answer']}) Q2=#{q2['status']} " \
        "Q3=#{q3['answer']} Q4=#{q4['status']} " \
        "Q5=#{q5['status']}/#{demo.dig('steps', 'q5_reverification_diagnosis')}"
      ]
      Array(evaluation["arms"]).each do |arm|
        lines << "ARM=#{arm['arm_id']} ACC=#{arm['overall_accuracy_with_appropriate_abstention']} " \
                 "ERR=#{arm['asserted_error_rate']} ANS=#{arm['answered']}/#{arm['total_questions']} " \
                 "LINES=#{arm['impl_lines_read']}"
      end
      lines
    end

    def build_offline_demo_transcript(demo:, evaluation:, stdout_lines: nil, env: ENV)
      lines = stdout_lines || demo_stdout_lines(demo, evaluation)
      labels = UnderstandingDebtEval.scope_labels
      present_keys = API_KEY_ENV_KEYS.select { |key| !env[key].to_s.strip.empty? }
      steps = demo.fetch("steps")
      transcript = {
        "schema_version" => SCHEMA_VERSION,
        "kind" => TRANSCRIPT_KIND,
        "scope_labels" => labels,
        "environment" => {
          "api_key_env_keys_checked" => API_KEY_ENV_KEYS.dup,
          "api_key_env_keys_present" => present_keys,
          "api_key_free_environment_observed" => present_keys.empty?,
          "external_api_keys_required" => false,
          "external_network_required" => false,
          "note" => "Only key names are recorded; values are never read into the transcript. The demo performs deterministic saved-candidate replay without network or external API access."
        },
        "saved_candidate_replay_vs_real_ai" => {
          "saved_candidate_replay" => true,
          "real_ai_inference" => false,
          "external_api_keys_required" => false,
          "live_real_ai_report" => "rails_formal/evidence/work8_real_ai_understanding_eval.json",
          "live_real_ai_status" => "separate_report; blocked_or_not_run unless credentials were explicitly provided",
          "statement" => "This transcript is saved-candidate replay on an internal neutral fixture, not real AI inference. It does not claim general human understanding-debt reduction and line reduction is modeled, not measured (measured=false)."
        },
        "steps_summary" => {
          "q1_guaranteed_approval_50000" => steps.fetch("q1_guaranteed_approval_50000").slice("status", "answer"),
          "q2_out_of_scope_notification_refused" => steps.fetch("q2_out_of_scope_notification_refused").slice("status", "answer"),
          "q3_pr_diff_at_100000" => steps.fetch("q3_pr_diff_at_100000").slice("status", "answer"),
          "q4_underspecified_discount_101_10" => steps.fetch("q4_underspecified_discount_101_10").slice(
            "status", "answer", "clarification_prompt_ja", "distinguishing_example"
          ),
          "q5_after_impl_mutation_stale" => steps.fetch("q5_after_impl_mutation_stale").slice("status", "answer", "stale_artifacts"),
          "q5_reverification_diagnosis" => demo.dig("steps", "q5_reverification_diagnosis"),
          "q5_reverification_counterexample_input" => demo.dig("steps", "q5_reverification_counterexample_input")
        },
        "arms_summary" => Array(evaluation["arms"]).map do |arm|
          arm.slice(
            "arm_id", "total_questions", "answered", "correct_answered", "wrong_asserted",
            "abstained", "appropriate_abstentions", "unnecessary_abstentions",
            "effective_accuracy", "answerable_rate", "judgment_appropriateness",
            "asserted_error_rate", "overall_accuracy_with_appropriate_abstention",
            "impl_lines_read"
          )
        end,
        "line_reference_comparison" => evaluation.fetch("impl_line_reference_comparison_deterministic_model"),
        "g4_measurement_status" => evaluation.fetch("g4_measurement_status"),
        "output_lines" => lines,
        "reproduce_command" => "ruby tools/run_spec_only_demo.rb"
      }
      transcript["semantic_digest"] = Gap212Distribution.digest_json(transcript)
      transcript
    end

    # ---- Release readiness checks ------------------------------------------------------

    def distribution_report(root: REPOSITORY_ROOT, package_dir:)
      blockers = []
      source_root = File.expand_path(root.to_s)
      destination = File.expand_path(package_dir.to_s)
      begin
        Gap212Distribution.build_package(output: destination, version: "v1", root: source_root)
        verification = Gap212Distribution.verify_package(destination, expected_version: "v1")
      rescue StandardError => error
        return {
          "status" => "failed",
          "verified" => false,
          "blockers" => [{ "kind" => "distribution_build_or_verify_failed", "reason" => "#{error.class}: #{error.message}" }]
        }
      end
      blockers << { "kind" => "distribution_verify_failed", "reason" => "#{verification['reason']}: #{verification['detail']}" } unless verification["status"] == "verified"
      manifest = JSON.parse(File.read(File.join(destination, "manifest.json"), encoding: "utf-8"))
      files = Gap212Distribution.read_package_files(destination)
      source_license = File.join(source_root, "LICENSE")
      license_bundled = files.key?("payload/LICENSE") &&
                        File.file?(source_license) &&
                        files["payload/LICENSE"] == File.binread(source_license)
      blockers << { "kind" => "license_not_bundled", "reason" => "distribution package must include payload/LICENSE matching repository LICENSE" } unless license_bundled
      unless manifest.dig("package", "license") == "MIT" && manifest.dig("package", "license_file") == "payload/LICENSE"
        blockers << { "kind" => "manifest_license_metadata_missing", "reason" => "manifest must declare MIT license at payload/LICENSE" }
      end
      unless manifest.dig("package", "publication_included") == false
        blockers << { "kind" => "publication_flag_must_be_false", "reason" => "distribution manifest must not include publication tooling" }
      end
      {
        "status" => blockers.empty? ? "passed" : "failed",
        "verified" => verification["status"] == "verified",
        "package_version" => manifest.dig("package", "version"),
        "release_channel" => manifest.dig("package", "release_channel"),
        "file_count" => manifest.dig("contents", "file_count"),
        "manifest_sha256" => verification["manifest_sha256"],
        "package_tar_sha256" => verification["package_sha256"],
        "license_bundled" => license_bundled,
        "license" => manifest.dig("package", "license"),
        "publication_included" => manifest.dig("package", "publication_included"),
        "verification_status" => verification["status"],
        "blockers" => blockers
      }
    end

    def project_license_report(root: REPOSITORY_ROOT)
      path = File.join(File.expand_path(root.to_s), "LICENSE")
      unless File.file?(path)
        return { "status" => "failed", "blockers" => [{ "kind" => "license_missing", "reason" => "LICENSE file is missing" }] }
      end
      text = File.read(path, encoding: "utf-8").gsub("\r\n", "\n")
      blockers = []
      blockers << { "kind" => "license_not_mit", "reason" => "LICENSE must contain the MIT License text" } unless text.include?("MIT License")
      blockers << { "kind" => "license_permission_text_missing", "reason" => "LICENSE must contain the MIT permission grant" } unless text.include?("Permission is hereby granted, free of charge")
      {
        "status" => blockers.empty? ? "passed" : "failed",
        "path" => "LICENSE",
        "detected_license" => blockers.empty? ? "MIT" : "unknown",
        "sha256" => Digest::SHA256.file(path).hexdigest,
        "blockers" => blockers
      }
    end

    def verify_sbom_lock_bindings(sbom:, root:, required_paths: [])
      blockers = []
      unless sbom.is_a?(Hash) && sbom["spdxVersion"] == "SPDX-2.3" &&
             sbom["packages"].is_a?(Array) && !sbom["packages"].empty?
        return {
          "status" => "failed",
          "bound_paths" => [],
          "blockers" => [{ "kind" => "sbom_invalid", "reason" => "SBOM must be SPDX-2.3 JSON with a nonempty package list" }]
        }
      end
      lock_digests = begin
        JSON.parse(sbom["comment"].to_s)
      rescue JSON::ParserError
        nil
      end
      unless lock_digests.is_a?(Hash) && !lock_digests.empty?
        return {
          "status" => "failed",
          "bound_paths" => [],
          "blockers" => [{ "kind" => "sbom_lock_bindings_missing", "reason" => "SBOM comment must map lockfile paths to SHA-256 digests" }]
        }
      end
      base = File.expand_path(root.to_s)
      Array(required_paths).each do |required|
        unless lock_digests.key?(required)
          blockers << { "kind" => "sbom_required_lock_missing", "reason" => "SBOM does not bind required input #{required}" }
        end
      end
      bound = []
      lock_digests.keys.sort.each do |relative|
        unless relative.is_a?(String) && Gap212Distribution.relative_path?(relative)
          blockers << { "kind" => "sbom_unsafe_lock_path", "reason" => "SBOM lock path is unsafe: #{relative.inspect}" }
          next
        end
        absolute = File.join(base, *relative.split("/"))
        unless File.file?(absolute)
          blockers << { "kind" => "sbom_lock_missing", "reason" => "SBOM bound input is missing: #{relative}" }
          next
        end
        actual = Digest::SHA256.hexdigest(File.binread(absolute).gsub("\r\n", "\n"))
        expected = lock_digests[relative].to_s
        if actual != expected
          blockers << { "kind" => "sbom_lock_digest_mismatch", "reason" => "SBOM bound input changed: #{relative}" }
        else
          bound << relative
        end
      end
      {
        "status" => blockers.empty? ? "passed" : "failed",
        "bound_paths" => bound,
        "blockers" => blockers
      }
    end

    def dependency_inventory_report(root: REPOSITORY_ROOT)
      base = File.expand_path(root.to_s)
      blockers = []
      plan_path = File.join(base, "ml50", "ci_plan.json")
      sbom_path = File.join(base, "ml50", "locked.spdx.json")
      missing = [plan_path, sbom_path, *REQUIRED_LOCK_PATHS.map { |rel| File.join(base, *rel.split("/")) }].reject { |path| File.file?(path) }
      unless missing.empty?
        return {
          "status" => "failed",
          "blockers" => missing.map do |path|
            rel = Gap212Distribution.portable_relpath(path, base)
            { "kind" => "dependency_input_missing", "reason" => "missing dependency input #{rel}" }
          end
        }
      end
      begin
        plan = JSON.parse(File.read(plan_path, encoding: "utf-8"))
        sbom = JSON.parse(File.read(sbom_path, encoding: "utf-8"))
      rescue JSON::ParserError => error
        return { "status" => "failed", "blockers" => [{ "kind" => "dependency_json_invalid", "reason" => error.message }] }
      end
      plan_report = ML50CI.validate_plan!(plan)
      unless plan_report["ok"] == true
        blockers << { "kind" => "ci_plan_invalid", "reason" => Array(plan_report["blockers"]).join("; ") }
      end
      bindings = verify_sbom_lock_bindings(sbom: sbom, root: base, required_paths: REQUIRED_LOCK_PATHS)
      blockers.concat(bindings["blockers"])
      describe_ids = Array(sbom["documentDescribes"])
      package_ids = Array(sbom["packages"]).map { |entry| entry.is_a?(Hash) ? entry["SPDXID"] : nil }
      unless !describe_ids.empty? && describe_ids.uniq.length == describe_ids.length && (describe_ids - package_ids).empty?
        blockers << { "kind" => "sbom_describes_mismatch", "reason" => "documentDescribes must match package SPDXIDs" }
      end
      {
        "status" => blockers.empty? ? "passed" : "failed",
        "plan_valid" => plan_report["ok"] == true,
        "plan_digest" => plan_report["plan_digest"],
        "package_count" => package_ids.compact.length,
        "bound_input_count" => bindings["bound_paths"].length,
        "bound_paths" => bindings["bound_paths"],
        "lock_digests_verified" => bindings["status"] == "passed",
        "blockers" => blockers
      }
    end

    def scan_sbom_policy(sbom:, policy:)
      unless sbom.is_a?(Hash) && policy.is_a?(Hash) && policy["allow"].is_a?(Array) && !policy["allow"].empty?
        return {
          "status" => "failed",
          "component_count" => 0,
          "license_counts" => {},
          "blockers" => [{ "kind" => "license_policy_invalid", "reason" => "SBOM and a nonempty allow-list policy are required" }]
        }
      end
      report = ML50CI.scan_sbom(sbom: sbom, policy: policy)
      {
        "status" => report["status"] == "passed" ? "passed" : "failed",
        "component_count" => report["component_count"],
        "license_counts" => report["license_counts"],
        "blockers" => report["blockers"]
      }
    rescue StandardError => error
      {
        "status" => "failed",
        "component_count" => 0,
        "license_counts" => {},
        "blockers" => [{ "kind" => "license_scan_error", "reason" => "#{error.class}: #{error.message}" }]
      }
    end

    def dependency_license_report(root: REPOSITORY_ROOT)
      base = File.expand_path(root.to_s)
      plan_path = File.join(base, "ml50", "ci_plan.json")
      sbom_path = File.join(base, "ml50", "locked.spdx.json")
      blockers = []
      blockers << { "kind" => "ci_plan_missing", "reason" => "missing ml50/ci_plan.json" } unless File.file?(plan_path)
      blockers << { "kind" => "locked_sbom_missing", "reason" => "missing ml50/locked.spdx.json" } unless File.file?(sbom_path)
      return { "status" => "failed", "component_count" => 0, "license_counts" => {}, "blockers" => blockers } unless blockers.empty?

      plan = JSON.parse(File.read(plan_path, encoding: "utf-8"))
      sbom = JSON.parse(File.read(sbom_path, encoding: "utf-8"))
      policy = plan.fetch("sbom_policy").merge(
        "allow" => plan.fetch("license_policy").fetch("allow"),
        "deny" => plan.fetch("license_policy").fetch("deny")
      )
      scan_sbom_policy(sbom: sbom, policy: policy)
    rescue JSON::ParserError, KeyError => error
      {
        "status" => "failed",
        "component_count" => 0,
        "license_counts" => {},
        "blockers" => [{ "kind" => "license_input_invalid", "reason" => "#{error.class}: #{error.message}" }]
      }
    end

    def scan_secrets_for(root:, paths:)
      result = ML50CI.scan_secrets(paths: paths, root: File.expand_path(root.to_s))
      {
        "status" => result["status"] == "passed" ? "passed" : "failed",
        "finding_count" => result["finding_count"],
        "findings" => result["findings"],
        "blockers" => result["blockers"]
      }
    rescue StandardError => error
      {
        "status" => "failed",
        "finding_count" => 0,
        "findings" => [],
        "blockers" => [{ "kind" => "secret_scan_error", "reason" => "#{error.class}: #{error.message}" }]
      }
    end

    def secret_scan_report(root: REPOSITORY_ROOT, package_dir:, extra_paths: [])
      base = File.expand_path(root.to_s)
      release_paths = (RELEASE_SCAN_PATHS + Array(extra_paths)).uniq
      release_result = scan_secrets_for(root: base, paths: release_paths)
      package_file_count = 0
      package_result = if package_dir && File.directory?(package_dir)
                         package_files = Gap212Distribution.read_package_files(package_dir).keys.sort
                         package_file_count = package_files.length
                         scan_secrets_for(root: package_dir, paths: package_files)
                       else
                         {
                           "status" => "failed",
                           "finding_count" => 0,
                           "findings" => [],
                           "blockers" => [{ "kind" => "distribution_package_missing", "reason" => "distribution package is unavailable for secret scan" }]
                         }
                       end
      blockers = release_result["blockers"].map { |row| row.merge("scope" => "release_files") } +
                 package_result["blockers"].map { |row| row.merge("scope" => "distribution_package") }
      findings = release_result["findings"].map { |row| row.merge("scope" => "release_files") } +
                 package_result["findings"].map { |row| row.merge("scope" => "distribution_package") }
      {
        "status" => release_result["status"] == "passed" && package_result["status"] == "passed" ? "passed" : "failed",
        "release_file_count" => release_paths.length,
        "package_file_count" => package_file_count,
        "finding_count" => findings.length,
        "findings" => findings,
        "blockers" => blockers
      }
    end

    def inspect_ci_workflow(root: REPOSITORY_ROOT)
      base = File.expand_path(root.to_s)
      path = File.join(base, ".github", "workflows", "lean_action_ci.yml")
      unless File.file?(path)
        return {
          "status" => "failed",
          "ci_executed" => false,
          "inspection_mode" => "static_text_only",
          "blockers" => [{ "kind" => "ci_workflow_missing", "reason" => "missing .github/workflows/lean_action_ci.yml" }]
        }
      end
      text = File.read(path, encoding: "utf-8").gsub("\r\n", "\n")
      blockers = []
      read_only_permissions = text.match?(/^permissions:\s*\n\s+contents:\s*read\s*$/)
      blockers << { "kind" => "ci_permissions_not_read_only", "reason" => "CI must declare top-level permissions with contents: read" } unless read_only_permissions
      blockers << { "kind" => "ci_pull_request_target_forbidden", "reason" => "CI must not use pull_request_target" } if text.include?("pull_request_target")
      if text.include?("write-all") || text.match?(/^\s*[A-Za-z_-]+:\s*write\s*$/i)
        blockers << { "kind" => "ci_write_permission_forbidden", "reason" => "CI must not grant write permissions" }
      end
      if text.match?(/\bsecrets\.[A-Za-z0-9_]+/)
        blockers << { "kind" => "ci_secret_reference_forbidden", "reason" => "CI workflow must not reference repository secrets" }
      end
      missing_tests = CI_REQUIRED_TEST_MARKERS.reject { |marker| text.include?(marker) }
      missing_tests.each do |marker|
        blockers << { "kind" => "ci_required_test_missing", "reason" => "CI workflow does not invoke #{marker}" }
      end
      %w[pull_request push].each do |trigger|
        blockers << { "kind" => "ci_trigger_missing", "reason" => "CI workflow is missing #{trigger} trigger" } unless text.match?(/^  #{Regexp.escape(trigger)}:/)
      end
      {
        "status" => blockers.empty? ? "passed" : "failed",
        "path" => ".github/workflows/lean_action_ci.yml",
        "sha256" => Digest::SHA256.file(path).hexdigest,
        "ci_executed" => false,
        "inspection_mode" => "static_text_only",
        "read_only_permissions" => read_only_permissions,
        "required_tests_present" => missing_tests.empty?,
        "missing_test_markers" => missing_tests,
        "blockers" => blockers
      }
    end

    def disclosure_report(root: REPOSITORY_ROOT)
      base = File.expand_path(root.to_s)
      blockers = []
      readme_results = {}
      {
        "README.md" => { markers: README_EN_TOP_MARKERS, label: "EN" },
        "README.ja.md" => { markers: README_JA_TOP_MARKERS, label: "JA" }
      }.each do |relative, spec|
        path = File.join(base, relative)
        unless File.file?(path)
          blockers << { "kind" => "readme_missing", "reason" => "missing #{relative}" }
          readme_results[relative] = { "status" => "failed", "missing_markers" => spec[:markers] }
          next
        end
        top = File.read(path, encoding: "utf-8")[0, 8000].to_s
        haystack = top.downcase
        missing = spec[:markers].reject { |marker| haystack.include?(marker.downcase) }
        missing.each do |marker|
          blockers << { "kind" => "readme_top_marker_missing", "reason" => "#{relative} top summary is missing #{marker.inspect}" }
        end
        readme_results[relative] = {
          "status" => missing.empty? ? "passed" : "failed",
          "top_characters_checked" => top.length,
          "missing_markers" => missing
        }
      end

      transcript_path = File.join(base, "rails_formal", "evidence", "g4_offline_demo_transcript.json")
      transcript_result = { "status" => "failed", "path" => "rails_formal/evidence/g4_offline_demo_transcript.json" }
      if File.file?(transcript_path)
        begin
          transcript = JSON.parse(File.read(transcript_path, encoding: "utf-8"))
        rescue JSON::ParserError => error
          blockers << { "kind" => "demo_transcript_invalid_json", "reason" => error.message }
          transcript = nil
        end
        if transcript.is_a?(Hash)
          before_transcript_blockers = blockers.length
          labels = transcript["scope_labels"]
          expected_labels = UnderstandingDebtEval.scope_labels
          label_mismatches = if labels.is_a?(Hash)
                               expected_labels.keys.reject { |key| labels[key] == expected_labels[key] }
                             else
                               expected_labels.keys
                             end
          label_mismatches.each do |key|
            blockers << { "kind" => "demo_transcript_scope_label_mismatch", "reason" => "scope_labels.#{key} must equal the explicit non-claim value" }
          end
          env = transcript["environment"]
          unless env.is_a?(Hash) && env["api_key_free_environment_observed"] == true &&
                 env["external_api_keys_required"] == false && Array(env["api_key_env_keys_present"]).empty?
            blockers << { "kind" => "demo_transcript_api_key_environment", "reason" => "transcript must record an API-key-free environment without key values" }
          end
          replay = transcript["saved_candidate_replay_vs_real_ai"]
          unless replay.is_a?(Hash) && replay["saved_candidate_replay"] == true &&
                 replay["real_ai_inference"] == false && replay["external_api_keys_required"] == false &&
                 replay["statement"].is_a?(String) && replay["statement"].include?("not real AI inference")
            blockers << { "kind" => "demo_transcript_replay_disclosure_missing", "reason" => "transcript must distinguish saved-candidate replay from real AI inference" }
          end
          recomputed = Gap212Distribution.digest_json(transcript.reject { |key, _| key == "semantic_digest" })
          unless transcript["kind"] == TRANSCRIPT_KIND && transcript["semantic_digest"] == recomputed
            blockers << { "kind" => "demo_transcript_digest_mismatch", "reason" => "transcript kind or semantic_digest is invalid" }
          end
          transcript_result = {
            "status" => blockers.length == before_transcript_blockers ? "passed" : "failed",
            "path" => "rails_formal/evidence/g4_offline_demo_transcript.json",
            "kind" => transcript["kind"],
            "scope_labels_present" => labels.is_a?(Hash),
            "api_key_free_environment_observed" => env.is_a?(Hash) && env["api_key_free_environment_observed"] == true,
            "semantic_digest" => transcript["semantic_digest"]
          }
        end
      else
        blockers << { "kind" => "demo_transcript_missing", "reason" => "missing rails_formal/evidence/g4_offline_demo_transcript.json" }
      end

      work8_eval_path = File.join(base, "rails_formal", "evidence", "work8_understanding_50q_report.json")
      if File.file?(work8_eval_path)
        work8_eval = JSON.parse(File.read(work8_eval_path, encoding: "utf-8"))
        comparison = work8_eval["impl_line_reference_comparison_deterministic_model"]
        unless comparison.is_a?(Hash) && comparison["measured"] == false &&
               comparison["measured_line_reduction"] == false &&
               comparison["reduction_percent_status"] == "modeled_estimate_only_not_measured"
          blockers << { "kind" => "line_reduction_overclaim", "reason" => "50q report must keep line reduction modeled/not measured" }
        end
        g4 = work8_eval["g4_measurement_status"]
        unless g4.is_a?(Hash) && g4["external_evaluation"] == "not_run" &&
               g4["human_evaluation"] == "not_run" && g4["measured_line_reduction"] == "not_measured"
          blockers << { "kind" => "g4_status_overclaim", "reason" => "50q report must keep external/human evaluation not_run and measured_line_reduction not_measured" }
        end
        labels = work8_eval["scope_labels"]
        unless labels.is_a?(Hash) && labels["internal_neutral_fixture_only"] == true && labels["real_ai_inference"] == false
          blockers << { "kind" => "work8_eval_scope_labels_missing", "reason" => "50q report must carry explicit scope labels" }
        end
      else
        blockers << { "kind" => "work8_eval_missing", "reason" => "missing work8_understanding_50q_report.json" }
      end

      real_ai_path = File.join(base, "rails_formal", "evidence", "work8_real_ai_understanding_eval.json")
      if File.file?(real_ai_path)
        real_ai = JSON.parse(File.read(real_ai_path, encoding: "utf-8"))
        status = real_ai["evaluation_status"]
        unless real_ai["neutral_data_only"] == true &&
               real_ai.dig("human_evaluation", "status") == "not_run" &&
               real_ai.dig("human_evaluation", "participant_count") == 0
          blockers << { "kind" => "real_ai_report_scope_mismatch", "reason" => "real-AI report must remain neutral-data-only with human_evaluation not_run" }
        end
        if status == "valid"
          unless real_ai["run_valid"] == true && real_ai["accuracy_claim_allowed"] == true
            blockers << { "kind" => "real_ai_valid_status_inconsistent", "reason" => "valid real-AI status requires explicit run_valid/accuracy_claim_allowed" }
          end
        else
          unless real_ai["run_valid"] == false && real_ai["accuracy_claim_allowed"] == false
            blockers << { "kind" => "real_ai_blocked_as_success", "reason" => "blocked/invalid real-AI report must not be presented as valid success" }
          end
        end
      else
        blockers << { "kind" => "real_ai_report_missing", "reason" => "missing work8_real_ai_understanding_eval.json" }
      end

      {
        "status" => blockers.empty? ? "passed" : "failed",
        "readmes" => readme_results,
        "demo_transcript" => transcript_result,
        "disclosure_rule" => "saved-candidate replay on an internal neutral fixture is distinct from live real-AI inference; human evaluation and measured line reduction remain not_run/not_measured",
        "blockers" => blockers
      }
    rescue JSON::ParserError => error
      {
        "status" => "failed",
        "blockers" => [{ "kind" => "disclosure_json_invalid", "reason" => error.message }]
      }
    end

    def release_draft_report(root: REPOSITORY_ROOT)
      base = File.expand_path(root.to_s)
      relative = "docs/reports/RELEASE_DRAFT.md"
      path = File.join(base, *relative.split("/"))
      unless File.file?(path)
        return {
          "status" => "failed",
          "path" => relative,
          "blockers" => [{ "kind" => "release_draft_missing", "reason" => "missing #{relative}" }]
        }
      end
      text = File.read(path, encoding: "utf-8").gsub("\r\n", "\n")
      haystack = text.downcase
      missing = RELEASE_DRAFT_MARKERS.reject { |marker| haystack.include?(marker.downcase) }
      blockers = missing.map do |marker|
        { "kind" => "release_draft_marker_missing", "reason" => "release draft is missing disclosure marker #{marker.inspect}" }
      end
      {
        "status" => blockers.empty? ? "passed" : "failed",
        "path" => relative,
        "sha256" => Digest::SHA256.file(path).hexdigest,
        "missing_markers" => missing,
        "blockers" => blockers
      }
    end

    def safe_section
      yield
    rescue StandardError => error
      {
        "status" => "failed",
        "blockers" => [{ "kind" => "check_error", "reason" => "#{error.class}: #{error.message}" }]
      }
    end

    def evaluate(root: REPOSITORY_ROOT, work_dir: nil)
      base = File.expand_path(root.to_s)
      temp = work_dir.nil?
      scratch = work_dir ? File.expand_path(work_dir.to_s) : Dir.mktmpdir("g4-release-readiness")
      FileUtils.mkdir_p(scratch)
      package_dir = File.join(scratch, "g4_distribution_v1")

      sections = {}
      sections["distribution"] = safe_section { distribution_report(root: base, package_dir: package_dir) }
      sections["project_license"] = safe_section { project_license_report(root: base) }
      sections["dependency_inventory"] = safe_section { dependency_inventory_report(root: base) }
      sections["dependency_licenses"] = safe_section { dependency_license_report(root: base) }
      sections["secret_scan"] = safe_section { secret_scan_report(root: base, package_dir: package_dir) }
      if sections.dig("distribution", "status") != "passed"
        secret_section = sections.fetch("secret_scan")
        secret_section["status"] = "failed"
        secret_section["blockers"] = Array(secret_section["blockers"]) + [{
          "kind" => "distribution_package_not_verified",
          "reason" => "distribution package was not built and verified, so package secret scan cannot pass"
        }]
      end
      sections["ci_inspection"] = safe_section { inspect_ci_workflow(root: base) }
      sections["disclosure"] = safe_section { disclosure_report(root: base) }
      sections["release_draft"] = safe_section { release_draft_report(root: base) }

      blockers = sections.flat_map do |name, section|
        Array(section["blockers"]).map { |blocker| blocker.merge("section" => name) }
      end
      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => REPORT_KIND,
        "generated_at" => Time.now.utc.iso8601,
        "status" => blockers.empty? ? "passed" : "blocked",
        "local_checks_executed" => true,
        "sections" => sections,
        "blockers" => blockers,
        "non_claims" => {
          "external_publication_or_upload_performed" => false,
          "push_or_merge_performed" => false,
          "ci_executed" => false,
          "ci_inspection_mode" => "static_text_only",
          "live_real_ai_evaluation" => "blocked_or_not_run",
          "human_evaluation" => "not_run",
          "external_unseen_rails_apps_evaluated" => 0,
          "real_ai_inference_in_demo" => false,
          "measured_line_reduction" => false,
          "measured" => false
        },
        "scope_note" => "Local release-prep checks only: distribution build/verify, project/dependency license checks, secret scan, static CI inspection, saved-candidate-vs-real-AI disclosure, and release draft presence. No CI, live AI, external app/human evaluation, publication, upload, push, or merge was executed.",
        "reproduce_commands" => [
          "ruby tools/run_spec_only_demo.rb",
          "ruby tools/gap_50_release_gate.rb release-readiness --output rails_formal/evidence/g4_release_readiness.json"
        ]
      }
    ensure
      FileUtils.rm_rf(scratch) if temp && scratch && File.exist?(scratch)
    end
  end
end
