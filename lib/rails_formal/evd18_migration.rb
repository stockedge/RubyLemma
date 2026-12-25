# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "open3"
require "rbconfig"
require "time"
require "tmpdir"
require_relative "evd18_runner"
require_relative "evd18_consistency"

module RailsFormal
  # Issue #226 (MIG18.C1 - MIG18.C4):
  # Complete inventory of the 18 legacy evidence records at audit SHA 1e1b32a,
  # clean-checkout regeneration via the #181 independent runner (zero manual
  # edits to status fields), cross-checkout deterministic verdict comparison,
  # negative tests (re-injecting legacy evidence / deleting 1 record), and
  # honest separation of unit-test pass vs unmet external requirements.
  module Evd18Migration
    SCHEMA_VERSION = 1
    ISSUE_ID = 226
    WORK_IDS = %w[MIG18.C1 MIG18.C2 MIG18.C3 MIG18.C4].freeze
    AUDIT_SHA = "1e1b32a370669a85ad97ffd2d87f7c9c3c36e4af"
    R = Evd18Runner
    C = Evd18Consistency

    # Fixed population of 18 evidence records mandated by #226
    POPULATION = [
      {
        "id" => "gap_5", "issue_id" => 5, "work_ids" => %w[GAP.5.1 GAP.5.2 GAP.5.3 E18.5.1],
        "legacy_path" => "rails_formal/evidence/gap_5_evidence.json",
        "source_files" => %w[lib/rails_formal/gap_5_ci_recovery.rb tools/gap_5_ci.rb test/gap_5_ci_test.rb],
        "commands" => [{ "id" => "gap_5_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/gap_5_ci_test.rb"] }],
        "unmet_external_requirements" => [
          { "id" => "hosted_ci_recovery", "owner_issue" => 5, "missing_dependency" => "GitHub Actions hosted billing/runner quota", "unblock_condition" => "Restore hosted GitHub Actions runner and observe green required jobs on same SHA" }
        ]
      },
      {
        "id" => "gap_10", "issue_id" => 10, "work_ids" => %w[GAP.10.1 GAP.10.2],
        "legacy_path" => "rails_formal/evidence/gap_10_evidence.json",
        "source_files" => %w[lib/rails_formal/gap_10_bidir_bounds.rb tools/gap_10_bidir_bounds.rb test/gap_10_bidir_bounds_test.rb],
        "commands" => [{ "id" => "gap_10_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/gap_10_bidir_bounds_test.rb"] }],
        "unmet_external_requirements" => [
          { "id" => "lean_roundtrip_proof_execution", "owner_issue" => 10, "missing_dependency" => "Full bidirectional Lean kernel theorem for all compiler paths", "unblock_condition" => "Prove and kernel-check full round-trip observational equivalence without promoting unexecuted proofs" }
        ]
      },
      {
        "id" => "gap_29", "issue_id" => 29, "work_ids" => %w[GAP.29.1 GAP.29.2],
        "legacy_path" => "rails_formal/evidence/gap_29_evidence.json",
        "source_files" => %w[lib/rails_formal/gap_29_spec_governance.rb tools/gap_29_spec_governance.rb test/gap_29_spec_governance_test.rb],
        "commands" => [{ "id" => "gap_29_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/gap_29_spec_governance_test.rb"] }],
        "unmet_external_requirements" => []
      },
      {
        "id" => "gap_37", "issue_id" => 37, "work_ids" => %w[GAP.37.1 GAP.37.2],
        "legacy_path" => "rails_formal/evidence/gap_37_evidence.json",
        "source_files" => %w[lib/rails_formal/gap_37_model_check_soundness.rb tools/gap_37_model_check_soundness.rb test/gap_37_model_check_soundness_test.rb],
        "commands" => [{ "id" => "gap_37_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/gap_37_model_check_soundness_test.rb"] }],
        "unmet_external_requirements" => []
      },
      {
        "id" => "gap_43", "issue_id" => 43, "work_ids" => %w[GAP.43],
        "legacy_path" => "rails_formal/evidence/gap_43_evidence.json",
        "source_files" => %w[lib/rails_formal/gap_43_five_arm_study.rb tools/gap_43_five_arm_study.rb test/gap_43_five_arm_study_test.rb],
        "commands" => [{ "id" => "gap_43_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/gap_43_five_arm_study_test.rb"] }],
        "unmet_external_requirements" => [
          { "id" => "human_5arm_study", "owner_issue" => 43, "missing_dependency" => "Human study participants (n > 0)", "unblock_condition" => "Execute preregistered 5-arm study with real human participants; 0 participants cannot claim comprehension improvement" }
        ]
      },
      {
        "id" => "gap_45", "issue_id" => 45, "work_ids" => %w[GAP.45.1 GAP.45.2],
        "legacy_path" => "rails_formal/evidence/gap_45_evidence.json",
        "source_files" => %w[lib/rails_formal/gap_45_diff_perf.rb tools/gap_45_diff_perf.rb test/gap_45_diff_perf_test.rb],
        "commands" => [{ "id" => "gap_45_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/gap_45_diff_perf_test.rb"], "timeout_seconds" => 240 }],
        "unmet_external_requirements" => [
          { "id" => "hosted_runner_perf_benchmark", "owner_issue" => 45, "missing_dependency" => "Hosted CI runner benchmark execution", "unblock_condition" => "Measure 20-iteration warm PR p95 on hosted runner without conflating unit tests with hosted perf" }
        ]
      },
      {
        "id" => "gap_47", "issue_id" => 47, "work_ids" => %w[GAP.47.1 GAP.47.2 GAP.47.3],
        "legacy_path" => "rails_formal/evidence/gap_47_evidence.json",
        "source_files" => %w[lib/rails_formal/gap_47_oss_benchmark.rb tools/gap_47_oss_benchmark.rb test/gap_47_oss_benchmark_test.rb],
        "commands" => [{ "id" => "gap_47_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/gap_47_oss_benchmark_test.rb"] }],
        "unmet_external_requirements" => [
          { "id" => "real_oss_5apps_100defects", "owner_issue" => 47, "missing_dependency" => "5 external OSS Rails apps & 100 historical real defects", "unblock_condition" => "Pin and evaluate 5 external OSS Rails repositories with >= 100 real defects" }
        ]
      },
      {
        "id" => "gap_50", "issue_id" => 50, "work_ids" => %w[GAP.50.1 GAP.50.2 GAP.50.3 GAP.50.4 E18.50.1 E18.50.2],
        "legacy_path" => "rails_formal/evidence/gap_50_evidence.json",
        "source_files" => %w[lib/rails_formal/gap_50_release_gate.rb tools/gap_50_release_gate.rb rails_formal/release_criteria_gap50.json test/gap_50_release_gate_test.rb],
        "commands" => [{ "id" => "gap_50_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/gap_50_release_gate_test.rb"] }],
        "unmet_external_requirements" => [
          { "id" => "release_kpis_all_met", "owner_issue" => 50, "missing_dependency" => "Upstream #5, #43, #47, #198, #199, #200 real measurements", "unblock_condition" => "All mandatory release KPIs measured on real data and met" }
        ]
      },
      {
        "id" => "gap_89", "issue_id" => 89, "work_ids" => %w[GAP.89.1 GAP.89.2 GAP.89.3],
        "legacy_path" => "rails_formal/evidence/gap_89_evidence.json",
        "source_files" => %w[lib/ml50/sdk/registry.rb lib/ml50/sdk/toolchain.rb adapters/ml50/rust/adapter.rb adapters/ml50/kotlin/adapter.rb test/ml50_sdk_test.rb],
        "commands" => [{ "id" => "gap_89_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/ml50_sdk_test.rb", "--seed", "89"], "timeout_seconds" => 180 }],
        "unmet_external_requirements" => [
          { "id" => "kotlin_kotlinc_execution", "owner_issue" => 89, "missing_dependency" => "kotlinc compiler not installed on host", "unblock_condition" => "Install kotlinc and verify real Kotlin FIR/IR execution via public CLI (separate from Rails-only release)" }
        ]
      },
      {
        "id" => "gap_125", "issue_id" => 125, "work_ids" => %w[GAP.125],
        "legacy_path" => "rails_formal/evidence/gap_125_evidence.json",
        "source_files" => %w[lib/rails_formal/gap_125_ruby_coverage.rb tools/gap_125_ruby_coverage.rb test/gap_125_ruby_coverage_test.rb],
        "commands" => [{ "id" => "gap_125_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/gap_125_ruby_coverage_test.rb"] }],
        "unmet_external_requirements" => []
      },
      {
        "id" => "gap_178", "issue_id" => 178, "work_ids" => %w[GAP.178.1 GAP.178.2 E18.178.1 E18.178.2],
        "legacy_path" => "rails_formal/evidence/gap_178_evidence.json",
        "source_files" => %w[Rails/SoundnessGap178.lean lib/rails_formal/generated/gap_178_claim_checker.rb lib/rails_formal/gap_178_verifier.rb tools/gap_178.rb test/gap_178_test.rb lib/rails_formal/evd18_lean_ruby_bridge.rb],
        "commands" => [
          { "id" => "gap_178_lean_build", "kind": "cli", "required" => true, "argv" => ["lake", "build", "--wfail", "Rails.SoundnessGap178"], "timeout_seconds" => 240 },
          { "id" => "gap_178_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/gap_178_test.rb"] },
          { "id" => "gap_178_cli", "kind" => "cli", "required" => true, "argv" => ["ruby", "tools/gap_178.rb", "verify"] },
          { "id" => "gap_178_bridge_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/evd18_ci_and_bridge_test.rb"] }
        ],
        "unmet_external_requirements" => []
      },
      {
        "id" => "gap_191", "issue_id" => 191, "work_ids" => %w[GAP.191],
        "legacy_path" => "rails_formal/evidence/gap_191_evidence.json",
        "source_files" => %w[lib/rails_formal/gap_191_native_identity.rb tools/gap_191_native_identity.rb test/gap_191_native_identity_test.rb],
        "commands" => [{ "id" => "gap_191_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/gap_191_native_identity_test.rb"] }],
        "unmet_external_requirements" => []
      },
      {
        "id" => "gap_198", "issue_id" => 198, "work_ids" => %w[GAP.198.1 GAP.198.2 GAP.198.3],
        "legacy_path" => "rails_formal/evidence/gap_198_evidence.json",
        "source_files" => %w[lib/rails_formal/gap_198_rule_completeness.rb tools/gap_198_rule_completeness.rb test/gap_198_rule_completeness_test.rb],
        "commands" => [{ "id" => "gap_198_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/gap_198_rule_completeness_test.rb"] }],
        "unmet_external_requirements" => []
      },
      {
        "id" => "gap_199", "issue_id" => 199, "work_ids" => %w[GAP.199.1 GAP.199.2],
        "legacy_path" => "rails_formal/evidence/gap_199_evidence.json",
        "source_files" => %w[lib/rails_formal/gap_199_defect_taxonomy.rb tools/gap_199_defect_taxonomy.rb test/gap_199_defect_taxonomy_test.rb],
        "commands" => [{ "id" => "gap_199_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/gap_199_defect_taxonomy_test.rb"] }],
        "unmet_external_requirements" => []
      },
      {
        "id" => "gap_200", "issue_id" => 200, "work_ids" => %w[GAP.200.1 GAP.200.2],
        "legacy_path" => "rails_formal/evidence/gap_200_evidence.json",
        "source_files" => %w[lib/rails_formal/gap_200_sideeffect_equiv.rb tools/gap_200_sideeffect_equiv.rb test/gap_200_sideeffect_equiv_test.rb],
        "commands" => [{ "id" => "gap_200_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/gap_200_sideeffect_equiv_test.rb"] }],
        "unmet_external_requirements" => []
      },
      {
        "id" => "axon_05", "issue_id" => 209, "work_ids" => %w[AXON-05 GAP.209.1 GAP.209.2],
        "legacy_path" => "rails_formal/evidence/axon_05_g1.json",
        "source_files" => %w[lib/rails_formal/axon05_verification_comparison.rb lib/rails_formal/axon05_economics.rb tools/axon05.rb test/axon05_test.rb],
        "commands" => [{ "id" => "axon_05_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/axon05_test.rb"] }],
        "unmet_external_requirements" => [
          { "id" => "real_cost_roi_data", "owner_issue" => 209, "missing_dependency" => "Real measured period costs & #43/#47 real outcomes", "unblock_condition" => "Compute ROI from real measured costs rather than neutral sample fixtures" }
        ]
      },
      {
        "id" => "gap_211", "issue_id" => 211, "work_ids" => %w[PBT7.C1 PBT7.C2 PBT7.C3 PBT7.C4],
        "legacy_path" => "rails_formal/evidence/gap_211_evidence.json",
        "source_files" => %w[lib/rails_formal/gap_211_pbt_reliability.rb tools/gap_211_pbt.rb test/gap_211_pbt_test.rb],
        "commands" => [{ "id" => "gap_211_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/gap_211_pbt_test.rb"] }],
        "unmet_external_requirements" => []
      },
      {
        "id" => "gap_212", "issue_id" => 212, "work_ids" => %w[OPS4.C1 OPS4.C2 OPS4.C3 OPS4.C4],
        "legacy_path" => "rails_formal/evidence/gap_212_evidence.json",
        "source_files" => %w[lib/rails_formal/gap_212_distribution.rb tools/gap_212_distribution.rb test/gap_212_distribution_test.rb docs/rails_formal/INSTALL_JA.md docs/rails_formal/INSTALL_EN.md],
        "commands" => [{ "id" => "gap_212_test", "kind" => "minitest", "required" => true, "argv" => ["ruby", "-w", "test/gap_212_distribution_test.rb"], "timeout_seconds" => 180 }],
        "unmet_external_requirements" => []
      }
    ].freeze

    module_function

    # MIG18.C1: Inventory all 18 legacy records at AUDIT_SHA without modifying them.
    def inventory_legacy(repo_root:, audit_sha: AUDIT_SHA, expected_population: POPULATION)
      entries = expected_population.map do |spec|
        rel = spec["legacy_path"]
        blob_sha, _err, st = Open3.capture3("git", "rev-parse", "#{audit_sha}:#{rel}", chdir: repo_root)
        raise "Missing legacy blob #{audit_sha}:#{rel}" unless st.success?

        raw_json, _err2, st2 = Open3.capture3("git", "show", "#{audit_sha}:#{rel}", chdir: repo_root)
        raise "Cannot read legacy blob #{audit_sha}:#{rel}" unless st2.success?

        parsed = JSON.parse(raw_json)
        # Check consistency against the audit_sha files via git show
        consistency = C.inspect_evidence(parsed, expected_target_sha: audit_sha)
        # Also verify file hashes against audit_sha blobs
        extra_mismatch = check_legacy_hashes_against_git(parsed, repo_root: repo_root, sha: audit_sha)
        all_invalid = (consistency["invalid_reasons"] + extra_mismatch).uniq

        {
          "id" => spec["id"],
          "issue_id" => spec["issue_id"],
          "legacy_path" => rel,
          "legacy_blob_sha" => blob_sha.strip,
          "audit_sha" => audit_sha,
          "recorded_issue_id" => parsed["issue_id"],
          "issue_id_matched" => (parsed["issue_id"] == spec["issue_id"]),
          "work_ids" => spec["work_ids"],
          "legacy_status" => parsed["status"].to_s,
          "consistency_status" => all_invalid.any? ? "invalid" : consistency["status"],
          "inconsistency_reasons" => all_invalid,
          "unverified_reasons" => consistency["unverified_reasons"]
        }
      end

      # Bidirectional reconciliation: no missing, no duplicates, no wrong issue_id
      expected_ids = expected_population.map { |s| s["id"] }
      actual_ids = entries.map { |e| e["id"] }
      reconciliation_errors = []
      reconciliation_errors << "missing_ids:#{(expected_ids - actual_ids).join(',')}" unless (expected_ids - actual_ids).empty?
      reconciliation_errors << "extra_ids:#{(actual_ids - expected_ids).join(',')}" unless (actual_ids - expected_ids).empty?
      reconciliation_errors << "duplicate_ids" unless actual_ids.length == actual_ids.uniq.length
      entries.each do |e|
        reconciliation_errors << "issue_id_mismatch:#{e['id']}" unless e["issue_id_matched"]
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_evd18_legacy_inventory",
        "issue_id" => ISSUE_ID,
        "work_id" => "MIG18.C1",
        "audit_sha" => audit_sha,
        "expected_count" => expected_population.length,
        "inventoried_count" => entries.length,
        "reconciled" => reconciliation_errors.empty?,
        "reconciliation_errors" => reconciliation_errors,
        "entries" => entries
      }
    end

    def check_legacy_hashes_against_git(parsed, repo_root:, sha:)
      mismatches = []
      ih = parsed["input_artifact_hashes"]
      return mismatches unless ih.is_a?(Hash)

      hash_map = ih["files"].is_a?(Hash) ? ih["files"] : ih
      hash_map.each do |rel, expected_hex|
        next if %w[status note hash_note].include?(rel.to_s)
        next unless expected_hex.is_a?(String) && expected_hex.match?(C::HASH_PATTERN)

        content, _err, st = Open3.capture3("git", "show", "#{sha}:#{rel}", chdir: repo_root)
        next unless st.success?

        actual = Digest::SHA256.hexdigest(content)
        if actual != expected_hex
          mismatches << "audit_sha_blob_hash_mismatch:#{rel}:expected=#{expected_hex[0, 10]}:actual=#{actual[0, 10]}"
        end
      end
      mismatches
    end

    # MIG18.C2: Regenerate all 18 records from a clean checkout at target_sha via #181 runner.
    def regenerate_in_clean_checkout(repo_root:, target_sha:, output_dir:, log_dir:,
                                     environment_label: "clean_checkout_1", subset_ids: nil,
                                     signing_key: R::DEFAULT_SIGNING_KEY)
      FileUtils.mkdir_p(output_dir)
      FileUtils.mkdir_p(log_dir)
      selected = subset_ids ? POPULATION.select { |s| subset_ids.include?(s["id"]) } : POPULATION

      Dir.mktmpdir("evd18-clean-") do |work_parent|
        clean_dir = File.join(work_parent, "checkout")
        _out, err, st = Open3.capture3("git", "worktree", "add", "--detach", clean_dir, target_sha, chdir: repo_root)
        raise "Failed to create clean checkout at #{target_sha}: #{err}" unless st.success?

        begin
          results = selected.map do |spec|
            cmds = spec["commands"].map do |c|
              argv = c["argv"].dup
              argv[0] = RbConfig.ruby if argv[0] == "ruby"
              c.merge("argv" => argv)
            end
            plan = R.build_plan(
              issue_id: spec["issue_id"],
              work_ids: spec["work_ids"],
              target_sha: target_sha,
              source_files: spec["source_files"],
              commands: cmds,
              unmet_external_requirements: spec["unmet_external_requirements"],
              review_status: "not_run"
            )
            artifact = R.execute_plan(
              plan, cwd: clean_dir, log_dir: log_dir,
                    signing_key: signing_key, environment_label: environment_label
            )
            out_path = File.join(output_dir, "#{spec['id']}.json")
            File.write(out_path, "#{JSON.pretty_generate(artifact)}\n", encoding: "utf-8")

            consistency = C.inspect_evidence(
              artifact, repo_root: clean_dir, log_dir: log_dir,
                        signing_key: signing_key, expected_target_sha: target_sha,
                        require_independent_review: false
            )
            {
              "id" => spec["id"],
              "issue_id" => spec["issue_id"],
              "artifact_path" => out_path,
              "artifact_sha256" => R.sha256_file(out_path),
              "run_id" => artifact["run_id"],
              "runner_status" => artifact["status"],
              "unit_tests_passed" => artifact["unit_tests_passed"],
              "test_counts" => artifact["test_counts"],
              "unmet_external_requirements" => artifact["unmet_external_requirements"],
              "consistency_status" => consistency["status"],
              "invalid_reasons" => consistency["invalid_reasons"],
              "unverified_reasons" => consistency["unverified_reasons"]
            }
          end

          {
            "schema_version" => SCHEMA_VERSION,
            "kind" => "rails_formal_evd18_clean_regeneration",
            "issue_id" => ISSUE_ID,
            "work_id" => "MIG18.C2",
            "target_sha" => target_sha,
            "environment_label" => environment_label,
            "count" => results.length,
            "results" => results
          }
        ensure
          Open3.capture3("git", "worktree", "remove", "--force", clean_dir, chdir: repo_root)
        end
      end
    end

    # MIG18.C3: Compare deterministic verdicts across two independent clean checkouts,
    # separating non-deterministic metadata (timestamps, run_id, durations).
    def compare_clean_runs(run_a, run_b)
      map_a = run_a.fetch("results").each_with_object({}) { |r, h| h[r["id"]] = r }
      map_b = run_b.fetch("results").each_with_object({}) { |r, h| h[r["id"]] = r }

      all_ids = (map_a.keys | map_b.keys).sort
      mismatches = []
      rows = all_ids.map do |id|
        a = map_a[id]
        b = map_b[id]
        if a.nil? || b.nil?
          mismatches << "missing_in_one_run:#{id}"
          next { "id" => id, "deterministic_match" => false }
        end
        det_match = (a["runner_status"] == b["runner_status"]) &&
                    (a["unit_tests_passed"] == b["unit_tests_passed"]) &&
                    (a["consistency_status"] == b["consistency_status"]) &&
                    (a.dig("test_counts", "runs") == b.dig("test_counts", "runs")) &&
                    (a.dig("test_counts", "failures") == b.dig("test_counts", "failures")) &&
                    (a.dig("test_counts", "errors") == b.dig("test_counts", "errors"))
        mismatches << "verdict_mismatch:#{id}" unless det_match
        {
          "id" => id,
          "deterministic_match" => det_match,
          "verdict_a" => a["runner_status"],
          "verdict_b" => b["runner_status"],
          "non_deterministic_diffs" => {
            "run_id_a" => a["run_id"],
            "run_id_b" => b["run_id"]
          }
        }
      end

      {
        "schema_version" => SCHEMA_VERSION,
        "kind" => "rails_formal_evd18_cross_checkout_comparison",
        "issue_id" => ISSUE_ID,
        "work_id" => "MIG18.C3",
        "all_deterministic_matched" => mismatches.empty?,
        "mismatches" => mismatches,
        "rows" => rows
      }
    end

    # MIG18.C3 negative validation: reject missing record (1 deleted) or re-injected legacy evidence
    def validate_migration_bundle(entries, expected_population: POPULATION)
      errors = []
      expected_ids = expected_population.map { |s| s["id"] }
      actual_ids = Array(entries).map { |e| e["id"] }
      missing = expected_ids - actual_ids
      errors << "missing_records:#{missing.join(',')}" unless missing.empty?
      errors << "duplicate_records" unless actual_ids.length == actual_ids.uniq.length

      Array(entries).each do |entry|
        if entry["origin"] != "independent_runner" || entry["consistency_status"] == "invalid"
          errors << "legacy_or_invalid_evidence_reinjected:#{entry['id']}"
        end
      end

      {
        "valid" => errors.empty?,
        "status" => errors.empty? ? "valid" : "rejected",
        "errors" => errors
      }
    end
  end
end
