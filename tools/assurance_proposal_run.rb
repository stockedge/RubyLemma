# frozen_string_literal: true

require "open3"
require "rbconfig"
require_relative "assurance_proposal_review"

module RailsFormal
  # Local, deliberately non-authoritative execution companion to proposal review.
  module AssuranceProposalRun
    module_function

    R = AssuranceProposalReview::R
    PROPOSAL_KEYS = %w[55 56 57 64 87 88 89 90 92 94 97 98 100 101 108 109 163 164 165 166 167 172 173 178 179 181 211 212 226].freeze
    # Literal copy of the tracked rails_contract_proposals command catalog.
    COMMANDS = {
      "pbt" => "ruby test/gap_211_pbt_test.rb --seed 211",
      "rails" => "ruby test/gap_211_rails_replay_test.rb --seed 211",
      "short" => "ruby tools/gap_211_pbt.rb verify --seed 211 --trials 1 --budget 60 --replay-count 10",
      "dist" => "ruby test/gap_212_distribution_test.rb --seed 212",
      "history" => "bash test/integration/distribution_history.sh",
      "policy_expression" => "ruby test/policy_expression_test.rb --seed 55",
      "policy_expression_typing" => "ruby test/policy_expression_typing_test.rb --seed 55",
      "policy_expression_backends" => "ruby test/policy_expression_backends_test.rb --seed 55",
      "policy_expression_translation_validation" => "ruby test/policy_expression_translation_validation_test.rb --seed 55",
      "issue56_semantic_diff" => "ruby test/issue56_semantic_diff_test.rb --seed 56",
      "semantic_diff_incomparable" => "ruby test/semantic_diff_incomparable_test.rb --seed 56",
      "issue57_semantic_diff" => "ruby test/issue57_semantic_diff_test.rb --seed 57",
      "policy_expression_lean" => "ruby test/policy_expression_lean_test.rb --seed 64",
      "proof_integrity" => "ruby test/proof_integrity_test.rb --seed 64",
      "axon05" => "ruby test/axon05_test.rb --seed 64",
      "ml50_sdk" => "ruby test/ml50_sdk_test.rb --seed 87",
      "verification_manifest" => "ruby test/verification_manifest_test.rb --seed 87",
      "g_gate_sync" => "ruby test/g_gate_sync_test.rb --seed 87",
      "ml50_contract_proof" => "ruby test/ml50_contract_proof_test.rb --seed 88",
      "bidirectional_mutations" => "ruby test/bidirectional_mutations_test.rb --seed 88",
      "ml50_conformance" => "ruby test/ml50_conformance_test.rb --seed 88",
      "evd18_runner_and_consistency" => "ruby test/evd18_runner_and_consistency_test.rb --seed 89",
      "ml50_language_addition" => "ruby test/ml50_language_addition_test.rb --seed 89",
      "evd18_ci_and_bridge" => "ruby test/evd18_ci_and_bridge_test.rb --seed 89",
      "ml50_kotlin" => "ruby test/ml50_kotlin_test.rb --seed 89",
      "ml50_profile" => "ruby test/ml50_profile_test.rb --seed 90",
      "ml50_profile_evidence" => "ruby test/ml50_profile_evidence_test.rb --seed 90",
      "ml50_contract_ledger" => "ruby test/ml50_contract_ledger_test.rb --seed 90",
      "ml50_ruby_dogfood_consumer" => "ruby test/ml50_ruby_dogfood_consumer_test.rb --seed 94",
      "ml50_effects" => "ruby test/ml50_effects_test.rb --seed 97",
      "ml50_relational" => "ruby test/ml50_relational_test.rb --seed 98",
      "ml50_concurrency" => "ruby test/ml50_concurrency_test.rb --seed 100",
      "ml50_numeric" => "ruby test/ml50_numeric_test.rb --seed 101",
      "ml50_benchmark" => "ruby test/ml50_benchmark_test.rb --seed 108",
      "ml50_examples" => "ruby test/ml50_examples_test.rb --seed 109",
      "cap_frontend_zero_partial" => "ruby test/cap_frontend_zero_partial_test.rb --seed 163",
      "differential" => "ruby test/differential_test.rb --seed 163",
      "assurance" => "ruby test/assurance_test.rb --seed 163",
      "assurance_run_integrity" => "ruby test/assurance_run_integrity_test.rb --seed 164",
      "ml50ir_refinement" => "ruby test/ml50ir_refinement_test.rb --seed 165",
      "proof_composition" => "ruby test/proof_composition_test.rb --seed 165",
      "policy_composition" => "ruby test/policy_composition_test.rb --seed 165",
      "e2e_compiler_bridge" => "ruby test/e2e_compiler_bridge_test.rb --seed 166",
      "native_evidence_reexecution" => "ruby test/native_evidence_reexecution_test.rb --seed 166",
      "deep_monkey_patch" => "ruby test/deep_monkey_patch_test.rb --seed 167",
      "gen_eval_metaprog" => "ruby test/gen_eval_metaprog_test.rb --seed 167",
      "open_raft_paxos" => "ruby test/open_raft_paxos_test.rb --seed 172",
      "gap_178" => "ruby test/gap_178_test.rb --seed 172",
      "external_verification" => "ruby test/external_verification_test.rb --seed 178",
      "evd18_migration_ledger_release" => "ruby test/evd18_migration_ledger_release_test.rb --seed 226"
    }.freeze
    EXECUTABLE = COMMANDS
    PBT7_DOMAIN_SIZES = { "authorization" => 78, "leave_balance" => 120, "approval_retry" => 192 }.freeze
    PBT7_CHECKS = {
      "pbt7_c1_finite_domain_audit" => false,
      "pbt7_c2_coverage_and_metamorphic" => true,
      "pbt7_c3_regression_and_replay" => true
    }.freeze
    SUMMARY = /\A(\d+) runs?, (\d+) assertions?, (\d+) failures?, (\d+) errors?, (\d+) skips?\z/
    DIFFERENTIAL_SUMMARY = /\AALL DIFFERENTIAL, SECURITY & REGRESSION CHECKS PASSED \((\d+) assertions; generated Ruby tested equal to Lean on (\d+) fixed and (\d+) random vectors, seed=(\d+)\)\.\z/
    DIFFERENTIAL_RANDOM_CASES_PER_SECTION = 300
    DIFFERENTIAL_STAGES = [
      "[1/6] Checking that every Examples/*.lean is imported, required and listed in EXPECTED_PUBLIC_API...",
      "[2/6] Running the Lean oracle (native Lean, Core and RubySem must agree on each vector) and comparing the generated Ruby #{RUBY_VERSION}...",
      "[2/6] Checking the generated string-predicate module against Ruby String operations...",
      "[3/6] Verifying proof/theorem erasure and the public API surface via `lean_ruby report`...",
      "[4/6] Verifying hardened runtime, adversarial inputs and regression Examples...",
      "[5/6] Comparing the generated Ruby with Lean on seeded random vectors...",
      "[6/6] Checking that every exported method was exercised, then summarizing..."
    ].freeze
    SKIP_FOOTER = "You have skipped tests. Run with --verbose for details.".freeze

    def repository_root
      File.expand_path("../..", R::ROOT)
    end

    def git(*args)
      out, err, status = Open3.capture3(RailsFormal::CheckoutGit::ENVIRONMENT, "git", *args,
                                        chdir: repository_root)
      raise ArgumentError, "git #{args.first} failed: #{err.strip}" unless status.success?

      out.strip
    end

    def clean_head!
      head = git("rev-parse", "--verify", "HEAD^{commit}")
      status = git("status", "--porcelain=v1", "--untracked-files=all")
      raise ArgumentError, "checkout must be clean" unless status.empty?

      head
    end

    def parse_command!(key, command)
      raise ArgumentError, "unknown proposal command #{key}" unless COMMANDS.key?(key)
      raise ArgumentError, "tampered proposal command #{key}" unless command == COMMANDS.fetch(key)
      if key == "short"
        path = File.expand_path("tools/gap_211_pbt.rb", repository_root)
        raise ArgumentError, "proposal CLI path escapes checkout" unless path.start_with?(repository_root + File::SEPARATOR)
        raise ArgumentError, "proposal CLI is not a tracked regular file" unless
          File.file?(path) && !File.symlink?(path) && git("ls-files", "--error-unmatch", "--", "tools/gap_211_pbt.rb") == "tools/gap_211_pbt.rb"

        return [path, 211]
      end
      if key == "history"
        path = tracked_command_path!("test/integration/distribution_history.sh", "history script")
        tracked_command_path!("tools/validate_distribution_history_receipt.rb", "history receipt validator")
        return [path, nil]
      end
      raise ArgumentError, "nonstandard proposal command #{key}" unless EXECUTABLE.key?(key)

      match = command.match(/\Aruby (test\/[a-z0-9_]+_test\.rb) --seed ([1-9][0-9]*)\z/)
      raise ArgumentError, "unsafe proposal command #{key}" unless match

      path = File.expand_path(match[1], repository_root)
      raise ArgumentError, "proposal test path escapes checkout" unless path.start_with?(repository_root + File::SEPARATOR)
      raise ArgumentError, "proposal test is not a tracked regular file: #{match[1]}" unless
        File.file?(path) && !File.symlink?(path) && git("ls-files", "--error-unmatch", "--", match[1]) == match[1]

      [path, Integer(match[2], 10)]
    end

    def tracked_command_path!(relative, description)
      path = File.expand_path(relative, repository_root)
      raise ArgumentError, "#{description} path escapes checkout" unless path.start_with?(repository_root + File::SEPARATOR)
      raise ArgumentError, "#{description} is not a tracked regular file: #{relative}" unless
        File.file?(path) && !File.symlink?(path) && git("ls-files", "--error-unmatch", "--", relative) == relative

      path
    end

    def linux_host?
      RbConfig::CONFIG.fetch("host_os", "").match?(/linux/i)
    end

    def parse_history_summary(stdout, stderr:, exit_code:)
      return [nil, "history_nonzero_exit"] unless exit_code == 0
      return [nil, "history_stderr"] unless stderr.empty?

      lines = stdout.lines.map(&:chomp)
      return [nil, "history_output_mismatch"] unless lines.length == 3
      path_line, summary_line, validator_line = lines
      match = path_line.match(/\APrivate logs and packages: (\/tmp\/rails-history\.[A-Za-z0-9]{8})\z/)
      return [nil, "history_workdir_mismatch"] unless match
      return [nil, "history_summary_mismatch"] unless summary_line == "Three consistent diagnoses. Checkout-dependent package rejected."
      return [nil, "history_summary_mismatch"] unless validator_line == "distribution history receipt valid"

      [match[1], nil]
    end

    def validate_history_receipt!(workdir)
      raise ArgumentError, "history work directory must be an exact private /tmp path" unless
        workdir.match?(%r{\A/tmp/rails-history\.[A-Za-z0-9]{8}\z})
      raise ArgumentError, "history work directory is missing or a symlink" unless
        File.directory?(workdir) && !File.symlink?(workdir) && File.realpath(workdir) == workdir

      receipt = File.join(workdir, "receipt.json")
      raise ArgumentError, "history receipt is missing or a symlink" unless File.file?(receipt) && !File.symlink?(receipt)
      validator = tracked_command_path!("tools/validate_distribution_history_receipt.rb", "history receipt validator")
      output, error, status = Open3.capture3(RailsFormal::CheckoutGit::ENVIRONMENT,
                                             RbConfig.ruby, validator, receipt, chdir: repository_root)
      raise ArgumentError, "history receipt validator failed" unless status.success? && error.empty? &&
                                                                    output == "distribution history receipt valid\n"
      receipt_data = JSON.parse(File.binread(receipt))
      raise ArgumentError, "history receipt is not bound to this checkout" unless
        receipt_data.dig("revisions", "new") == git("rev-parse", "HEAD")

      { "receipt_sha256" => Digest::SHA256.file(receipt).hexdigest,
        "validator_sha256" => Digest::SHA256.file(validator).hexdigest }
    end

    def capture_history_command(command, path)
      argv = ["bash", "test/integration/distribution_history.sh"]
      unless linux_host?
        return { "key" => "history", "command" => command, "argv" => argv, "env_overrides" => {},
                 "exit_code" => nil, "counts" => nil, "stdout_sha256" => nil, "stderr_sha256" => nil,
                 "source_test_sha256" => Digest::SHA256.file(path).hexdigest,
                 "status" => "blocked", "failure_reason" => "linux_only_command" }
      end

      stdout, stderr, status = Open3.capture3(RailsFormal::CheckoutGit::ENVIRONMENT, *argv,
                                               chdir: repository_root)
      workdir, issue = parse_history_summary(stdout, stderr: stderr, exit_code: status.exitstatus)
      receipt_hashes = nil
      if issue.nil?
        begin
          receipt_hashes = validate_history_receipt!(workdir)
        rescue ArgumentError, SystemCallError => error
          issue = "history_receipt_validation_failed: #{error.message}"
        end
      end
      counts = if issue.nil?
                 { "install_upgrade_rollback_diagnoses" => 3, "expected_rejection" => true,
                   "offline_connections" => 0, "receipt_valid" => true }
               end
      { "key" => "history", "command" => command, "argv" => argv, "env_overrides" => {},
        "exit_code" => status.exitstatus, "counts" => counts,
        "stdout_sha256" => Digest::SHA256.hexdigest(stdout), "stderr_sha256" => Digest::SHA256.hexdigest(stderr),
        "source_test_sha256" => Digest::SHA256.file(path).hexdigest,
        "receipt_sha256" => receipt_hashes&.fetch("receipt_sha256"),
        "source_validator_sha256" => receipt_hashes&.fetch("validator_sha256"),
        "status" => issue.nil? ? "passed" : "failed", "failure_reason" => issue }
    rescue SystemCallError => error
      { "key" => "history", "command" => command, "argv" => argv, "env_overrides" => {},
        "exit_code" => nil, "counts" => nil, "stdout_sha256" => nil, "stderr_sha256" => nil,
        "source_test_sha256" => File.file?(path) ? Digest::SHA256.file(path).hexdigest : nil,
        "status" => "failed", "failure_reason" => "spawn_error: #{error.class}" }
    end

    def valid_rejected_audit?(audit, domain)
      return false unless audit.is_a?(Hash) && audit["criterion_id"] == "PBT7.C1" &&
                          audit["domain"] == domain && audit["seed"] == 211 && audit["trials"] == 1 &&
                          audit["status"] == "rejected"

      checks = {
        "positive_uniform_sufficient" => false,
        "boundary_excluding_detected" => true,
        "all_rejected_detected" => true,
        "biased_detected" => true
      }
      return false unless audit["checks"] == checks

      positive = audit["positive"]
      return false unless positive.is_a?(Hash) && positive["domain"] == domain &&
                          positive["criterion_id"] == "PBT7.C1" && positive["status"] == "insufficient" &&
                          positive["domain_size"] == PBT7_DOMAIN_SIZES.fetch(domain) &&
                          positive["attempted"] == 1 && positive["sample_count"] == 1 &&
                          positive["accepted"].is_a?(Integer) && positive["rejected"].is_a?(Integer) &&
                          positive["accepted"] + positive["rejected"] == 1 &&
                          positive["unknown_samples"] == 0 &&
                          %w[missing_domain_values distribution_bias].all? { |issue| positive.fetch("issues").include?(issue) }

      categories = positive["categories"]
      return false unless categories.is_a?(Hash) && categories.keys.sort == %w[boundary exception invalid_input nil_input state_transition]

      categories.each_value do |row|
        return false unless row.is_a?(Hash) && row.keys.sort == %w[accepted attempted domain_values rejected unreached_values] &&
                            row.values.all? { |value| value.is_a?(Integer) && value >= 0 } &&
                            row["accepted"] + row["rejected"] == row["attempted"] &&
                            row["attempted"] <= 1
      end

      controls = audit["negative_controls"]
      return false unless controls.is_a?(Hash) && controls.keys.sort == %w[all_rejected biased boundary_excluding]

      boundary = controls.fetch("boundary_excluding")
      all_rejected = controls.fetch("all_rejected")
      biased = controls.fetch("biased")
      all_rejected_categories = all_rejected.is_a?(Hash) ? all_rejected["categories"] : nil
      boundary.is_a?(Hash) && boundary["status"] == "insufficient" &&
        boundary.fetch("issues").include?("missing_domain_values") &&
        boundary.fetch("unreached_categories").include?("boundary") &&
        all_rejected.is_a?(Hash) && all_rejected["status"] == "insufficient" &&
        all_rejected["all_samples_rejected"] == true && all_rejected["accepted"] == 0 &&
        all_rejected["attempted"].is_a?(Integer) && all_rejected["attempted"].positive? &&
        all_rejected["rejected"] == all_rejected["attempted"] &&
        all_rejected.fetch("issues").include?("all_samples_rejected") &&
        all_rejected_categories.is_a?(Hash) && all_rejected_categories.keys.sort == categories.keys.sort &&
        all_rejected_categories.values.all? do |row|
          row.is_a?(Hash) && row["accepted"] == 0 && row["rejected"] == row["attempted"] &&
            row["attempted"].is_a?(Integer) && row["attempted"] >= 0
        end &&
        biased.is_a?(Hash) && biased["status"] == "insufficient" && biased["biased"] == true &&
        biased.fetch("issues").include?("distribution_bias")
    rescue KeyError, NoMethodError
      false
    end

    def parse_short_negative_control(stdout, stderr:, exit_code:)
      return [nil, "short_control_stderr"] unless stderr.empty?
      return [nil, "short_control_exit_mismatch"] unless exit_code == 1

      result = JSON.parse(stdout)
      domains = PBT7_DOMAIN_SIZES.keys.sort
      return [nil, "short_control_shape_mismatch"] unless
        result.is_a?(Hash) && result["schema_version"] == 1 &&
        result["kind"] == "rails_formal_gap_211_pbt_reliability" && result["issue_id"] == 211 &&
        result["parent_issue_id"] == 50 && result["seed"] == 211 &&
        result["status"] == "rejected" && result["checks"] == PBT7_CHECKS &&
        result["work_ids"] == %w[PBT7.C1 PBT7.C2 PBT7.C3 PBT7.C4] &&
        result["criteria_ids"] == %w[PBT7.C1 PBT7.C2 PBT7.C3 PBT7.C4] &&
        result["finite_scope_only"] == true

      audit = result.fetch("pbt7_c1")
      return [nil, "short_control_audit_mismatch"] unless
        audit.is_a?(Hash) && audit["criterion_id"] == "PBT7.C1" && audit["seed"] == 211 &&
        audit["status"] == "rejected" && audit["status_category"] == "rejected" &&
        audit["checks"] == domains.to_h { |domain| [domain, false] } &&
        audit["domains"].is_a?(Hash) && audit["domains"].keys.sort == domains &&
        domains.all? { |domain| valid_rejected_audit?(audit.dig("domains", domain), domain) }

      handoff = result.fetch("pbt7_c4")
      return [nil, "short_control_handoff_mismatch"] unless
        handoff.is_a?(Hash) && handoff["criterion_id"] == "PBT7.C4" && handoff["issue_id"] == 211 &&
        handoff["target_issues"] == [33, 36] && handoff["seed"] == 211 &&
        handoff.dig("budget", "trials") == 1 && handoff.dig("budget", "coverage_budget") == 60 &&
        handoff.dig("budget", "replay_count") == 10 && handoff["finite_scope_only"] == true &&
        handoff["generalization_forbidden_outside_finite_domain"] == true &&
        handoff["unverified"] == {
          "outside_finite_domain" => "not_verified",
          "real_database_beyond_neutral_fixture" => "not_verified",
          "arbitrary_rails_applications" => "not_verified"
        }

      [{ "expected_negative" => true, "status" => result.fetch("status"),
         "pbt7_checks" => result.fetch("checks"), "domain_checks" => audit.fetch("checks"),
         "domains" => domains, "trials" => 1, "coverage_budget" => 60, "replay_count" => 10 }, nil]
    rescue JSON::ParserError
      [nil, "short_control_malformed_json"]
    rescue KeyError, NoMethodError, TypeError
      [nil, "short_control_shape_mismatch"]
    end

    def parse_summary(output, key: "command")
      lines = output.lines.map(&:strip).reject(&:empty?)
      matches = lines.filter_map { |line| SUMMARY.match(line) }
      return [nil, "missing_summary"] if matches.empty?
      return [nil, "duplicate_summaries"] unless matches.one?

      m = matches.first
      counts = { "runs" => m[1].to_i, "assertions" => m[2].to_i, "failures" => m[3].to_i,
                 "errors" => m[4].to_i, "skips" => m[5].to_i }
      summary_index = lines.index { |line| SUMMARY.match?(line) }
      summary_is_last = summary_index == lines.length - 1
      skip_footer_is_last = lines.last == SKIP_FOOTER && summary_index == lines.length - 2 &&
                            counts.fetch("skips").positive?
      return [nil, "unexpected_stdout"] unless summary_is_last || skip_footer_is_last
      return [nil, "zero_runs"] if counts.fetch("runs").zero?
      return [counts, "zero_assertions"] if counts.fetch("assertions").zero?
      [counts, nil]
    end

    def parse_differential_summary(output, seed:)
      lines = output.lines.map(&:chomp).reject(&:empty?)
      summaries = lines.filter_map { |line| [line, DIFFERENTIAL_SUMMARY.match(line)] if DIFFERENTIAL_SUMMARY.match?(line) }
      return [nil, "missing_differential_summary"] if summaries.empty?
      return [nil, "duplicate_differential_summaries"] unless summaries.one?

      summary_line, match = summaries.first
      return [nil, "unexpected_stdout"] unless lines.last == summary_line

      seed_line = "random seed: #{seed} (rerun with SEED=#{seed})"
      return [nil, "differential_seed_mismatch"] unless lines.first == seed_line

      stage_lines = lines.select { |line| /\A\[\d+\/6\]/.match?(line) }
      return [nil, "differential_stage_mismatch"] unless stage_lines == DIFFERENTIAL_STAGES
      detail_line = "      #{DIFFERENTIAL_RANDOM_CASES_PER_SECTION} vectors per section, seed #{seed}"
      expected_lines = [seed_line, *DIFFERENTIAL_STAGES[0...-1], detail_line,
                        DIFFERENTIAL_STAGES.last, summary_line]
      return [nil, "unexpected_stdout"] unless lines == expected_lines

      counts = { "assertions" => match[1].to_i, "fixed_vectors" => match[2].to_i,
                 "random_vectors" => match[3].to_i, "seed" => match[4].to_i }
      return [nil, "differential_seed_mismatch"] unless counts.fetch("seed") == seed
      return [nil, "zero_assertions"] unless counts.fetch("assertions").positive?
      return [nil, "zero_fixed_vectors"] unless counts.fetch("fixed_vectors").positive?
      return [nil, "zero_random_vectors"] unless counts.fetch("random_vectors").positive?

      [counts, nil]
    end

    def capture_command(key, command)
      path, seed = parse_command!(key, command)
      return capture_history_command(command, path) if key == "history"

      argv = if key == "short"
               [RbConfig.ruby, path, "verify", "--seed", "211", "--trials", "1", "--budget", "60", "--replay-count", "10"]
             else
               [RbConfig.ruby, path, "--seed", seed.to_s]
             end
      test_env = if key == "differential"
                   { "SEED" => seed.to_s, "RANDOM_CASES" => DIFFERENTIAL_RANDOM_CASES_PER_SECTION.to_s }
                 else
                   {}
                 end
      child_env = RailsFormal::CheckoutGit::ENVIRONMENT.merge(test_env)
      stdout, stderr, status = Open3.capture3(child_env, *argv, chdir: repository_root)
      counts, issue = if key == "short"
                        parse_short_negative_control(stdout, stderr: stderr, exit_code: status.exitstatus)
                      elsif key == "differential"
                        parse_differential_summary(stdout, seed: seed)
                      else
                        parse_summary(stdout, key: key)
                      end
      passed = if key == "differential"
                 status.success? && counts && issue.nil?
               elsif key == "short"
                 counts && issue.nil?
               else
                 status.success? && counts && issue.nil? && counts.values_at("failures", "errors", "skips").all?(&:zero?)
               end
      failure_reason = if issue
                         issue
                       elsif key == "short"
                         nil
                       elsif !status.success?
                         "nonzero_exit"
                       elsif key == "differential"
                         nil
                       elsif counts.fetch("failures").positive?
                         "failures"
                       elsif counts.fetch("errors").positive?
                         "errors"
                       elsif counts.fetch("skips").positive?
                         "skips"
                       end
      { "key" => key, "command" => command, "argv" => argv, "env_overrides" => test_env, "exit_code" => status.exitstatus,
        "counts" => counts, "stdout_sha256" => Digest::SHA256.hexdigest(stdout),
        "stderr_sha256" => Digest::SHA256.hexdigest(stderr),
        "source_test_sha256" => Digest::SHA256.file(path).hexdigest,
        "status" => passed ? "passed" : "failed", "failure_reason" => failure_reason }
    rescue SystemCallError => error
      { "key" => key, "command" => command, "argv" => argv, "env_overrides" => test_env, "exit_code" => nil, "counts" => nil,
        "stdout_sha256" => nil, "stderr_sha256" => nil, "source_test_sha256" => nil,
        "status" => "failed", "failure_reason" => "spawn_error: #{error.class}" }
    end

    def run(snapshot, numbers)
      selected = numbers.map { |n| Integer(n, 10) }
      raise ArgumentError, "select distinct proposal issues" if selected.empty? || selected.uniq != selected
      raise ArgumentError, "issue outside Rails proposal scope" unless (selected.map(&:to_s) - PROPOSAL_KEYS).empty?

      before = clean_head!
      plans = AssuranceProposalReview.plans
      review = AssuranceProposalReview.bindings(snapshot)
      scope = AssuranceProposalReview.compare(review, plans, AssuranceProposalReview.baseline)
      raise ArgumentError, "proposal scope mismatch" unless scope.fetch(:drift).empty?
      raise ArgumentError, "proposal checkout head mismatch" unless scope.fetch(:checkout_head) == before
      proposals = plans.fetch("rails")
      raise ArgumentError, "empty proposal command catalog" if proposals.fetch("commands").empty?
      raise ArgumentError, "proposal identity or issue scope mismatch" unless
        proposals.fetch("kind") == "contract_proposals" && proposals.fetch("close_allowed") == false &&
        proposals.fetch("repository_id") == snapshot.fetch("repository_id") && proposals.fetch("issues").keys.sort == PROPOSAL_KEYS.sort &&
        proposals.fetch("commands") == COMMANDS

      selected_rows = selected.to_h { |n| [n.to_s, proposals.fetch("issues").fetch(n.to_s)] }
      command_keys = selected_rows.values.flat_map do |row|
        criteria = row.fetch("criteria")
        raise ArgumentError, "empty proposal criteria" if criteria.empty?
        criteria.flat_map do |_id, contract|
          checks = contract.fetch("checks")
          raise ArgumentError, "empty criterion checks" if checks.empty?
          checks
        end
      end.uniq.sort
      raise ArgumentError, "empty selected proposal checks" if command_keys.empty?
      command_keys.each { |key| raise ArgumentError, "unknown proposal check #{key}" unless COMMANDS.key?(key) }
      executed = command_keys.filter_map { |key| capture_command(key, COMMANDS.fetch(key)) if EXECUTABLE.key?(key) }
      raise ArgumentError, "checkout changed during proposal execution" unless clean_head! == before

      by_key = executed.to_h { |row| [row.fetch("key"), row] }
      criteria = selected_rows.flat_map do |issue, row|
        row.fetch("criteria").map do |id, contract|
          checks = contract.fetch("checks").map do |key|
            by_key[key] || { "key" => key, "command" => COMMANDS.fetch(key), "status" => "not_run", "reason" => "nonstandard_command" }
          end
          { "issue" => issue.to_i, "criterion" => id, "checks" => checks,
            "negative_control" => contract.fetch("negative_control"), "remaining_work" => contract.fetch("remaining_work"),
            "status" => checks.all? { |entry| entry.fetch("status") == "passed" } ? "checks_passed_scope_unproven" : "not_satisfied" }
        end
      end
      { "kind" => "proposal_execution_observation", "issue" => 84, "work_id" => "W84.4",
        "checkout_head" => before, "snapshot_sha256" => scope.fetch(:snapshot_sha256),
        "proposal_sha256" => Digest::SHA256.hexdigest(JSON.generate(proposals)), "close_allowed" => false,
        "attestation" => false, "promotion" => false, "commands" => executed, "criteria" => criteria,
        "unexecuted_proposal_commands" => ((COMMANDS.keys - command_keys) + (command_keys - EXECUTABLE.keys)).uniq.sort,
        "outstanding_negative_controls" => criteria.map { |row| { "criterion" => row.fetch("criterion"), "description" => row.fetch("negative_control"), "status" => "not_independently_executed" } },
        "remaining_work" => criteria.map { |row| { "criterion" => row.fetch("criterion"), "description" => row.fetch("remaining_work") } },
        "execution" => "local_observation_only" }
    end
  end
end

if $PROGRAM_NAME == __FILE__
  begin
    raise ArgumentError, "Usage: ruby tools/assurance_proposal_run.rb SNAPSHOT ISSUE [ISSUE ...]" if ARGV.size < 2
    snapshot = RailsFormal::AssuranceProposalRun::R::S.catalog_file(ARGV.shift)
    result = RailsFormal::AssuranceProposalRun.run(snapshot, ARGV)
    puts JSON.pretty_generate(result)
    exit 1 if result.fetch("commands").any? { |row| row.fetch("status") != "passed" } ||
              result.fetch("criteria").any? { |row| row.fetch("checks").any? { |check| check.fetch("status") != "passed" } }
  rescue ArgumentError, KeyError, TypeError, SystemCallError, JSON::ParserError => error
    warn "proposal run: #{error.message}"
    exit 2
  end
end
