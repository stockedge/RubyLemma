# frozen_string_literal: true

require "minitest/autorun"
require "tmpdir"
require "digest"
require "json"
require_relative "../tools/assurance_proposal_run"

class AssuranceProposalRunTest < Minitest::Test
  R = RailsFormal::AssuranceProposalRun

  def with_singleton_methods(object, replacements)
    originals = replacements.to_h do |name, replacement|
      original = object.method(name)
      object.define_singleton_method(name, replacement)
      [name, original]
    end
    yield
  ensure
    originals&.each { |name, original| object.define_singleton_method(name, original) }
  end

  def test_literal_map_covers_all_fifty_tracked_commands
    proposal = RailsFormal::AssuranceProposalReview.plans.fetch("rails")
    assert_equal 50, R::COMMANDS.size
    assert_equal proposal.fetch("commands"), R::COMMANDS
    assert_equal 50, R::EXECUTABLE.size
    assert_empty R::COMMANDS.keys - R::EXECUTABLE.keys
    R::EXECUTABLE.each do |key, command|
      original_git = RailsFormal::CheckoutGit::ENVIRONMENT
      path, seed = nil, nil
      env = original_git.merge("GIT_CONFIG_COUNT" => "1", "GIT_CONFIG_KEY_0" => "safe.directory", "GIT_CONFIG_VALUE_0" => R.repository_root)
      begin
        RailsFormal::CheckoutGit.send(:remove_const, :ENVIRONMENT)
        RailsFormal::CheckoutGit.const_set(:ENVIRONMENT, env)
        path, seed = R.parse_command!(key, command)
      ensure
        RailsFormal::CheckoutGit.send(:remove_const, :ENVIRONMENT)
        RailsFormal::CheckoutGit.const_set(:ENVIRONMENT, original_git)
      end
      assert path.start_with?(R.repository_root + File::SEPARATOR)
      assert File.file?(path)
      if key == "history"
        assert_nil seed
      else
        assert_operator seed, :>, 0
      end
    end
  end

  def test_rejects_tampered_unknown_and_nonstandard_commands
    assert_raises(ArgumentError) { R.parse_command!("policy_expression", "ruby test/policy_expression_test.rb --seed 55; echo bad") }
    assert_raises(ArgumentError) { R.parse_command!("injected", "ruby test/policy_expression_test.rb --seed 55") }
    history_path, history_seed = R.parse_command!("history", R::COMMANDS.fetch("history"))
    assert_equal File.join(R.repository_root, "test/integration/distribution_history.sh"), history_path
    assert_nil history_seed
    assert_raises(ArgumentError) { R.parse_command!("history", "bash test/integration/distribution_history.sh; echo bad") }
    path, seed = R.parse_command!("short", R::COMMANDS.fetch("short"))
    assert_equal File.join(R.repository_root, "tools/gap_211_pbt.rb"), path
    assert_equal 211, seed
  end

  def test_history_summary_requires_exact_success_and_valid_receipt_marker
    workdir = "/tmp/rails-history.Ab12Cd34"
    output = ["Private logs and packages: #{workdir}",
              "Three consistent diagnoses. Checkout-dependent package rejected.",
              "distribution history receipt valid", ""].join("\n")
    assert_equal [workdir, nil], R.parse_history_summary(output, stderr: "", exit_code: 0)
    assert_equal [nil, "history_nonzero_exit"], R.parse_history_summary(output, stderr: "", exit_code: 1)
    assert_equal [nil, "history_stderr"], R.parse_history_summary(output, stderr: "warning", exit_code: 0)
    assert_equal [nil, "history_output_mismatch"], R.parse_history_summary(output + "forged\n", stderr: "", exit_code: 0)
    assert_equal [nil, "history_workdir_mismatch"],
                 R.parse_history_summary(output.sub(workdir, "C:/outside/receipt"), stderr: "", exit_code: 0)
    assert_equal [nil, "history_summary_mismatch"],
                 R.parse_history_summary(output.sub("Three consistent diagnoses.", "One command failed."), stderr: "", exit_code: 0)
  end

  def test_history_receipt_validator_rejects_paths_outside_fixed_private_temp_scope
    assert_raises(ArgumentError) { R.validate_history_receipt!("C:/outside/receipt.json") }
    assert_raises(ArgumentError) { R.validate_history_receipt!("/tmp/rails-history.ABCDEFGH/../receipt.json") }
  end

  def test_history_command_is_explicitly_blocked_without_linux_host
    path = File.join(R.repository_root, "test/integration/distribution_history.sh")
    row = nil
    with_singleton_methods(R, parse_command!: ->(_key, _command) { [path, nil] }, linux_host?: -> { false }) do
      row = R.capture_command("history", R::COMMANDS.fetch("history"))
    end
    assert_equal "blocked", row.fetch("status")
    assert_equal "linux_only_command", row.fetch("failure_reason")
    assert_nil row.fetch("exit_code")
    assert_equal ["bash", "test/integration/distribution_history.sh"], row.fetch("argv")
  end

  def test_stdout_summary_is_strict_and_nonzero_assertion_free_runs_fail
    counts, error = R.parse_summary("2 runs, 4 assertions, 0 failures, 0 errors, 0 skips\n")
    assert_nil error
    assert_equal 4, counts.fetch("assertions")
    minitest_output = "Run options: --seed 56\n\n# Running:\n\n.\n\nFinished in 0.000311s, 3214.4005 runs/s, 16072.0027 assertions/s.\n\n1 runs, 5 assertions, 0 failures, 0 errors, 0 skips\n"
    assert_equal [{ "runs" => 1, "assertions" => 5, "failures" => 0, "errors" => 0, "skips" => 0 }, nil],
                 R.parse_summary(minitest_output)
    assert_equal [nil, "missing_summary"], R.parse_summary("summary on stderr is ignored")
    assert_equal [nil, "duplicate_summaries"], R.parse_summary("1 runs, 1 assertions, 0 failures, 0 errors, 0 skips\n1 runs, 1 assertions, 0 failures, 0 errors, 0 skips\n")
    assert_equal [nil, "zero_runs"], R.parse_summary("0 runs, 1 assertions, 0 failures, 0 errors, 0 skips\n")
    assert_equal [nil, "unexpected_stdout"], R.parse_summary("2 runs, 4 assertions, 0 failures, 0 errors, 0 skips\nforged trailing text\n")
    assert_equal [nil, "unexpected_stdout"], R.parse_summary("preamble\n1 runs, 1 assertions, 0 failures, 0 errors, 0 skips\ntrailing text\n")
    skipped_summary = "Run options: --seed 56\n# Running:\nS\n1 runs, 2 assertions, 0 failures, 0 errors, 1 skips\n"
    footer = "You have skipped tests. Run with --verbose for details."
    assert_equal [{ "runs" => 1, "assertions" => 2, "failures" => 0, "errors" => 0, "skips" => 1 }, nil],
                 R.parse_summary("#{skipped_summary}#{footer}\n")
    assert_equal [nil, "unexpected_stdout"],
                 R.parse_summary("Run options: --seed 56\n1 runs, 2 assertions, 0 failures, 0 errors, 0 skips\n#{footer}\n")
    assert_equal [nil, "unexpected_stdout"],
                 R.parse_summary("#{skipped_summary}#{footer}\nforged trailing text\n")
    assert_equal [nil, "unexpected_stdout"],
                 R.parse_summary("#{skipped_summary}You have skipped tests.\n")
    assert_equal [({ "runs" => 1, "assertions" => 0, "failures" => 0, "errors" => 0, "skips" => 0 }), "zero_assertions"],
                 R.parse_summary("1 runs, 0 assertions, 0 failures, 0 errors, 0 skips\n")
  end

  def differential_output(seed: 163, assertions: 12, fixed: 44, random: 3600)
    stages = [
      "[1/6] Checking that every Examples/*.lean is imported, required and listed in EXPECTED_PUBLIC_API...",
      "[2/6] Running the Lean oracle (native Lean, Core and RubySem must agree on each vector) and comparing the generated Ruby #{RUBY_VERSION}...",
      "[2/6] Checking the generated string-predicate module against Ruby String operations...",
      "[3/6] Verifying proof/theorem erasure and the public API surface via `lean_ruby report`...",
      "[4/6] Verifying hardened runtime, adversarial inputs and regression Examples...",
      "[5/6] Comparing the generated Ruby with Lean on seeded random vectors...",
      "[6/6] Checking that every exported method was exercised, then summarizing..."
    ]
    summary = "ALL DIFFERENTIAL, SECURITY & REGRESSION CHECKS PASSED " \
              "(#{assertions} assertions; generated Ruby tested equal to Lean on #{fixed} fixed and " \
              "#{random} random vectors, seed=#{seed})."
    (["random seed: #{seed} (rerun with SEED=#{seed})", *stages[0...-1],
      "      300 vectors per section, seed #{seed}", stages.last, summary].join("\n")) + "\n"
  end

  def test_differential_summary_requires_seed_ordered_stages_and_positive_counts
    counts, error = R.parse_differential_summary(differential_output, seed: 163)
    assert_nil error
    assert_equal({ "assertions" => 12, "fixed_vectors" => 44, "random_vectors" => 3600, "seed" => 163 }, counts)

    assert_equal [nil, "missing_differential_summary"],
                 R.parse_differential_summary("Run options: --seed 163\n1 runs, 4 assertions, 0 failures, 0 errors, 0 skips\n", seed: 163)
    assert_equal [nil, "duplicate_differential_summaries"],
                 R.parse_differential_summary(differential_output + differential_output.lines.last, seed: 163)
    assert_equal [nil, "unexpected_stdout"],
                 R.parse_differential_summary(differential_output + "forged trailing text\n", seed: 163)
    assert_equal [nil, "unexpected_stdout"],
                 R.parse_differential_summary(differential_output + "Run options: --seed 163\n", seed: 163)
    assert_equal [nil, "unexpected_stdout"],
                 R.parse_differential_summary(differential_output + "1 runs, 1 assertions, 0 failures, 0 errors, 0 skips\n", seed: 163)

    missing_stage = differential_output.sub("[4/6] Verifying hardened runtime, adversarial inputs and regression Examples...\n", "")
    assert_equal [nil, "differential_stage_mismatch"], R.parse_differential_summary(missing_stage, seed: 163)
    reversed_stages = differential_output.sub(
      "[5/6] Comparing the generated Ruby with Lean on seeded random vectors...\n" \
      "      300 vectors per section, seed 163\n" \
      "[6/6] Checking that every exported method was exercised, then summarizing...",
      "[6/6] Checking that every exported method was exercised, then summarizing...\n" \
      "[5/6] Comparing the generated Ruby with Lean on seeded random vectors...\n" \
      "      300 vectors per section, seed 163"
    )
    assert_equal [nil, "differential_stage_mismatch"], R.parse_differential_summary(reversed_stages, seed: 163)
    assert_equal [nil, "differential_seed_mismatch"], R.parse_differential_summary(differential_output(seed: 164), seed: 163)
    wrong_summary_seed = differential_output.sub("seed=163).", "seed=164).")
    assert_equal [nil, "differential_seed_mismatch"], R.parse_differential_summary(wrong_summary_seed, seed: 163)
    assert_equal [nil, "zero_assertions"], R.parse_differential_summary(differential_output(assertions: 0), seed: 163)
    assert_equal [nil, "zero_fixed_vectors"], R.parse_differential_summary(differential_output(fixed: 0), seed: 163)
    assert_equal [nil, "zero_random_vectors"], R.parse_differential_summary(differential_output(random: 0), seed: 163)
  end

  def test_capture_differential_passes_and_records_child_only_seed_and_argv
    path = File.join(R.repository_root, "test/differential_test.rb")
    success_status = Object.new
    success_status.define_singleton_method(:success?) { true }
    success_status.define_singleton_method(:exitstatus) { 0 }
    failed_status = Object.new
    failed_status.define_singleton_method(:success?) { false }
    failed_status.define_singleton_method(:exitstatus) { 1 }
    captured = nil
    valid_output = differential_output(seed: 163)
    capture = lambda do |env, *argv, chdir:|
      captured = { "env" => env, "argv" => argv, "chdir" => chdir }
      [valid_output, "", success_status]
    end
    original_seed = ENV["SEED"]
    original_random_cases = ENV["RANDOM_CASES"]
    ENV["SEED"] = "2026"
    ENV["RANDOM_CASES"] = "7"
    with_singleton_methods(R, parse_command!: ->(_key, _command) { [path, 163] }) do
      with_singleton_methods(Open3, capture3: capture) do
        row = R.capture_command("differential", R::COMMANDS.fetch("differential"))
        expected_env = RailsFormal::CheckoutGit::ENVIRONMENT.merge("SEED" => "163", "RANDOM_CASES" => "300")
        assert_equal "passed", row.fetch("status")
        assert_equal({ "SEED" => "163", "RANDOM_CASES" => "300" }, row.fetch("env_overrides"))
        assert_equal expected_env, captured.fetch("env")
        assert_equal [RbConfig.ruby, path, "--seed", "163"], row.fetch("argv")
        assert_equal row.fetch("argv"), captured.fetch("argv")
        assert_equal 163, row.dig("counts", "seed")
        assert_equal "2026", ENV.fetch("SEED")
        assert_equal "7", ENV.fetch("RANDOM_CASES")

        with_singleton_methods(Open3, capture3: ->(_env, *_argv, chdir:) { [valid_output, "", failed_status] }) do
          failed = R.capture_command("differential", R::COMMANDS.fetch("differential"))
          assert_equal "failed", failed.fetch("status")
          assert_equal "nonzero_exit", failed.fetch("failure_reason")
          assert_equal 1, failed.fetch("exit_code")
        end

        with_singleton_methods(Open3, capture3: ->(_env, *_argv, chdir:) { [valid_output + "garbage\n", "", success_status] }) do
          rejected = R.capture_command("differential", R::COMMANDS.fetch("differential"))
          assert_equal "failed", rejected.fetch("status")
          assert_equal "unexpected_stdout", rejected.fetch("failure_reason")
        end
      end
    end
  ensure
    original_seed.nil? ? ENV.delete("SEED") : ENV["SEED"] = original_seed
    original_random_cases.nil? ? ENV.delete("RANDOM_CASES") : ENV["RANDOM_CASES"] = original_random_cases
  end

  def test_capture_command_parses_real_minitest_subprocess_and_retains_skipped_counts
    command = "ruby test/semantic_diff_incomparable_test.rb --seed 56"
    env = RailsFormal::CheckoutGit::ENVIRONMENT.merge("GIT_CONFIG_COUNT" => "1", "GIT_CONFIG_KEY_0" => "safe.directory",
                                                       "GIT_CONFIG_VALUE_0" => R.repository_root)
    original_git = RailsFormal::CheckoutGit::ENVIRONMENT
    RailsFormal::CheckoutGit.send(:remove_const, :ENVIRONMENT)
    RailsFormal::CheckoutGit.const_set(:ENVIRONMENT, env)
    row = R.capture_command("semantic_diff_incomparable", command)
    assert_equal "passed", row.fetch("status")
    assert_equal({ "runs" => 1, "assertions" => 5, "failures" => 0, "errors" => 0, "skips" => 0 }, row.fetch("counts"))
  ensure
    RailsFormal::CheckoutGit.send(:remove_const, :ENVIRONMENT)
    RailsFormal::CheckoutGit.const_set(:ENVIRONMENT, original_git)
  end

  def test_skip_advisory_after_stdout_summary_does_not_erase_counts
    output = "Run options: --seed 56\n# Running:\nS\n1 runs, 2 assertions, 0 failures, 0 errors, 1 skips\nYou have skipped tests. Run with --verbose for details.\n"
    counts, error = R.parse_summary(output)
    assert_equal 1, counts.fetch("skips")
    assert_nil error
    counts, error = R.parse_summary("Run options: --seed 56\n# Running:\nS\n1 runs, 2 assertions, 0 failures, 0 errors, 1 skips\n")
    assert_equal 1, counts.fetch("skips")
    assert_nil error
  end

  def test_capture_command_keeps_real_minitest_skips_failed_with_reason
    Dir.mktmpdir("proposal-run-skip") do |work|
      path = File.join(work, "skip_probe_test.rb")
      File.write(path, <<~RUBY)
        require "minitest/autorun"
        class ProposalRunSkipProbe < Minitest::Test
          def test_pass
            assert true
          end

          def test_skip
            skip "probe"
          end
        end
      RUBY
      with_singleton_methods(R, parse_command!: ->(_key, _command) { [path, 56] }) do
        row = R.capture_command("semantic_diff_incomparable", "ruby test/semantic_diff_incomparable_test.rb --seed 56")
        assert_equal 0, row.fetch("exit_code")
        assert_equal({ "runs" => 2, "assertions" => 1, "failures" => 0, "errors" => 0, "skips" => 1 }, row.fetch("counts"))
        assert_equal "failed", row.fetch("status")
        assert_equal "skips", row.fetch("failure_reason")
      end
    end
  end

  def test_run_uses_one_plan_snapshot_deduplicates_and_records_nonstandard_commands
    snapshot = { "repository_id" => "R_kgDOWFSSGA" }
    plans = { "rails" => {
      "kind" => "contract_proposals", "close_allowed" => false, "repository_id" => "R_kgDOWFSSGA",
      "issues" => R::PROPOSAL_KEYS.to_h { |key| [key, { "criteria" => {
        "C1" => { "checks" => %w[policy_expression short], "negative_control" => "negative", "remaining_work" => "work" },
        "C2" => { "checks" => %w[policy_expression], "negative_control" => "negative", "remaining_work" => "work" }
      } }] }, "commands" => R::COMMANDS
    } }
    scope = { drift: {}, checkout_head: "head", snapshot_sha256: "snapshot" }
    calls = []
    review_module = RailsFormal::AssuranceProposalReview
    with_singleton_methods(review_module, plans: -> { calls << :plans; plans },
      bindings: ->(_snapshot) { { fake: true } },
      compare: ->(_review, received, _baseline) { raise "different plan object" unless received.equal?(plans); scope },
      baseline: -> { { fake: true } }) do
      with_singleton_methods(R, clean_head!: -> { "head" },
        capture_command: ->(key, command) { calls << [key, command]; { "key" => key, "status" => "passed" } }) do
        result = R.run(snapshot, ["55"])
        assert_equal 1, calls.count(:plans)
        assert_equal %w[policy_expression short], calls.select { |v| v.is_a?(Array) }.map(&:first).sort
        assert_equal ["history"], result.fetch("unexecuted_proposal_commands").grep(/\A(?:history|short)\z/)
        assert_equal "passed", result.dig("criteria", 0, "checks", 1, "status")
      end
    end
  end

  def short_report
    domains = R::PBT7_DOMAIN_SIZES.to_h do |domain, size|
      positive_categories = %w[boundary exception invalid_input nil_input state_transition].to_h do |category|
        [category, { "domain_values" => 1, "attempted" => 0, "accepted" => 0, "rejected" => 0, "unreached_values" => 1 }]
      end
      positive = {
        "criterion_id" => "PBT7.C1", "domain" => domain, "status" => "insufficient", "domain_size" => size,
        "attempted" => 1, "sample_count" => 1, "accepted" => 0, "rejected" => 1, "unknown_samples" => 0,
        "issues" => %w[missing_domain_values distribution_bias], "categories" => positive_categories
      }
      controls = {
        "boundary_excluding" => { "status" => "insufficient", "issues" => ["missing_domain_values"], "unreached_categories" => ["boundary"] },
        "all_rejected" => { "status" => "insufficient", "all_samples_rejected" => true, "attempted" => 1,
                            "accepted" => 0, "rejected" => 1, "issues" => ["all_samples_rejected"],
                            "categories" => positive_categories },
        "biased" => { "status" => "insufficient", "biased" => true, "issues" => ["distribution_bias"] }
      }
      [domain, { "criterion_id" => "PBT7.C1", "domain" => domain, "seed" => 211, "trials" => 1,
                 "status" => "rejected", "checks" => { "positive_uniform_sufficient" => false,
                   "boundary_excluding_detected" => true, "all_rejected_detected" => true, "biased_detected" => true },
                 "positive" => positive, "negative_controls" => controls }]
    end
    {
      "schema_version" => 1, "kind" => "rails_formal_gap_211_pbt_reliability", "issue_id" => 211,
      "parent_issue_id" => 50, "seed" => 211, "status" => "rejected", "checks" => R::PBT7_CHECKS,
      "work_ids" => %w[PBT7.C1 PBT7.C2 PBT7.C3 PBT7.C4], "criteria_ids" => %w[PBT7.C1 PBT7.C2 PBT7.C3 PBT7.C4],
      "finite_scope_only" => true,
      "pbt7_c1" => { "criterion_id" => "PBT7.C1", "seed" => 211, "status" => "rejected", "status_category" => "rejected",
                     "checks" => R::PBT7_DOMAIN_SIZES.keys.to_h { |domain| [domain, false] }, "domains" => domains },
      "pbt7_c4" => { "criterion_id" => "PBT7.C4", "issue_id" => 211, "target_issues" => [33, 36], "seed" => 211,
                     "budget" => { "trials" => 1, "coverage_budget" => 60, "replay_count" => 10 },
                     "finite_scope_only" => true, "generalization_forbidden_outside_finite_domain" => true,
                     "unverified" => { "outside_finite_domain" => "not_verified",
                       "real_database_beyond_neutral_fixture" => "not_verified", "arbitrary_rails_applications" => "not_verified" } }
    }
  end

  def test_short_expected_negative_requires_exact_pbt7_rejection_and_domain_controls
    stdout = JSON.generate(short_report)
    counts, issue = R.parse_short_negative_control(stdout, stderr: "", exit_code: 1)
    assert_nil issue
    assert_equal true, counts.fetch("expected_negative")
    assert_equal R::PBT7_CHECKS, counts.fetch("pbt7_checks")
    assert_equal R::PBT7_DOMAIN_SIZES.keys.sort, counts.fetch("domains")

    assert_equal [nil, "short_control_exit_mismatch"], R.parse_short_negative_control(stdout, stderr: "", exit_code: 0)
    assert_equal [nil, "short_control_malformed_json"], R.parse_short_negative_control("{bad", stderr: "", exit_code: 1)
    assert_equal [nil, "short_control_shape_mismatch"], R.parse_short_negative_control("{}", stderr: "", exit_code: 1)
    arbitrary_failure = JSON.generate("status" => "error", "message" => "CLI failed")
    assert_equal [nil, "short_control_shape_mismatch"],
                 R.parse_short_negative_control(arbitrary_failure, stderr: "", exit_code: 1)
    assert_equal [nil, "short_control_stderr"], R.parse_short_negative_control(stdout, stderr: "load error", exit_code: 1)

    mutated = short_report
    mutated.dig("pbt7_c1", "domains", "authorization", "negative_controls", "all_rejected")["accepted"] = 1
    assert_equal [nil, "short_control_audit_mismatch"],
                 R.parse_short_negative_control(JSON.generate(mutated), stderr: "", exit_code: 1)

    false_success = short_report
    false_success["status"] = "verified"
    assert_equal [nil, "short_control_shape_mismatch"],
                 R.parse_short_negative_control(JSON.generate(false_success), stderr: "", exit_code: 1)
  end

  def test_capture_short_executes_the_real_cli_as_an_expected_negative_control
    original_git = RailsFormal::CheckoutGit::ENVIRONMENT
    env = original_git.merge("GIT_CONFIG_COUNT" => "1", "GIT_CONFIG_KEY_0" => "safe.directory",
                             "GIT_CONFIG_VALUE_0" => R.repository_root)
    RailsFormal::CheckoutGit.send(:remove_const, :ENVIRONMENT)
    RailsFormal::CheckoutGit.const_set(:ENVIRONMENT, env)
    row = R.capture_command("short", R::COMMANDS.fetch("short"))
    assert_equal "passed", row.fetch("status"), row.inspect
    assert_equal 1, row.fetch("exit_code")
    assert_equal true, row.dig("counts", "expected_negative")
    assert_equal Digest::SHA256.hexdigest(""), row.fetch("stderr_sha256")
    assert_match(/\A[0-9a-f]{64}\z/, row.fetch("source_test_sha256"))
    assert_equal [RbConfig.ruby, File.join(R.repository_root, "tools/gap_211_pbt.rb"), "verify",
                  "--seed", "211", "--trials", "1", "--budget", "60", "--replay-count", "10"], row.fetch("argv")
  ensure
    RailsFormal::CheckoutGit.send(:remove_const, :ENVIRONMENT)
    RailsFormal::CheckoutGit.const_set(:ENVIRONMENT, original_git)
  end

  def test_run_rejects_checkout_drift_after_execution
    snapshot = { "repository_id" => "R_kgDOWFSSGA" }
    plans = { "rails" => {
      "kind" => "contract_proposals", "close_allowed" => false, "repository_id" => "R_kgDOWFSSGA",
      "issues" => R::PROPOSAL_KEYS.to_h { |key| [key, { "criteria" => { "C1" => { "checks" => ["policy_expression"], "negative_control" => "negative", "remaining_work" => "work" } } }] },
      "commands" => R::COMMANDS
    } }
    review_module = RailsFormal::AssuranceProposalReview
    sequence = ["before", "after"]
    with_singleton_methods(review_module, plans: -> { plans }, bindings: ->(_snapshot) { { fake: true } },
      compare: ->(_review, _plans, _baseline) { { drift: {}, checkout_head: "before", snapshot_sha256: "snapshot" } },
      baseline: -> { { fake: true } }) do
      with_singleton_methods(R, clean_head!: -> { sequence.shift },
        capture_command: ->(key, command) { { "key" => key, "status" => "passed" } }) do
        assert_raises(ArgumentError) { R.run(snapshot, ["55"]) }
      end
    end
  end

  def test_run_rejects_scope_checkout_head_mismatch_before_execution
    snapshot = { "repository_id" => "R_kgDOWFSSGA" }
    plans = { "rails" => {
      "kind" => "contract_proposals", "close_allowed" => false, "repository_id" => "R_kgDOWFSSGA",
      "issues" => R::PROPOSAL_KEYS.to_h { |key| [key, { "criteria" => { "C1" => { "checks" => ["policy_expression"], "negative_control" => "negative", "remaining_work" => "work" } } }] },
      "commands" => R::COMMANDS
    } }
    calls = []
    review_module = RailsFormal::AssuranceProposalReview
    with_singleton_methods(review_module, plans: -> { plans }, bindings: ->(_snapshot) { { fake: true } },
      compare: ->(_review, _plans, _baseline) { { drift: {}, checkout_head: "different", snapshot_sha256: "snapshot" } },
      baseline: -> { { fake: true } }) do
      with_singleton_methods(R, clean_head!: -> { "head" },
        capture_command: ->(*) { calls << :executed; { "key" => "policy_expression", "status" => "passed" } }) do
        assert_raises(ArgumentError) { R.run(snapshot, ["55"]) }
        assert_empty calls
      end
    end
  end

  def test_checkout_git_environment_is_used_without_configuration_injection
    refute_includes R.method(:git).source_location.to_s, "GIT_CONFIG"
    refute_includes R.method(:capture_command).source_location.to_s, "GIT_CONFIG"
    assert_equal RailsFormal::CheckoutGit::ENVIRONMENT, RailsFormal::CheckoutGit::ENVIRONMENT
  end
end
