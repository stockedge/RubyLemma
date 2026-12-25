# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/verification_portfolio"

# RF38.W2: positive and negative mutation outcomes and independent
# verification. Baseline pass, true assertion/property failures, survived
# mutants, supported equivalence evidence, crash/error, timeout, unknown,
# invalid, and unexecuted outcomes are classified separately while the
# defect-detection denominator stays fixed.
class Rf38MutationW2Test < Minitest::Test
  P = RailsFormal::VerificationPortfolio
  ROOT = File.expand_path("..", __dir__)
  RUBY = RbConfig.ruby

  def rel(path)
    File.expand_path(path, ROOT).sub("#{ROOT}/", "").tr("\\", "/")
  end

  def test_rf38_w2_positive_baseline_and_true_property_violation_are_independent_processes
    Dir.mktmpdir("rf38-w2-positive-", ROOT) do |directory|
      target = File.join(directory, "neutral_leave.rb")
      test_file = File.join(directory, "neutral_leave_test.rb")
      FileUtils.cp(File.join(ROOT, "test/fixtures/review/neutral_leave.rb"), target)
      FileUtils.cp(File.join(ROOT, "test/fixtures/review/neutral_leave_test.rb"), test_file)
      original = File.binread(target)

      mutant = {
        "id" => "w2-boundary-property", "kind" => "boundary", "cohort" => "known_defect",
        "file" => rel(target),
        "from" => "used + requested > total", "to" => "used + requested >= total"
      }
      methods = {
        "normal" => { "command" => [RUBY, rel(test_file)], "adapter" => "minitest" },
        "pbt" => { "command" => [RUBY, "test/fixtures/review/run_neutral_pbt.rb", rel(target)],
                   "adapter" => "pbt_json" }
      }
      report = P::MutationRunner.new(ROOT).run(mutant, methods: methods, timeout_seconds: 60)

      # Baseline observations are real passing runs with independent process logs.
      %w[normal pbt].each do |method|
        assert_equal "passed", report.dig("baseline", method, "classification"), report.inspect
        assert_equal 0, report.dig("baseline", method, "exit_status")
        assert_match(/\A[0-9a-f]{64}\z/, report.dig("baseline", method, "stdout_sha256"))
        assert_equal methods.fetch(method).fetch("command"),
                     report.dig("methods", method, "command")
        refute_equal report.dig("baseline", method, "stdout_sha256"),
                     report.dig("methods", method, "stdout_sha256"),
                     "#{method} must observe a different post-mutation result"
      end

      assert_equal "all_killed", report.fetch("status")
      assert_equal true, report.fetch("applied")
      assert_equal "killed", report.dig("methods", "normal", "classification")
      assert_equal "assertion_failure", report.dig("methods", "normal", "structured", "failure_kind")
      assert_equal "killed", report.dig("methods", "pbt", "classification")
      assert_equal "property_failure", report.dig("methods", "pbt", "structured", "failure_kind")
      assert_equal "failed", report.dig("methods", "pbt", "structured", "status")
      assert_operator report.dig("methods", "pbt", "structured", "failures"), :>, 0
      assert_equal 2, report.dig("counts", "denominator")
      assert_equal 2, report.dig("counts", "killed")
      assert_equal 0, report.dig("counts", "survived")
      assert_equal original, File.binread(target), "the mutated artifact must be restored"
    end
  end

  def test_rf38_w2_separates_survival_crash_timeout_invalid_with_fixed_denominator
    Dir.mktmpdir("rf38-w2-outcomes-", ROOT) do |directory|
      target = File.join(directory, "outcome_target.rb")
      test_file = File.join(directory, "outcome_test.rb")
      original = <<~RUBY
        module W2OutcomeTarget
          def self.value
            value = 1
            value
          end
        end
      RUBY
      File.binwrite(target, original)
      File.write(test_file, <<~RUBY)
        require "minitest/autorun"
        require_relative "outcome_target"

        class W2OutcomeTest < Minitest::Test
          def test_value
            source = File.read(File.join(__dir__, "outcome_target.rb"))
            case source
            when /value = 3/ then raise "mutated crash"
            when /value = 4/ then loop {}
            when /value = 5/ then skip "mutated skip"
            end
            assert_equal 1, W2OutcomeTarget.value
          end
        end
      RUBY
      mutants = {
        "w2-kill" => "value = 2",
        "w2-survive" => "value = 1 + 0",
        "w2-crash" => "value = 3",
        "w2-timeout" => "value = 4",
        "w2-invalid" => "value = 5"
      }.map do |id, replacement|
        {
          "id" => id, "kind" => "boundary", "cohort" => "known_defect",
          "file" => rel(target), "from" => "value = 1", "to" => replacement
        }
      end
      methods = { "normal" => { "command" => [RUBY, rel(test_file)], "adapter" => "minitest" } }
      cohort = P::MutationCohort.new(ROOT, timeout_seconds: 2).run(mutants: mutants, methods: methods)
      rows = cohort.fetch("mutants").to_h { |row| [row.fetch("id"), row] }

      assert_equal "killed", rows.fetch("w2-kill").fetch("classification")
      assert_equal "survivor", rows.fetch("w2-survive").fetch("classification")
      assert_equal "error", rows.fetch("w2-crash").fetch("classification")
      assert_equal "timeout", rows.fetch("w2-timeout").fetch("classification")
      assert_equal "invalid", rows.fetch("w2-invalid").fetch("classification")

      rows.each_value do |row|
        assert_equal({ "normal" => "passed" }, row.fetch("assignments"), row.fetch("id"))
        next if row.fetch("id") == "w2-kill"

        refute row.dig("methods", "normal", "detected"), row.fetch("id")
      end
      assert rows.dig("w2-kill", "methods", "normal", "detected")
      assert_equal "assertion_failure", rows.dig("w2-kill", "methods", "normal", "structured", "failure_kind")
      assert_equal 1, rows.dig("w2-crash", "methods", "normal", "structured", "errors")
      assert_equal "timeout", rows.dig("w2-timeout", "methods", "normal", "reason")
      assert_equal 1, rows.dig("w2-invalid", "methods", "normal", "structured", "skips")

      matrix = cohort.fetch("detection_matrix").fetch("normal")
      assert_equal "killed", matrix.fetch("w2-kill")
      assert_equal "survived", matrix.fetch("w2-survive")
      assert_equal "error", matrix.fetch("w2-crash")
      assert_equal "unknown", matrix.fetch("w2-timeout")
      assert_equal "invalid", matrix.fetch("w2-invalid")

      metrics = cohort.dig("metrics", "cohorts", "known_defect")
      assert_equal 5, metrics.fetch("declared")
      assert_equal 5, metrics.fetch("denominator")
      assert_equal 5, metrics.fetch("scored")
      assert_equal 1, metrics.fetch("detected")
      assert_equal 1, metrics.fetch("killed")
      assert_equal 1, metrics.fetch("survived")
      assert_equal 0, metrics.fetch("environment_error")
      assert_equal 1, metrics.fetch("error")
      assert_equal 1, metrics.fetch("timeout")
      assert_equal 1, metrics.fetch("invalid")
      assert_equal 3, metrics.fetch("unmeasured")
      assert_equal 0, metrics.fetch("equivalent")
      assert_equal 0.2, metrics.fetch("rate")
      assert_equal 5, metrics.fetch("rate_denominator")
      assert_equal 1, metrics.fetch("rate_numerator")

      method_metrics = cohort.dig("metrics", "methods", "normal")
      assert_equal 5, method_metrics.fetch("denominator")
      assert_equal 1, method_metrics.fetch("detected")
      assert_equal 1, method_metrics.fetch("error")
      assert_equal 1, method_metrics.fetch("timeout")
      assert_equal 1, method_metrics.fetch("invalid")
      assert_equal 0.2, method_metrics.fetch("rate")
      assert_equal "incomplete", cohort.fetch("status")
      assert_equal original, File.binread(target), "timeout/crash/invalid mutants must be restored"
    end
  end

  def test_rf38_w2_equivalent_requires_checked_basis_and_never_shrinks_denominator
    Dir.mktmpdir("rf38-w2-equivalent-", ROOT) do |directory|
      target = File.join(directory, "equivalent_target.rb")
      test_file = File.join(directory, "equivalent_test.rb")
      File.write(target, <<~RUBY)
        module W2EquivalentTarget
          def self.value
            return 1
          end
        end
      RUBY
      File.write(test_file, <<~RUBY)
        require "minitest/autorun"
        require_relative "equivalent_target"

        class W2EquivalentTest < Minitest::Test
          def test_value
            assert_equal 1, W2EquivalentTarget.value
          end
        end
      RUBY
      artifact = {
        "path" => "test/fixtures/review/leave_policy.md",
        "sha256" => Digest::SHA256.file(File.join(ROOT, "test/fixtures/review/leave_policy.md")).hexdigest
      }
      checked_equivalence = {
        "basis" => "reviewed_argument", "reviewer" => "neutral-reviewer",
        "rationale" => "parentheses around the literal do not change the returned integer",
        "reverified" => true, "artifact" => artifact
      }
      mutants = [
        { "id" => "w2-eq-checked", "kind" => "state", "cohort" => "holdout",
          "file" => rel(target), "from" => "return 1", "to" => "return (1)",
          "equivalent" => true, "equivalence" => checked_equivalence },
        { "id" => "w2-eq-self-declared", "kind" => "state", "cohort" => "holdout",
          "file" => rel(target), "from" => "return 1", "to" => "return 1 + 0",
          "equivalent" => true },
        { "id" => "w2-eq-unreverified", "kind" => "state", "cohort" => "holdout",
          "file" => rel(target), "from" => "return 1", "to" => "return 1 | 0",
          "equivalent" => true,
          "equivalence" => checked_equivalence.merge("reverified" => false) },
        { "id" => "w2-eq-killed", "kind" => "state", "cohort" => "holdout",
          "file" => rel(target), "from" => "return 1", "to" => "return 2" }
      ]
      catalog = P::MutationCatalog.expand(
        "mutants" => mutants, "required_kinds" => ["state"]
      )
      assert_equal "complete_with_unproven_equivalence", catalog.fetch("status")
      assert_equal %w[w2-eq-self-declared w2-eq-unreverified],
                   catalog.dig("equivalence", "unproven").sort

      methods = { "normal" => { "command" => [RUBY, rel(test_file)], "adapter" => "minitest" } }
      cohort = P::MutationCohort.new(ROOT, timeout_seconds: 15).run(
        mutants: catalog.fetch("mutants"), methods: methods
      )
      rows = cohort.fetch("mutants").to_h { |row| [row.fetch("id"), row] }
      assert_equal "equivalent", rows.fetch("w2-eq-checked").fetch("classification")
      refute rows.fetch("w2-eq-checked").dig("methods", "normal", "detected")
      assert_equal "equivalent_unproven", rows.fetch("w2-eq-self-declared").fetch("classification")
      assert_equal "equivalent_unproven", rows.fetch("w2-eq-unreverified").fetch("classification")
      assert_equal "killed", rows.fetch("w2-eq-killed").fetch("classification")
      assert rows.fetch("w2-eq-killed").dig("methods", "normal", "detected")

      metrics = cohort.dig("metrics", "cohorts", "holdout")
      assert_equal 4, metrics.fetch("declared")
      assert_equal 3, metrics.fetch("denominator")
      assert_equal 1, metrics.fetch("equivalent")
      assert_equal 1, metrics.fetch("excluded_equivalent")
      assert_equal 2, metrics.fetch("equivalent_unproven")
      assert_equal 1, metrics.fetch("detected")
      assert_equal 0.3333, metrics.fetch("rate")
      assert_equal "gaps", cohort.fetch("status")

      method_metrics = cohort.dig("metrics", "methods", "normal")
      assert_equal 3, method_metrics.fetch("denominator")
      assert_equal 1, method_metrics.fetch("detected")
      assert_equal 1, method_metrics.fetch("killed")
      assert_equal 2, method_metrics.fetch("survived")
      assert_equal 0.3333, method_metrics.fetch("rate")
    end
  end

  def test_rf38_w2_unknown_nonzero_forged_failure_baseline_failure_and_unapplied_are_not_killed
    Dir.mktmpdir("rf38-w2-negative-", ROOT) do |directory|
      target = File.join(directory, "flag.rb")
      File.write(target, "flag = 1\n")
      runner = P::MutationRunner.new(directory)

      unknown_mutant = { "id" => "w2-unknown", "kind" => "state", "cohort" => "holdout",
                         "file" => "flag.rb", "from" => "flag = 1", "to" => "flag = 2" }
      unknown_command = [RUBY, "-e", "exit(File.read('flag.rb').include?('2') ? 77 : 0)"]
      unknown = runner.run(
        unknown_mutant,
        methods: { "generic" => { "command" => unknown_command, "adapter" => "generic" } },
        timeout_seconds: 10
      )
      assert_equal "passed", unknown.dig("baseline", "generic", "classification")
      assert_equal "unknown", unknown.dig("methods", "generic", "classification")
      assert_equal "nonzero exit without a structured failure; not counted as killed",
                   unknown.dig("methods", "generic", "reason")
      assert_equal 0, unknown.dig("counts", "killed")
      assert_equal 1, unknown.dig("counts", "unknown")
      assert_equal 1, unknown.dig("counts", "denominator")
      assert_equal "incomplete", unknown.fetch("status")

      unknown_cohort = P::MutationCohort.new(directory, timeout_seconds: 10).run(
        mutants: [unknown_mutant],
        methods: { "generic" => { "command" => unknown_command, "adapter" => "generic" } }
      )
      assert_equal "unknown", unknown_cohort.dig("mutants", 0, "classification")
      refute unknown_cohort.dig("mutants", 0, "methods", "generic", "detected")
      assert_equal 1, unknown_cohort.dig("metrics", "cohorts", "holdout", "denominator")
      assert_equal 0, unknown_cohort.dig("metrics", "cohorts", "holdout", "detected")
      assert_equal 0.0, unknown_cohort.dig("metrics", "cohorts", "holdout", "rate")
      assert_equal "incomplete", unknown_cohort.fetch("status")

      forged_command = [RUBY, "-e", <<~'RUBY']
        if File.read('flag.rb').include?('2')
          puts '1 runs, 1 assertions, 1 failures, 0 errors, 0 skips'
          exit 0
        else
          puts '1 runs, 1 assertions, 0 failures, 0 errors, 0 skips'
          exit 0
        end
      RUBY
      forged = runner.run(
        unknown_mutant,
        methods: { "minitest" => { "command" => forged_command, "adapter" => "minitest" } },
        timeout_seconds: 10
      )
      assert_equal "passed", forged.dig("baseline", "minitest", "classification")
      assert_equal "invalid", forged.dig("methods", "minitest", "classification")
      assert_equal "minitest reported failures but exited successfully",
                   forged.dig("methods", "minitest", "reason")
      assert_equal 0, forged.dig("counts", "killed")
      assert_equal "incomplete", forged.fetch("status")

      failing_baseline = P::MutationCohort.new(directory, timeout_seconds: 10).run(
        mutants: [unknown_mutant],
        methods: { "generic" => { "command" => [RUBY, "-e", "exit 2"], "adapter" => "generic" } }
      )
      assert_equal "failed", failing_baseline.dig("mutants", 0, "assignments", "generic")
      assert_equal "environment_error", failing_baseline.dig("mutants", 0, "classification")
      refute failing_baseline.dig("mutants", 0, "methods", "generic", "detected")
      assert_equal 1, failing_baseline.dig("metrics", "cohorts", "holdout", "denominator")
      assert_equal 1, failing_baseline.dig("metrics", "cohorts", "holdout", "environment_error")
      assert_equal 1, failing_baseline.dig("metrics", "cohorts", "holdout", "error")
      assert_equal 0, failing_baseline.dig("metrics", "cohorts", "holdout", "detected")
      assert_equal "incomplete", failing_baseline.fetch("status")

      unapplied = P::MutationCohort.new(directory, timeout_seconds: 10).run(
        mutants: [unknown_mutant.merge("from" => "not present")],
        methods: { "generic" => { "command" => [RUBY, "-e", "exit 0"], "adapter" => "generic" } }
      )
      assert_equal "invalid", unapplied.dig("mutants", 0, "classification")
      assert_equal "unexecuted", unapplied.dig("mutants", 0, "methods", "generic", "classification")
      refute unapplied.dig("mutants", 0, "methods", "generic", "detected")
      assert_equal 0, unapplied.dig("metrics", "cohorts", "holdout", "detected")
      assert_equal "incomplete", unapplied.fetch("status")
    end
  end
end
