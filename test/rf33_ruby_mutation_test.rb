# frozen_string_literal: true

require "fileutils"
require "minitest/autorun"
require "open3"
require "tmpdir"

class Rf33RubyMutationTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  IMPLEMENTATION = "lib/rails_formal/verification_portfolio.rb"
  SUITE = "test/verification_portfolio_33_test.rb"
  INPUTS = [SUITE, "lib/rails_formal/checkout_git.rb", "test/fixtures/pbt/leave_balance.rb",
            "lib/rails_formal/integer_bounds.rb", "lib/rails_formal/integer_parity.rb",
            "lib/rails_formal/semantic_diff.rb", "lib/rails_formal/policy_expression.rb",
            "test/fixtures/pbt/generated_leave_balance_test.rb",
            "test/fixtures/quint/counterexample_minimizer.qnt", "Rails/LeaveApproval.lean"].freeze

  def run_regressions(dir, source)
    File.binwrite(File.join(dir, IMPLEMENTATION), source)
    Open3.capture2e(RbConfig.ruby, SUITE, "--seed", "33", "-n", "/test_counterexample_[bc]_/", chdir: dir)
  end

  def test_real_regressions_detect_lost_evidence_checks
    source = File.binread(File.join(ROOT, IMPLEMENTATION))
    Dir.mktmpdir("rf33-checks") do |dir|
      FileUtils.mkdir_p(File.dirname(File.join(dir, IMPLEMENTATION)))
      INPUTS.each do |path|
        destination = File.join(dir, path)
        FileUtils.mkdir_p(File.dirname(destination))
        FileUtils.cp(File.join(ROOT, path), destination)
      end
      output, status = run_regressions(dir, source)
      assert status.success?, output
      assert_match(/2 runs, \d+ assertions, 0 failures, 0 errors, 0 skips/, output)

      # A load error or an unrelated failure is not a detected mutation.
      false_pass = {
        "b" => /Expected: "gap"\s+Actual: "planned_complete"/,
        "c" => /Expected: "unverified"\s+Actual: "passed"/
      }
      entry = "def verify_method_evidence(method, evidence, property, root:, seen_executions: nil)"
      path_only = <<~RUBY
        exists = evidence.is_a?(Hash) && File.file?(File.join(root, evidence.fetch("path")))
        return { valid: exists, status: exists ? "passed" : "unverified", reasons: [] }
      RUBY
      [
        ["if ev_kind != method", "if false", { "b" => /Expected .*method_kind.* to match/ }],
        ["if ev_prop != prop_id && !covered.include?(prop_id)", "if false",
         { "b" => /Expected .*property_id.* to match/ }],
        ["if prior_prop && prior_prop != prop_id", "if false",
         { "b" => /Expected .*reused.* to match/ }],
        ["covered.include?(prop_id) && covered.include?(prior_prop)",
         "covered.include?(prop_id) || covered.include?(prior_prop)",
         { "b" => /Expected .*reused.* to match/ }],
        ["elsif artifact_digest != actual_sha", "elsif false",
         { "c" => /Expected: "stale"\s+Actual: "unverified"/ }],
        ["unless property.instance_of?(ExecutedProperty) && property.current?(root, method, evidence)",
         "unless true", false_pass],
        [entry, entry + "\n" + path_only, false_pass]
      ].each do |guard, replacement, failures|
        assert_equal 1, source.scan(guard).size, guard
        output, status = run_regressions(dir, source.sub(guard, replacement))
        assert_equal 1, status.exitstatus, output
        assert_match(/2 runs, \d+ assertions, #{failures.size} failures, 0 errors, 0 skips/, output)
        failures.each do |example, diagnostic|
          assert_includes output, "#test_counterexample_#{example}_"
          assert_match diagnostic, output
        end
      end
    end
  end
end
