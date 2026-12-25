# frozen_string_literal: true

require "minitest/autorun"
require "json"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/rspec_expectation_extractor"

# G0 observation matrix: every execution shape must keep static candidates and
# runtime evidence separate, and must never turn missing/ambiguous/unreached
# evidence into success.
class RspecG0ObservationMatrixTest < Minitest::Test
  REPO_ROOT = File.expand_path("..", __dir__)
  RAILS_DIR = File.join(REPO_ROOT, "rails_example")
  RUBY34 = File.file?("C:/Ruby34-x64/bin/ruby.exe") ? "C:/Ruby34-x64/bin/ruby.exe" : RbConfig.ruby

  def extract_rspec(source)
    Dir.mktmpdir("g0-rspec-matrix") do |dir|
      path = File.join(dir, "matrix_spec.rb")
      File.write(path, source, encoding: "utf-8")
      return RailsFormal::RSpecExpectationExtractor.extract_and_observe(
        spec_path: path,
        target_class: "G0Dummy",
        target_method: "value",
        repo_root: REPO_ROOT
      )
    end
  end

  def extract_minitest(source)
    Dir.mktmpdir("g0-minitest-matrix") do |dir|
      path = File.join(dir, "matrix_minitest.rb")
      File.write(path, source, encoding: "utf-8")
      return RailsFormal::RSpecExpectationExtractor.extract_minitest(
        test_path: path,
        repo_root: REPO_ROOT
      )
    end
  end

  def test_same_line_conditional_is_ambiguous_not_success
    res = extract_rspec(<<~RUBY)
      RSpec.describe "same line" do
        it "has two candidates on one line" do
          expect(1 + 1).to eq(2); expect(1 + 1).to eq(3) if false
        end
      end
    RUBY

    assert_equal 2, res.dig("counts", "static_candidates")
    assert_equal 0, res.dig("counts", "success"), "ambiguous same-line pairing must not claim success"
    expect_calls = res.fetch("examples").first["observed_expectation_call_count"]
    assert_equal 1, expect_calls, "runtime did execute exactly one expectation"
    assert res.fetch("expectations").all? { |e| e["execution_status"] == "unknown" }
    assert res.fetch("expectations").all? { |e| e["extraction_status"] == "ambiguous_correspondence" }
  end

  def test_extended_rspec_pairs_same_line_respond_to_signatures
    Dir.mktmpdir("g0-extended-rspec-signatures") do |dir|
      path = File.join(dir, "extended_signature_spec.rb")
      File.write(path, <<~RUBY, encoding: "utf-8")
        RSpec.describe "same-line signatures" do
          it "pairs each signature" do
            expect(1).to respond_to(:to_s).with(0).arguments; expect(1).to respond_to(:to_i).with(0).arguments
          end
        end
      RUBY

      result = RailsFormal::RSpecExpectationExtractor.extract_extended_rspec(
        spec_path: path, target_class: "", target_method: "", repo_root: REPO_ROOT
      )
      rows = result.fetch("expectations")
      assert_equal %w[extracted extracted], rows.map { |row| row["extraction_status"] }
      assert_equal %w[passed passed], rows.map { |row| row["execution_status"] }
      assert_equal %w[to_s to_i], rows.map { |row| row.dig("expected_value", "names", 0, "name") }
      assert_equal 2, rows.map { |row| row.dig("runtime_evidence", 0, "runtime_call_ordinal") }.uniq.length
    end
  end

  def test_loop_records_iterations_and_distinguishes_failure_iteration
    res = extract_rspec(<<~RUBY)
      RSpec.describe "loop" do
        it "records each iteration" do
          [1, 2, 3].each do |_n|
            expect(1 + 1).to eq(2)
          end
        end
      end
    RUBY
    exp = res.fetch("expectations").first
    evidence = exp.fetch("runtime_evidence")
    assert_equal [1, 2, 3], evidence.map { |e| e["iteration"] }
    assert_equal [2, 2, 2], evidence.map { |e| e["observed_value"] }
    assert_equal "passed", exp["execution_status"]
    assert_equal 1, res.dig("counts", "success")

    failed = extract_rspec(<<~RUBY)
      RSpec.describe "loop failure" do
        it "stops at the failing iteration" do
          [2, 3].each do |n|
            expect(1 + 1).to eq(n)
          end
        end
      end
    RUBY
    failed_exp = failed.fetch("expectations").first
    assert_equal "failed", failed_exp["execution_status"]
    assert_equal %w[passed failed], failed_exp.fetch("runtime_evidence").map { |e| e["outcome"] }
    assert_equal 0, failed.dig("counts", "success")
  end

  def test_after_first_failure_marks_later_expectation_not_reached
    res = extract_rspec(<<~RUBY)
      RSpec.describe "failure abort" do
        it "does not run later expectations after first failure" do
          expect(1 + 1).to eq(3)
          expect(2 + 2).to eq(4)
        end
      end
    RUBY
    first, second = res.fetch("expectations")
    assert_equal "failed", first["execution_status"]
    assert_equal "not_reached", second["execution_status"]
    assert_equal true, second["hypothesis_only"]
    assert_nil second["observed_value"]
    assert_equal 0, res.dig("counts", "success")
  end

  def test_aggregate_failures_observes_all_expectations_separately
    res = extract_rspec(<<~RUBY)
      RSpec.describe "aggregate" do
        it "collects all expectation outcomes" do
          aggregate_failures do
            expect(1 + 1).to eq(3)
            expect(2 + 2).to eq(5)
            expect(2 + 2).to eq(4)
          end
        end
      end
    RUBY
    exps = res.fetch("expectations")
    assert_equal 3, exps.length
    assert_equal %w[failed failed passed], exps.map { |e| e["execution_status"] }
    assert_equal [true, true, false], exps.map { |e| e.dig("runtime_evidence", 0, "aggregated_failure") }
    assert_equal %w[failed failed passed], exps.map { |e| e.dig("runtime_evidence", 0, "outcome") }
    assert_equal 3, res.dig("counts", "runtime_confirmed")
    assert_equal 1, res.dig("counts", "success")
    assert_equal 2, res.dig("counts", "failed")
  end

  def test_pending_and_skip_are_distinct_and_never_success
    pending_res = extract_rspec(<<~RUBY)
      RSpec.describe "pending" do
        it "is pending with a still-failing expectation" do
          pending "future rule"
          expect(1 + 1).to eq(3)
        end
      end
    RUBY
    pend_exp = pending_res.fetch("expectations").first
    assert_equal "pending", pend_exp["execution_status"]
    assert_equal true, pend_exp["hypothesis_only"]
    assert_equal 0, pending_res.dig("counts", "success")

    skip_res = extract_rspec(<<~RUBY)
      RSpec.describe "skip" do
        it "skips before the expectation" do
          skip "not available"
          expect(1 + 1).to eq(2)
        end
      end
    RUBY
    skip_exp = skip_res.fetch("expectations").first
    assert_equal "skipped", skip_exp["execution_status"]
    assert_equal true, skip_exp["hypothesis_only"]
    assert_equal "skipped", skip_res.fetch("examples").first["status"]
    assert_equal 0, skip_res.dig("counts", "success")

    xit_res = extract_rspec(<<~RUBY)
      RSpec.describe "xit" do
        xit "is statically skipped" do
          expect(1 + 1).to eq(2)
        end
      end
    RUBY
    assert_equal "skipped", xit_res.fetch("expectations").first["execution_status"]
    assert_equal 0, xit_res.dig("counts", "success")
  end

  def test_custom_matcher_and_exception_are_observed_without_false_extraction
    custom = extract_rspec(<<~RUBY)
      RSpec::Matchers.define :be_even_number do
        match { |actual| actual.even? }
      end
      RSpec.describe "custom matcher" do
        it "executes the custom matcher" do
          expect(2).to be_even_number
        end
      end
    RUBY
    exp = custom.fetch("expectations").first
    assert_equal "unsupported_matcher", exp["extraction_status"]
    assert_equal "passed", exp["execution_status"], "matcher execution is observed even when static extraction is unsupported"
    assert_equal 1, custom.dig("counts", "runtime_confirmed")
    assert_equal 0, custom.dig("counts", "success"), "unsupported static matcher must not count as extracted success"
    refute_empty exp["unsupported_reason"].to_s

    error_res = extract_rspec(<<~RUBY)
      RSpec::Matchers.define :explode_during_match do
        match { |_actual| raise "matcher exploded" }
      end
      RSpec.describe "matcher exception" do
        it "records the exception separately" do
          expect(1).to explode_during_match
        end
      end
    RUBY
    error_exp = error_res.fetch("expectations").first
    assert_equal "error", error_exp["execution_status"]
    assert_equal false, error_exp["hypothesis_only"]
    assert_equal 0, error_res.dig("counts", "success")
    assert_match(/matcher exploded/, error_exp["observed_exception"].to_s)
  end

  def test_shared_examples_reachability_matches_actual_invocation
    res = extract_rspec(<<~RUBY)
      RSpec.shared_examples "shared reachability" do
        it "runs only first shared expectation" do
          expect(1 + 1).to eq(2)
          expect(1 + 1).to eq(3) if false
        end
      end
      RSpec.describe "host" do
        include_examples "shared reachability"
      end
    RUBY
    exps = res.fetch("expectations")
    assert_equal 2, exps.length, "shared example expectations must stay statically visible"
    assert_equal 1, res.dig("counts", "success"), "only the executed shared expectation can succeed"
    second = exps[1]
    refute_equal "passed", second["execution_status"]
    assert_equal "not_reached", second["execution_status"]
    assert_equal "passed", exps[0]["execution_status"]
  end

  def test_missing_observer_log_and_mid_run_abort_never_become_success
    boot_failure = extract_rspec(<<~RUBY)
      raise "spec file failed to load"
      RSpec.describe "never loaded" do
        it "never runs" do
          expect(1 + 1).to eq(2)
        end
      end
    RUBY
    assert_equal 1, boot_failure.dig("counts", "static_candidates")
    assert_equal 0, boot_failure.dig("counts", "success")
    assert_equal "unknown", boot_failure.fetch("expectations").first["execution_status"]
    assert_equal false, boot_failure.dig("runtime_probe", "observer_complete")
    boot_exps = boot_failure.fetch("expectations")
    %w[setup input_types_and_units preconditions stubs_and_mocks].each do |key|
      assert boot_exps.all? { |e| e.key?(key) }, "unknown expectation must keep explicit #{key}"
    end

    aborted = extract_rspec(<<~RUBY)
      RSpec.describe "mid-run abort" do
        it "exits the process" do
          expect(1 + 1).to eq(2)
          exit 7
        end
        it "never runs after abort" do
          expect(2 + 2).to eq(4)
        end
      end
    RUBY
    assert_equal 2, aborted.dig("counts", "static_candidates")
    assert_equal 0, aborted.dig("counts", "success")
    refute_equal 0, aborted.dig("runtime_probe", "exit_code")
    assert aborted.fetch("expectations").all? { |e| e["execution_status"] == "unknown" }
  end

  def test_minitest_observation_does_not_change_result_or_side_effects
    Dir.mktmpdir("g0-minitest-noninterference") do |dir|
      side_effect = File.join(dir, "side_effect.log")
      test_path = File.join(dir, "noninterference_minitest.rb")
      File.write(test_path, <<~RUBY, encoding: "utf-8")
        require "minitest/autorun"
        class G0NonInterferenceMinitest < Minitest::Test
          def test_runs_assertions_and_side_effect_exactly_once
            calls = 0
            value = begin
              calls += 1
              calls
            end
            assert_equal 1, value
            assert_equal 1, calls
            File.open(ENV.fetch("G0_SIDE_EFFECT"), "a") { |f| f.write("run\\n") }
          end
        end
      RUBY

      ENV["G0_SIDE_EFFECT"] = side_effect
      begin
        plain_out, plain_err, plain_st = Open3.capture3(
          RbConfig.ruby, "-w", test_path, chdir: REPO_ROOT
        )
        assert plain_st.success?, "plain Minitest must pass: #{plain_out} #{plain_err}"
        plain_lines = File.readlines(side_effect, chomp: true)
        File.delete(side_effect)

        observed = RailsFormal::RSpecExpectationExtractor.extract_minitest(
          test_path: test_path,
          repo_root: REPO_ROOT
        )
        observed_lines = File.readlines(side_effect, chomp: true)

        assert_equal plain_st.exitstatus, observed.dig("runtime_probe", "exit_code")
        assert_equal plain_lines, observed_lines
        assert_equal "passed", observed.fetch("expectations").first["execution_status"]
      ensure
        ENV.delete("G0_SIDE_EFFECT")
      end
    end
  end
end
