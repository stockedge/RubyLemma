# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/verification_portfolio"

# #63.C3 negative: a shrink candidate that raises a different exception class
# must not replace the original failure, and must not be saved as the minimized
# counterexample. This is a dedicated neutral fixture so the existing #34/#54/
# #63 run artifacts do not need to be rewritten.
class PbtExceptionSwapTest < Minitest::Test
  P = RailsFormal::VerificationPortfolio
  ROOT = File.expand_path("..", __dir__)

  def contract
    {
      "property" => "exception_swap",
      "target" => { "require" => "./target", "module" => "PbtTarget", "method" => "check" },
      "seed" => 1,
      "trials" => 1,
      "min_tested" => 1,
      "arguments" => [{ "name" => "n", "type" => "integer", "min" => 10, "max" => 20,
                        "boundaries" => [10] }],
      "preconditions" => ["true"],
      "postconditions" => ["result == :good"]
    }
  end

  def target_source
    <<~RUBY
      module PbtTarget
        module_function
        def check(**args)
          n = args[:n]
          raise ArgumentError, "different exception" if n == 10
          raise RuntimeError, "original exception"
        end
      end
    RUBY
  end

  def test_same_class_change_at_final_replay_is_not_reproducible
    source = target_source.sub("ArgumentError", "RuntimeError").sub("n = args[:n]", <<~CODE)
      n = args[:n]
      @counts ||= Hash.new(0)
      @counts[n] += 1
      raise RuntimeError, "changed on replay" if @counts[n] > 1
    CODE
    Dir.mktmpdir("pbt-final-origin") do |directory|
      File.write(File.join(directory, "target.rb"), source)
      File.write(File.join(directory, "generated_test.rb"), P.generate_property_test(contract))
      stdout, _, status = Open3.capture3(RbConfig.ruby, "generated_test.rb", chdir: directory)
      refute status.success?
      failure = JSON.parse(stdout).fetch("failures").fetch(0)
      assert_equal false, failure.fetch("reproduced")
      assert_equal "non_reproducible", failure.fetch("failure_status")
      assert_equal "final_replay_mismatch", failure.dig("shrink", "stop_reason")
      assert_equal "RuntimeError: changed on replay", failure.fetch("error")
    end
  end

  def test_same_class_cannot_replace_target_failure
    sources = [
      target_source.sub("ArgumentError", "RuntimeError"),
      target_source.sub("ArgumentError", "RuntimeError").sub("different exception", "original exception"),
      target_source.sub(/raise ArgumentError.*\n.*raise RuntimeError.*/,
                        'raise RuntimeError, (n == 10 ? "other" : "original exception")')
    ]
    sources.each do |source|
      Dir.mktmpdir("pbt-origin") do |directory|
        File.write(File.join(directory, "target.rb"), source)
        File.write(File.join(directory, "generated_test.rb"), P.generate_property_test(contract))
        stdout, _, status = Open3.capture3(RbConfig.ruby, "generated_test.rb", chdir: directory)
        refute status.success?
        failure = JSON.parse(stdout).fetch("failures").fetch(0)
        assert_equal 11, failure.dig("args", "n")
        assert_equal "RuntimeError: original exception", failure.fetch("error")
        assert_equal true, failure.fetch("reproduced")
        assert_match(/\A[0-9a-f]{64}\z/, failure.fetch("error_origin"))
        assert_equal failure.fetch("error_origin"), failure.dig("replay", "error_origin")
        assert_operator failure.dig("shrink", "rejected_signature"), :>=, 1
      end
    end
  end

  def test_same_exception_class_in_postcondition_cannot_replace_target_error
    c = contract.merge("postconditions" => ["result.fetch(:missing) == :good"])
    source = target_source.sub('raise ArgumentError, "different exception"', "return {}")
                          .sub("RuntimeError", "KeyError")
    Dir.mktmpdir("pbt-error-origin") do |directory|
      File.write(File.join(directory, "target.rb"), source)
      File.write(File.join(directory, "generated_test.rb"), P.generate_property_test(c))
      stdout, _, status = Open3.capture3(RbConfig.ruby, "generated_test.rb", chdir: directory)
      refute status.success?
      failure = JSON.parse(stdout).fetch("failures").fetch(0)
      assert_equal "error:KeyError", failure.fetch("violation")
      assert_equal 11, failure.dig("args", "n")
      assert_equal "KeyError: original exception", failure.fetch("error")
      assert_operator failure.dig("shrink", "rejected_signature"), :>=, 1
    end
  end

  def test_shrink_rejects_a_candidate_that_changes_the_exception_class
    Dir.mktmpdir("pbt-exception-swap") do |directory|
      File.write(File.join(directory, "target.rb"), target_source)
      File.write(File.join(directory, "generated_test.rb"), P.generate_property_test(contract))
      stdout, _stderr, status = Open3.capture3(RbConfig.ruby, "generated_test.rb", chdir: directory)
      refute status.success?, "the deliberately failing property must exit non-zero"
      report = JSON.parse(stdout)
      assert_equal "failed", report.fetch("status")
      failure = report.fetch("failures").first
      refute_nil failure

      original_class = failure.fetch("violation").sub(/\Aerror:/, "")
      final_class = failure.fetch("error_class")
      assert_equal "RuntimeError", original_class
      assert_equal "RuntimeError", final_class,
                   "a candidate that raises ArgumentError must not replace the original RuntimeError"
      assert_operator failure.dig("shrink", "rejected_signature").to_i, :>=, 1,
                      "the different-exception candidate must be counted as a signature rejection"
      assert_operator failure.dig("shrink", "accepted").to_i, :>=, 1
      assert_equal true, failure.fetch("reproduced")
      assert_operator failure.dig("args", "n"), :>=, 10
      assert_operator failure.dig("args", "n"), :<=, 20
      assert_equal "error:RuntimeError", failure.fetch("violation")
      assert_equal failure.fetch("violation"), failure.fetch("final_violation")

      spec = P.generate_regression_spec(contract, [failure])
      assert_includes spec, "RuntimeError"
      refute_includes spec, "ArgumentError, \"different exception\""
    end
  end
end
