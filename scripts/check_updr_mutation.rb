# frozen_string_literal: true

require "open3"
require "rbconfig"

# Both machines satisfy x <= 1. Only simulation can refute this reduction.
# Run the same regression in separate processes to avoid mutating the real checker.
test = File.expand_path("../test/updr_preservation_test.rb", __dir__)
name = "test_r3_both_models_safe_but_not_simulating_is_rejected"
mutant = <<~'RUBY'
  module IgnoreSimulationFailure
    def check_simulation(...)
      super.merge("status" => "passed", "failures" => [])
    end
  end
  RailsFormal::DomainSynthesis::UpdrSynthesis::PreservationChecker.singleton_class.prepend(IgnoreSimulationFailure)
RUBY

command = [RbConfig.ruby, "-r", test, "-e"]
output, status = Open3.capture2e(*command, "", "--", "--name", name)
abort output unless status.success? && output.match?(/1 runs?, [1-9]\d* assertions?, 0 failures?, 0 errors?, 0 skips?/)
output, status = Open3.capture2e(*command, mutant, "--", "--name", name)
unless status.exitstatus == 1 && output.match?(/1 failures?, 0 errors?, 0 skips?/) &&
       output.include?('Expected: "not_preserved"') && output.match?(/Actual: "preserved/)
  abort "The regression did not detect the simulation mutation as expected.\n#{output}"
end
puts "UPDR regression rejected the mutation that suppresses simulation failures."
