# frozen_string_literal: true

require "digest"
require "json"
require "rspec/core"
require "rspec/expectations"
require_relative "neutral_policy"

# Only valid generated calls enter this process. No results from other adapters
# are supplied. Express the balance requirement as a bound on total usage.
inputs = STDIN.read
calls = JSON.parse(inputs)
abort "expected nonempty list of calls" unless calls.is_a?(Array) && !calls.empty?
decisions = []
policy_failures = {}
RSpec.describe Rf36NeutralPolicy do
  calls.each_with_index do |call, index|
    it "checks generated call #{index}", input_index: index do
      authorized = call.fetch("role") == "manager" &&
                   call.fetch("actor_id") != call.fetch("requester_id") &&
                   call.fetch("request_tenant") == call.fetch("actor_tenant")
      within_balance = call.fetch("used") + call.fetch("requested") <= call.fetch("total")
      decisions[index] = described_class.approve?(**call.transform_keys(&:to_sym))
      begin
        expect(decisions[index]).to be(authorized && within_balance)
      rescue RSpec::Expectations::ExpectationNotMetError => error
        policy_failures[index] = error
        raise
      end
    end
  end
end

# The examples are defined above. Do not discover unrelated project specs.
code = RSpec::Core::Runner.run(["--pattern", "no-rf36-spec-discovery", "--order", "defined"], $stderr, $stderr)
reporter = RSpec.configuration.reporter
# An exit code of one can also mean a hook or another example failed.
# Confirm the actual exception object and the order of the generated calls.
indices = reporter.examples.map { |example| example.metadata[:input_index] }
only_policy_failures = reporter.failed_examples.all? do |example|
  error = policy_failures[example.metadata[:input_index]]
  error && error.equal?(example.exception)
end
unless !RSpec.world.non_example_failure && indices.eql?(calls.each_index.to_a) &&
       only_policy_failures && reporter.failed_examples.size == policy_failures.size
  warn "incomplete RSpec execution"
  exit 2
end
failed = reporter.failed_examples.map { |example| example.metadata.fetch(:input_index) }
puts JSON.generate(execution_complete: true, version: RSpec::Core::Version::STRING, example_count: reporter.examples.size,
                   failure_count: failed.size, pending_count: reporter.pending_examples.size,
                   failed_indices: failed, decisions: decisions, input_sha256: Digest::SHA256.hexdigest(inputs),
                   target_sha256: Digest::SHA256.file(File.join(__dir__, "neutral_policy.rb")).hexdigest)
exit code
