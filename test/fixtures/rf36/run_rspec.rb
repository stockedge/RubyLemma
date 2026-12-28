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
RSpec.describe Rf36NeutralPolicy do
  calls.each_with_index do |call, index|
    it "checks generated call #{index}", input_index: index do
      authorized = call.fetch("role") == "manager" &&
                   call.fetch("actor_id") != call.fetch("requester_id") &&
                   call.fetch("request_tenant") == call.fetch("actor_tenant")
      within_balance = call.fetch("used") + call.fetch("requested") <= call.fetch("total")
      decisions[index] = described_class.approve?(**call.transform_keys(&:to_sym))
      expect(decisions[index]).to be(authorized && within_balance)
    end
  end
end

# The examples are defined above. Do not discover unrelated project specs.
code = RSpec::Core::Runner.run(["--pattern", "no-rf36-spec-discovery", "--order", "defined"], $stderr, $stderr)
reporter = RSpec.configuration.reporter
failed = reporter.failed_examples.map { |example| example.metadata.fetch(:input_index) }
puts JSON.generate(version: RSpec::Core::Version::STRING, example_count: reporter.examples.size,
                   failure_count: failed.size, pending_count: reporter.pending_examples.size,
                   failed_indices: failed, decisions: decisions, input_sha256: Digest::SHA256.hexdigest(inputs),
                   target_sha256: Digest::SHA256.file(File.join(__dir__, "neutral_policy.rb")).hexdigest)
exit code
