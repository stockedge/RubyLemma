# frozen_string_literal: true

# Run only as a child of LeaveReplay, in the staged policy directory.
require_relative "generated_property"

property = GeneratedProperty_rf36_tenant_leave_policy_decision
mode, signature = ARGV
abort "expected a postcondition" unless signature&.start_with?("postcondition:")
visited = tested = 0
check = lambda do |args|
  visited += 1
  case property.eligibility(args)
  when :pre then next
  when :accepted then tested += 1
  else abort "incomplete eligibility check"
  end

  result = property.bounded_evaluation(args)
  next if result.fetch("kind") == "passed"
  abort "incomplete evaluation" unless result["kind"] == "postcondition" && result["actual_sha256"]
  next unless property.violation_signature(result) == signature

  puts JSON.generate(property: property::PROPERTY, spec_sha256: property::SPEC_SHA256,
                     target_sha256: property::TARGET_SHA256, violation: signature,
                     args: args, result: result.fetch("result"), actual_sha256: result.fetch("actual_sha256"),
                     visited: visited, tested: tested, discarded: visited - tested)
  exit 0
end

case mode
when "search" then property.each_input(&check)
when "replay" then check.call(JSON.parse(File.read("candidate.json"), symbolize_names: true))
else abort "unknown mode"
end
abort "violation not reproduced"
