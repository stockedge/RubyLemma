# frozen_string_literal: true

require "digest"

module RailsFormal
  # Independent Ruby implementations for exercising the input matcher.
  module ReplayProbe
    def observe_approval(environment, before:, after:)
      old = before.call(environment)
      current = after.call(environment)
      refute_equal old, current
      change = old.is_a?(Hash) ? "state_update_changed" : (old ? "allow_to_deny" : "deny_to_allow")
      row = { "action" => "approve", "change" => change, "environment" => environment,
              "expected" => old, "actual" => current }
      revision = IO.popen(["git", "-C", __dir__, "rev-parse", "HEAD"], &:read).strip
      LiveReplay.new("performed" => true, "provenance" => "live_execution",
                     "implementation_commit" => revision, "model_commit" => revision,
                     "trace_sha256" => Digest::SHA256.hexdigest(JSON.generate(row)), "diffs" => [row])
    end
  end
end
