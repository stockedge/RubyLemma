# frozen_string_literal: true

require "digest"

module RailsFormal
  # A separately maintained reading of #95. No observed row or extracted
  # threshold participates in deriving expected values.
  module QuoteReference
    module_function

    def decision(role, amount)
      raise ArgumentError, "outside #95 enumeration" unless role.is_a?(Integer) && amount.is_a?(Integer) &&
                                                        role.between?(0, 3) && amount.between?(0, 751)

      limit = [0, 250, 750, 0].fetch(role)
      allowed = limit.positive? && amount.between?(1, 750)
      approved = amount.between?(1, limit)
      fee = amount.div(10) + (amount <= 374 ? 5 : 3)
      [allowed ? 1 : 0, approved ? 1 : 0, fee, approved ? amount + fee : 0]
    end

    def review(decisions)
      differences = decisions.keys.sort.filter_map do |input|
        expected = decision(*input)
        actual = decisions.fetch(input)
        { input: input, expected: expected, observed: actual } unless expected == actual
      end
      { source: "Issue #95", version: 1, reference_sha256: Digest::SHA256.file(__FILE__).hexdigest,
        approval: "unverified", compared: decisions.size, differences: differences }
    end
  end
end
