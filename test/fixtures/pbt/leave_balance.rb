# frozen_string_literal: true

# Neutral fixture for generated property tests. It is intentionally small: the
# point is to exercise the generator, generator boundaries, and shrinking, not
# to model the Rails sample.
module PbtLeaveBalance
  module_function

  def approve(total:, used:, requested:)
    raise ArgumentError, "negative total" if total.negative?
    raise ArgumentError, "negative used" if used.negative?
    raise ArgumentError, "negative request" if requested.negative?

    return { accepted: false, used: used, reason: :over_balance } if requested > total - used

    { accepted: true, used: used + requested, reason: nil }
  end
end
