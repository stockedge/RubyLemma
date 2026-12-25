# frozen_string_literal: true

# Neutral concurrency fixture: optimistic concurrency check plus a seat
# capacity guard. The matrix uses it to compare concurrency verification
# methods; it deliberately does not model a database engine's lock protocol.
module NeutralConcurrency
  def self.commit?(current_version:, expected_version:, seats_left:, requested:)
    return false unless current_version == expected_version
    return false if requested.negative?

    requested <= seats_left
  end
end
