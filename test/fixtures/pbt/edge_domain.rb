# frozen_string_literal: true

# Neutral fixture for nil/empty/duplicate/large-integer generator coverage.
module PbtEdgeDomain
  module_function

  def normalize(owner_id:, tags:, note:, count:)
    raise ArgumentError, "owner required" if owner_id.nil?
    raise ArgumentError, "too many tags" if tags.length > 3

    { owner: owner_id, tags: tags, note: note, count: count }
  end
end
