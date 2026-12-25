# frozen_string_literal: true

# Neutral fixture for ordered-array and nested object/array generator coverage.
module PbtOrderedNested
  module_function

  def normalize(tags:, rows:)
    raise ArgumentError, "tags must be ordered strings" unless tags.all? { |tag| tag.is_a?(String) }
    raise ArgumentError, "too many rows" if rows.length > 3

    { tags: tags.dup, rows: rows.map(&:dup) }
  end
end
