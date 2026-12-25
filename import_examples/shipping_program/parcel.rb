# frozen_string_literal: true

# A parcel as the carrier sees it. The measurements and the fragile flag come from the order
# system; the methods below are the decisions made from them.
class Parcel
  def heavy?
    weight_grams > 20000
  end

  def oversized?
    longest_side_mm > 1000
  end

  def needs_freight?
    heavy? || oversized?
  end
end
