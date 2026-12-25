# frozen_string_literal: true

# A shipping rule: by default a parcel is eligible unless it needs freight, and carries no surcharge.
class BaseRule
  attr_reader :parcel

  def eligible?
    !parcel.needs_freight?
  end

  def surcharge_cents
    0
  end

  def can_quote?
    eligible? && parcel.weight_grams > 0
  end
end
