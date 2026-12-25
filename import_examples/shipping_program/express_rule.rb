# frozen_string_literal: true

class ExpressRule < BaseRule
  def eligible?
    !parcel.needs_freight? && parcel.weight_grams <= 5000
  end

  def surcharge_cents
    parcel.fragile? ? 450 : 250
  end
end
