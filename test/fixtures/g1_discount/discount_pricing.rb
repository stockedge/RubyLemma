# frozen_string_literal: true

# Neutral G1 discount pricing fixture (JPY).
# The rounding mode is explicit so an implementation mutation can switch
# between floor-after-discount (candidate A) and floor-discount (candidate B).
class DiscountPricing
  ROUNDING_MODE = :floor_after

  def self.discounted_price(price_yen, rate_percent)
    unless price_yen.is_a?(Integer) && price_yen >= 0 &&
           rate_percent.is_a?(Integer) && rate_percent >= 0 && rate_percent <= 100
      raise ArgumentError, "price_yen must be a non-negative Integer and rate_percent an Integer in 0..100"
    end

    case ROUNDING_MODE
    when :floor_after
      (price_yen * (100 - rate_percent)) / 100
    when :floor_discount
      price_yen - ((price_yen * rate_percent) / 100)
    else
      raise ArgumentError, "unknown ROUNDING_MODE #{ROUNDING_MODE.inspect}"
    end
  end
end
