# frozen_string_literal: true

# Neutral billing fixture: one invoice line with a quantity discount and a
# capped discount, kept in integer cents. It is a verification fixture, not a
# general tax, currency, or accounting implementation.
module NeutralBilling
  def self.line_total_cents(unit_cents:, quantity:, discount_bps:)
    raise ArgumentError, "quantities and prices must be non-negative" if unit_cents.negative? || quantity.negative?
    raise ArgumentError, "discount_bps must be within 0..10000" unless discount_bps.between?(0, 10_000)

    gross = unit_cents * quantity
    discount = (gross * discount_bps) / 10_000
    gross - discount
  end

  def self.invoice_total_cents(lines)
    lines.sum { |line| line_total_cents(**line) }
  end
end
