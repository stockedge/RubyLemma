# frozen_string_literal: true

# Parking garage rules that exercise the constructs beyond plain arithmetic: symbols and enums, nil,
# safe navigation, case/when, include?. The differential test runs each against the generated Lean on
# random records.
module PolicyFeatures
  def self.hourly_fee_cents(bay)
    case bay
    when :compact then 200
    when :charging then 300
    when :oversize then 450
    else 0
    end
  end

  def self.stay_fee_cents(ticket, bay)
    return 0 if ticket.minutes <= 15

    hourly_fee_cents(bay) * ((ticket.minutes + 59) / 60)
  end

  def self.surcharged_bay?(bay)
    return false if bay.nil?

    [:charging, :oversize].include?(bay)
  end

  def self.bay_sign(bay)
    case bay
    when :compact then "P"
    when :charging then "EV"
    when :oversize then "XL"
    end
  end

  def self.plate_text(ticket)
    ticket.vehicle&.plate || ticket.vehicle&.fuel || "unregistered"
  end

  def self.may_charge?(ticket, bay)
    bay == :charging && ticket.vehicle&.fuel == "electric"
  end

  def self.voucher_usable?(ticket)
    ticket.voucher.present? && !(ticket.voucher&.redeemed? == true)
  end

  def self.overstayed?(ticket)
    ticket.voucher.nil? && ticket.minutes > 1440
  end

  def self.plate_missing?(ticket)
    ticket.vehicle&.plate == nil
  end

  def self.permit_matches?(permit, ticket)
    !permit.plate.nil? && permit.plate == ticket.vehicle&.plate
  end

  def self.parked_minutes(ticket)
    if ticket.vehicle
      ticket.minutes
    else
      0
    end
  end

  def self.moved?(from, to)
    !to.nil? && from != to
  end
end
