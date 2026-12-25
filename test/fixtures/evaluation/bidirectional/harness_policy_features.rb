# frozen_string_literal: true

require "json"

artifact, vectors_path = ARGV
raise ArgumentError, "usage: harness POLICY_FEATURES_SOURCE VECTORS_JSON" if artifact.nil? || vectors_path.nil?

require File.expand_path(artifact)
# `present?` comes from ActiveSupport in an application; the vectors run on plain Ruby.
class Object
  def present? = !nil?
end
Vehicle = Struct.new(:plate, :fuel)
Voucher = Struct.new(:redeemed?)
Ticket = Struct.new(:minutes, :vehicle, :voucher)
vectors = JSON.parse(File.read(vectors_path)).fetch("vectors")

def ticket_for(vector)
  fuel = vector["fuel"]
  Ticket.new(vector.fetch("minutes", 30), fuel && Vehicle.new(nil, fuel), vector["voucher"] ? Voucher.new(nil) : nil)
end

results = vectors.map do |vector|
  begin
    bay = vector["bay"]&.to_sym
    value = case vector.fetch("method")
    when "stay_fee_cents" then PolicyFeatures.stay_fee_cents(ticket_for(vector), bay)
    when "may_charge" then PolicyFeatures.may_charge?(ticket_for(vector), bay)
    when "overstayed" then PolicyFeatures.overstayed?(ticket_for(vector))
    else raise ArgumentError, "unknown method #{vector.fetch('method').inspect}"
    end
    { "id" => vector.fetch("id"), "value" => value }
  rescue StandardError => error
    { "id" => vector.fetch("id"), "error" => error.class.name.split("::").last, "message" => error.message }
  end
end

puts JSON.generate({ "results" => results })
