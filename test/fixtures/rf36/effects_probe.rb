# frozen_string_literal: true

require "json"
require_relative "policy"

observations = [true, false].map do |approved|
  events = Rf36NeutralPolicy.effects_for(approved: approved)
  abort "expected an array of strings" unless events.is_a?(Array) && events.all?(String)
  events.map(&:dup)
end
puts JSON.generate(observations)
