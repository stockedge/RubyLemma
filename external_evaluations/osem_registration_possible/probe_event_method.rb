# frozen_string_literal: true

# Execute with `bundle exec rails runner -e test PATH/TO/THIS_FILE` from an
# openSUSE/osem checkout. Calls the repository's Event#registration_possible?
# method directly while replacing only the registrations count source.
require "json"

states = %w[new withdrawn unconfirmed confirmed canceled rejected]
rows = []
states.each do |state|
  [false, true].each do |required|
    [nil, 0, 1, 2].each do |limit|
      (0..3).each do |count|
        event = Event.new(require_registration: required, state: state, max_attendees: limit)
        registrations = Object.new
        registrations.define_singleton_method(:count) { count }
        event.define_singleton_method(:registrations) { registrations }
        rows << { required: required, state: state, limit: limit, count: count,
                  actual: event.registration_possible? }
      end
    end
  end
end
puts JSON.generate(rows)
