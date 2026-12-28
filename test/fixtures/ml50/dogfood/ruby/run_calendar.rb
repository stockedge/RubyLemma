# frozen_string_literal: true

require "date"
require "json"
require_relative "calendar"
require_relative "generated_calendar"

dates = [Date.new(1582, 10, 4), Date.new(1900, 2, 28), Date.new(2000, 2, 28),
         Date.new(2024, 2, 29), Date.new(2025, 1, 1),
         DateTime.new(2024, 2, 29, 23, 59, 59, "+09:00")]
rows = dates.product([-366, -1, 0, 1, 366], %i[shift retreat]).map do |date, days, operation|
  input = GeneratedCalendar::RubyDateValue.new(date.ajd.numerator, date.ajd.denominator)
  expected = Calendar.public_send(operation, date, days)
  actual = GeneratedCalendar.public_send(operation, input, days)
  [date.iso8601, days, operation, expected.iso8601, expected.ajd.numerator, expected.ajd.denominator,
   actual.ajd_numerator, actual.ajd_denominator]
end
valid = GeneratedCalendar::RubyDateValue.new(1, 2)
invalid = GeneratedCalendar::RubyDateValue.new("1", 2)
guards = [[dates.first, 1], [valid, 0.5], [valid, nil], [invalid, 1]].map do |date, days|
  GeneratedCalendar.shift(date, days)
  "accepted"
rescue ArgumentError => error
  error.class.name
end
puts JSON.generate(rows: rows, guards: guards, date_version: Date::VERSION)
