# frozen_string_literal: true

require "json"

inputs = JSON.parse(File.read(ENV.fetch("OSEM_WORD_COUNT_INPUTS")))
rows = inputs.map do |value|
  event = Event.new(abstract: value)
  { "input" => value, "actual" => event.abstract_word_count }
end
puts JSON.generate(rows)
