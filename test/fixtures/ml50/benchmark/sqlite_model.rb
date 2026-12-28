# frozen_string_literal: true

require "json"

request = JSON.parse($stdin.read)
abort "unsupported query" unless request.fetch("sql") == "SELECT abs(?)"
results = request.fetch("inputs").map do |value|
  raise RangeError unless value.is_a?(Integer) && value.between?(-(2**63), 2**63 - 1)
  magnitude = value.abs
  magnitude >= 2**63 ? { error: "integer overflow", code: 1 } : { integer: magnitude }
end
puts JSON.generate(runtime: RUBY_DESCRIPTION, results: results)
