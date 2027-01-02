# frozen_string_literal: true

require "json"
require_relative "../lib/ml50/runtime_reuse_plan"

if ARGV == ["--summary"]
  input = JSON.parse($stdin.read)
  abort "input must be one JSON object or an array of JSON objects" unless input.is_a?(Hash) || (input.is_a?(Array) && input.all? { |row| row.is_a?(Hash) })
  output = input.is_a?(Array) ? input.map { |row| ML50::RuntimeReusePlan.summarize_run(row) } : ML50::RuntimeReusePlan.summarize_run(input)
  puts JSON.pretty_generate(output)
elsif ARGV.empty?
  puts JSON.pretty_generate(ML50::RuntimeReusePlan.plan)
else
  abort "usage: ruby tools/ml50_runtime_reuse_plan.rb [--summary < input.json]"
end
