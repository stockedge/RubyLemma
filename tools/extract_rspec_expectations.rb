# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/rspec_expectation_extractor"

opts = {
  input_types_and_units: { "amount_yen" => { "type" => "integer", "unit" => "JPY" } }
}

OptionParser.new do |o|
  o.banner = "Usage: ruby tools/extract_rspec_expectations.rb --spec PATH --class CLASS --method METHOD [--output PATH]"
  o.on("--spec PATH", "Path to RSpec file") { |v| opts[:spec] = v }
  o.on("--class NAME", "Target class name") { |v| opts[:klass] = v }
  o.on("--method NAME", "Target method name") { |v| opts[:method] = v }
  o.on("--output PATH", "Optional JSON output path") { |v| opts[:output] = v }
end.parse!

raise ArgumentError, "--spec, --class, and --method are required" unless opts[:spec] && opts[:klass] && opts[:method]

repo_root = File.expand_path("..", __dir__)
result = RailsFormal::RSpecExpectationExtractor.extract_and_observe(
  spec_path: opts[:spec],
  target_class: opts[:klass],
  target_method: opts[:method],
  input_types_and_units: opts[:input_types_and_units],
  repo_root: repo_root
)

json = JSON.pretty_generate(result) + "\n"
if opts[:output]
  File.write(opts[:output], json, encoding: "utf-8")
  puts "EXTRACTED=#{opts[:output]} COUNTS=#{result['counts'].inspect}"
else
  puts json
end
