#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/stateful_harness"

options = { sequence: nil, adapter: nil, model: nil, shrink: false }
OptionParser.new do |parser|
  parser.banner = "Usage: stateful_harness.rb --sequence ACTIONS.json --adapter FILE:Class --model FILE:Class [--shrink] [--output PATH]"
  parser.on("--sequence PATH") { |value| options[:sequence] = File.expand_path(value) }
  parser.on("--adapter FILE:CLASS") { |value| options[:adapter] = value }
  parser.on("--model FILE:CLASS") { |value| options[:model] = value }
  parser.on("--shrink") { options[:shrink] = true }
  parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
end.parse!

def load_component(spec, label)
  raise OptionParser::MissingArgument, "--#{label} is required" unless spec
  path, constant = spec.split(":", 2)
  raise ArgumentError, "--#{label} must be FILE:Class" if path.to_s.empty? || constant.to_s.empty?
  absolute = File.expand_path(path)
  raise ArgumentError, "#{label} file does not exist: #{path}" unless File.file?(absolute)

  require absolute
  constant.split("::").reduce(Object) { |scope, name| scope.const_get(name) }.new
end

sequence = RailsFormal::StatefulHarness.load_sequence(options.fetch(:sequence) { raise OptionParser::MissingArgument, "--sequence is required" })
adapter = load_component(options[:adapter], "adapter")
model = load_component(options[:model], "model")
report = options[:shrink] ?
  RailsFormal::StatefulHarness.shrink(sequence, adapter: adapter, model: model) :
  RailsFormal::StatefulHarness.run(sequence, adapter: adapter, model: model)
if options[:output]
  File.write(options[:output], JSON.pretty_generate(report) + "\n")
else
  puts JSON.pretty_generate(report)
end
status = report.fetch("status")
exit(status == "agree" || status == "reduced" ? 0 : 1)
