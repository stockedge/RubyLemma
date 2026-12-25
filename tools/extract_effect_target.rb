#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/effect_target_extractor"

options = { source: File.expand_path("../rails_example/app/controllers/rails_leave_requests_controller.rb", __dir__),
            output: File.expand_path("../rails_example/formal/extracted_target_ast.json", __dir__) }
OptionParser.new do |parser|
  parser.banner = "Usage: extract_effect_target.rb [--source PATH] [--output PATH]"
  parser.on("--source PATH") { |value| options[:source] = File.expand_path(value) }
  parser.on("--output PATH") { |value| options[:output] = File.expand_path(value) }
end.parse!

document = RailsFormal::EffectTargetExtractor.new(options.fetch(:source)).extract
if options[:output]
  File.write(options.fetch(:output), JSON.pretty_generate(document) + "\n")
  puts "wrote #{options.fetch(:output)}"
else
  puts JSON.pretty_generate(document)
end
