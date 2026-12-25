#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "optparse"
require_relative "../lib/rails_formal/rubycore_feature_inventory"

I = RailsFormal::RubyCoreFeatureInventory
command = ARGV.shift || "validate"
options = {}
OptionParser.new do |parser|
  parser.banner = "Usage: rubycore_feature_matrix.rb {validate|matrix} [--ruby PATH] [--output PATH]"
  parser.on("--ruby PATH") { |value| options[:ruby] = value }
  parser.on("--output PATH") { |value| options[:output] = value }
end.parse!

report =
  case command
  when "validate"
    I.validate(I.load)
  when "matrix"
    I.run_matrix(I.load, ruby_bin: options.fetch(:ruby, ENV.fetch("RUBY4_BIN", "ruby")))
  else
    warn "rubycore_feature_matrix: unknown command #{command.inspect}"
    exit 2
  end

text = JSON.pretty_generate(report)
options[:output] ? File.write(options[:output], text + "\n") : puts(text)
exit(report.fetch("status") == "valid" || report.fetch("status") == "measured" ? 0 : 1)
