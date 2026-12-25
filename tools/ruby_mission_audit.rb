#!/usr/bin/env ruby
# frozen_string_literal: true

require "fileutils"
require "json"
require "optparse"
require_relative "../lib/rails_formal/ruby_mission_audit"

options = {
  execute: false,
  output: File.expand_path("../rails_formal/ruby_mission_state.json", __dir__)
}

OptionParser.new do |opts|
  opts.banner = "Usage: ruby tools/ruby_mission_audit.rb [--execute] [--output PATH]"
  opts.on("--execute", "Run live baseline verification probes (Lean axiom audit, transaction probe)") { options[:execute] = true }
  opts.on("--output PATH", "Output JSON path") { |v| options[:output] = File.expand_path(v) }
end.parse!

root = File.expand_path("..", __dir__)
state = RailsFormal::RubyMissionAudit.build_state(repo_root: root, execute_baselines: options[:execute])
FileUtils.mkdir_p(File.dirname(options[:output]))
File.write(options[:output], "#{JSON.pretty_generate(state)}\n", encoding: "utf-8")

puts "MISSION_STATE=#{options[:output]} FEATURES=#{state['feature_count']} TALLY=#{JSON.generate(state['status_tally'])}"
